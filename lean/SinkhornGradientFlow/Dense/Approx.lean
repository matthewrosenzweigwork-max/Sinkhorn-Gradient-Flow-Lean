module
public import SinkhornGradientFlow.Dense.Class
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Dense.Perturb
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Generic.GaussianFamily
import SinkhornGradientFlow.Ranges.Choice
import SinkhornGradientFlow.Scaling.Assembly
import SinkhornGradientFlow.Background.BackgroundMain
import SinkhornGradientFlow.Functional.Gaussian
import SinkhornGradientFlow.Strict.TargetBounds
import SinkhornGradientFlow.Functional.Moments

/-! # Approximation in the curvature class by strict pairs

Manuscript, l. 7580–7588 and 7623–7635. The backgrounds of Lemma 5.11 approximate every potential of the class; the targets of Proposition 5.5 near
the background have strict finite equilibria. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Dense

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ}

theorem Near.mono {R R' δ δ' : ℝ} {k k' : ℕ} {U U' : V → ℝ} (h : Near R δ k U' U) (hR : R' ≤ R) (hδ : δ ≤ δ') (hk : k' ≤ k) : Near R' δ' k' U' U :=
  fun i hi x hx => (h i (hi.trans hk) x (hx.trans hR)).trans hδ

theorem Near.trans {R δ δ' : ℝ} {k : ℕ} {U U' U'' : V → ℝ} (h : Near R δ k U'' U') (h' : Near R δ' k U' U) : Near R (δ + δ') k U'' U :=
  fun i hi x hx => (norm_sub_le_norm_sub_add_norm_sub _ (iteratedFDeriv ℝ i U' x) _).trans (add_le_add (h i hi x hx) (h' i hi x hx))

/-- closeness of potentials on a large ball gives closeness in `W₂`, uniformly in the class -/
theorem exists_near_dist_lt (hm : 0 < m) {U : V → ℝ} (hU : IsClass m L U) {p : PTwo V} (hp : HasPotential p U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, ∃ e > 0, ∀ (U' : V → ℝ) (p' : PTwo V), IsClass m L U' → HasPotential p' U' → Near R e 0 U' U → dist p' p < δ := by
  by_contra! h
  choose U' p' h1 h2 h3 h4 using fun n : ℕ => h ((n : ℝ) + 1) (by positivity) (1 / ((n : ℝ) + 1)) (by positivity)
  have h5 : TendstoLocallyUniformly U' U atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    have t1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [t1.eventually (gt_mem_nhds he), tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with n hn hn2 x hx
    have h6 := h3 n 0 le_rfl x ((hB x hx).trans (by linarith))
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h6
    rw [dist_comm, dist_eq_norm]
    exact h6.trans_lt hn
  obtain ⟨-, h6⟩ := tendsto_of_local hm h1 hU h5 h2 hp
  obtain ⟨n, hn⟩ := (h6.eventually (Metric.ball_mem_nhds p hδ)).exists
  exact absurd (Metric.mem_ball.1 hn) (not_lt.2 (h4 n))

/-- a constant may be added to a potential -/
theorem HasPotential.add_const {U : V → ℝ} {p : PTwo V} (h : HasPotential p U) (c : ℝ) : HasPotential p fun x => U x + c := by
  rw [HasPotential, h]
  have e : (fun x => -(U x + c)) = fun x => -U x + -c := by funext x; ring
  rw [e]
  have h1 := @tilted_const _ _ (volume.tilted fun x => -U x) (h ▸ inferInstance) (-c)
  by_cases hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure V)
  · conv_lhs => rw [← h1, tilted_tilted hi]
    rfl
  · rw [tilted_of_not_integrable hi, tilted_of_not_integrable]
    refine mt (fun hi => ?_) hi
    have := hi.mul_const (Real.exp c)
    refine this.congr (ae_of_all _ fun x => ?_)
    beta_reduce; rw [← Real.exp_add]; congr 1; ring

theorem IsClass.add_const {U : V → ℝ} (h : IsClass m L U) (c : ℝ) : IsClass m L fun x => U x + c := by
  have h2 := h.contDiff_two
  have e : ∀ x v : V, iteratedFDeriv ℝ 2 (fun y => U y + c) x ![v, v] = iteratedFDeriv ℝ 2 U x ![v, v] := fun x v => by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, show fderiv ℝ (fun y => U y + c) = fderiv ℝ U from funext fun y => fderiv_add_const c]
  exact ⟨h.1.add contDiff_const, fun x v => (h.2.1 x v).trans_eq (e x v).symm, fun x v => (e x v).trans_le (h.2.2 x v)⟩

end general

/-! ### the parameters -/

/-- **the choice of `λ` and of the cubature**, l. 7580–7588. The threshold depends on `εm` and `εL` only. -/
theorem exists_parameters : ∃ D : ℝ → ℝ → ℕ, (∀ a A, 1 ≤ D a A) ∧ ∀ (d : ℕ) (ε : Coeff) (m L : ℝ), 0 < m → m < L →
    (ExplicitRange d (ε.1 * m) ∨ (D (ε.1 * m) (ε.1 * L) ≤ d ∧ ε.1 * m < 1 / √2)) →
    d ≠ 0 ∧ ∃ (lam α : ℝ), m < lam ∧ lam < L ∧ 0 < α ∧ α < 1 ∧ ε.1 * lam = (1 - α ^ 2) / α ∧
      ∃ (𝓛 : Submodule ℤ (E d)) (_ : DiscreteTopology 𝓛) (_ : IsZLattice ℝ 𝓛) (M n₀ : ℝ) (J : ℕ), HasInterpolatedCubature 𝓛 M n₀ J False ∧ n₀ / α ^ 2 < M := by
  obtain ⟨D₀, hD⟩ := exists_admissible_cubature
  refine ⟨fun a A => max 1 (D₀ (1 / 2 * (a + min A (1 / √2)))), fun a A => le_max_left _ _, fun d ε m L hm hmL h => ?_⟩
  have hε := ε.2
  have key : ∀ c : ℝ, ε.1 * m < c → (∀ a, a = 1 / 2 * (ε.1 * m + min (ε.1 * L) c) → a < c → (ExplicitRange d a ∨ (D₀ a ≤ d ∧ a < 1 / √2))) →
      ∃ (lam α : ℝ), m < lam ∧ lam < L ∧ 0 < α ∧ α < 1 ∧ ε.1 * lam = (1 - α ^ 2) / α ∧
        ∃ (𝓛 : Submodule ℤ (E d)) (_ : DiscreteTopology 𝓛) (_ : IsZLattice ℝ 𝓛) (M n₀ : ℝ) (J : ℕ), HasInterpolatedCubature 𝓛 M n₀ J False ∧ n₀ / α ^ 2 < M := by
    intro c hc hr
    set a := 1 / 2 * (ε.1 * m + min (ε.1 * L) c) with ha
    have h1 : ε.1 * m < ε.1 * L := mul_lt_mul_of_pos_left hmL hε
    have h2 : ε.1 * m < min (ε.1 * L) c := lt_min h1 hc
    have h3 := min_le_left (ε.1 * L) c
    have h4 := min_le_right (ε.1 * L) c
    have h5 : 0 < ε.1 * m := mul_pos hε hm
    have ha0 : 0 < a := by linarith
    obtain ⟨α, hα, hα1, hαe⟩ := exists_alpha ha0
    obtain ⟨𝓛, i1, i2, M, n₀, J, hc1, hc2⟩ := hD d a (hr a rfl (by linarith))
    have h6 : ε.1 * (a / ε.1) = a := by field_simp
    refine ⟨a / ε.1, α, ?_, ?_, hα, hα1, h6.trans hαe, 𝓛, i1, i2, M, n₀, J, hc1, hc2 α hα hαe.ge⟩
    · rw [lt_div_iff₀ hε, mul_comm]; linarith
    · rw [div_lt_iff₀ hε, mul_comm]; linarith
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact ⟨by omega, key _ h2 fun a _ h => .inl (.inl ⟨h1, h⟩)⟩
  · exact ⟨by omega, key _ h2 fun a _ h => .inl (.inr (.inl ⟨h1, h⟩))⟩
  · exact ⟨by omega, key _ h2 fun a _ h => .inl (.inr (.inr ⟨h1, h⟩))⟩
  · refine ⟨by have := (le_max_left _ _).trans h1; omega, key _ h2 fun a ha h => .inr ⟨?_, h⟩⟩
    rw [ha]; exact (le_max_right _ _).trans h1

variable {d : ℕ} {m L : ℝ}

/-- **the backgrounds are dense**, l. 7592–7625: near every potential of the class there is a background of Lemma 5.11 with strict margins -/
theorem exists_background_class (ε : Coeff) {lam α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hm : 0 < m) (h1 : m < lam) (h2 : lam < L) {U : E d → ℝ}
    (hU : IsClass m L U) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ (u W : E d → ℝ) (b : PTwo (E d)) (κ : ℝ), IsFactor u ∧ IsBackground ε (fun _ => lam) (fun _ => α) u b ∧ 0 < κ ∧ IsClass (m + κ) (L - κ) W ∧ HasPotential b W ∧
      Near R δ k W U := by
  have hlam : 0 < lam := hm.trans h1
  obtain ⟨f, κ, cf, hfc, -, hκ, hQ, hN⟩ := compact_perturbation h1 h2 (hU.add_const (-U 0)) (by simp) R (half_pos hδ) k
  obtain ⟨p₀, hp₀⟩ := hQ.exists_law (by linarith)
  have hp₀' : p₀.meas = (multivariateGaussian 0 (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))).tilted f := by
    have hi : Integrable (fun x : E d => Real.exp (-(‖x - 0‖ ^ 2 / (2 * lam⁻¹)))) := by
      refine (integrable_exp_neg_mul_sq_norm (V := E d) (half_pos hlam)).congr (ae_of_all _ fun x => ?_)
      beta_reduce; rw [sub_zero]; congr 1; field_simp
    rw [hp₀, multivariateGaussian_smul_one_eq_gibbsMeasure 0 (inv_pos.2 hlam), Port.gibbsMeasure_def, tilted_tilted hi]
    congr 1
    funext x
    rw [Pi.add_apply, sub_zero]; field_simp; ring
  obtain ⟨u, v, b, hu, hb, hr, hv⟩ := exists_background_near ε hα hα1 cf hfc hp₀' (max k 2) (e := min (δ / 2) (κ / 2)) (by positivity)
  have hv2 : ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ κ / 2 := fun x => (hv 2 (le_max_right _ _) x).trans (min_le_right _ _)
  have cQ2 := hQ.contDiff_two
  have cv2 : ContDiff ℝ 2 v := hr.1.of_le (by simp)
  set W : E d → ℝ := fun x => (lam * ‖x‖ ^ 2 / 2 - f x) - v x with hW
  have hWc : IsClass (m + κ / 2) (L - κ / 2) W := by
    refine ⟨hQ.1.sub hr.1, ?_, ?_⟩
    · have := hQ.2.1.sub_small cQ2 cv2 hv2
      rwa [show m + κ - κ / 2 = m + κ / 2 by ring] at this
    · have := hQ.2.2.sub_small cQ2 cv2 hv2
      rwa [show L - κ + κ / 2 = L - κ / 2 by ring] at this
  have hWp : HasPotential b W := hr.hasPotential hp₀ hQ.1.continuous.measurable
  refine ⟨u, fun x => W x + U 0, b, κ / 2, hu, hb, by positivity, hWc.add_const _, HasPotential.add_const hWp _, fun i hi x hx => ?_⟩
  have cQi : ContDiffAt ℝ i (fun x => lam * ‖x‖ ^ 2 / 2 - f x) x := (hQ.1.of_le (by exact_mod_cast le_top)).contDiffAt
  have cvi : ContDiffAt ℝ i v x := (hr.1.of_le (by exact_mod_cast le_top)).contDiffAt
  have cUi : ContDiffAt ℝ i U x := (hU.1.of_le (by exact_mod_cast le_top)).contDiffAt
  have h3 := hN i hi x hx
  have h4 := (hv i (hi.trans (le_max_left _ _)) x).trans (min_le_left _ _)
  have cc : ∀ c : ℝ, ContDiffAt ℝ i (fun _ : E d => c) x := fun c => contDiffAt_const
  have e1 : iteratedFDeriv ℝ i (fun x => W x + U 0) x = iteratedFDeriv ℝ i (fun x => lam * ‖x‖ ^ 2 / 2 - f x) x - iteratedFDeriv ℝ i v x + iteratedFDeriv ℝ i (fun _ => U 0) x :=
    (iteratedFDeriv_add_apply (f := W) (g := fun _ => U 0) (cQi.sub cvi) (cc _)).trans (congrArg (· + _) (iteratedFDeriv_sub_apply cQi cvi))
  have e2 : iteratedFDeriv ℝ i (fun x => U x + -U 0) x = iteratedFDeriv ℝ i U x - iteratedFDeriv ℝ i (fun _ => U 0) x := by
    rw [show (fun x => U x + -U 0) = U - fun _ => U 0 from funext fun x => (sub_eq_add_neg _ _).symm]
    exact iteratedFDeriv_sub_apply cUi (cc _)
  rw [e2] at h3
  rw [e1]
  calc _ = ‖(iteratedFDeriv ℝ i (fun x => lam * ‖x‖ ^ 2 / 2 - f x) x - (iteratedFDeriv ℝ i U x - iteratedFDeriv ℝ i (fun _ => U 0) x)) - iteratedFDeriv ℝ i v x‖ := by
        congr 1; abel
    _ ≤ δ / 2 + δ / 2 := (norm_sub_le _ _).trans (add_le_add h3 h4)
    _ = δ := add_halves δ

/-- **l. 7580–7588, 7623–7635**: every target of the class is approximated, locally with derivatives and in `W₂`, by analytic non-Gaussian targets of the class
with a strict finite equilibrium as close as we want -/
theorem approximation : ∃ D : ℝ → ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (m L : ℝ), 0 < m → m < L →
    (ExplicitRange d (ε.1 * m) ∨ (D (ε.1 * m) (ε.1 * L) ≤ d ∧ ε.1 * m < 1 / √2)) →
    ∀ (U : E d → ℝ) (p : PTwo (E d)), IsClass m L U → HasPotential p U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ →
      ∃ (p' s : PTwo (E d)) (U' : E d → ℝ), IsStrictPair ε m L δ p' s ∧ HasAnalyticDensity p'.meas ∧ ¬ IsGaussian p'.meas ∧ dist p' p < δ ∧
        IsClass m L U' ∧ HasPotential p' U' ∧ Near R δ k U' U := by
  obtain ⟨D, -, hD⟩ := exists_parameters
  refine ⟨D, fun d ε m L hm hmL hr U p hU hp R δ k hδ => ?_⟩
  obtain ⟨hd, lam, α, hl1, hl2, hα, hα1, hαe, 𝓛, _, _, M, n₀, J, hcub, hM⟩ := hD d ε m L hm hmL hr
  have : NeZero d := ⟨hd⟩
  obtain ⟨R₀, -, e, he, hnear⟩ := exists_near_dist_lt hm hU hp hδ
  obtain ⟨u, W, b, κ, hu, hb, hκ, hW, hbW, hWN⟩ := exists_background_class ε hα hα1 hm hl1 hl2 hU (max R R₀) (δ := min (δ / 2) (e / 2)) (by positivity) k
  obtain ⟨p', s, v, g1, g2, g3⟩ := background ε (lam := fun _ => lam) (α := fun _ => α) (fun _ => ⟨hα, hα1⟩) (fun _ => hαe) hu hb 𝓛 hcub fun _ => hM
  have hbg : HasGaussianMoment b.meas := by
    obtain ⟨-, -, -, h⟩ := target_moments (by linarith : 0 < m + κ) hW.contDiff_two hW.2.1
    rwa [← hbW] at h
  have g4 : Tendsto p' (𝓝[>] 0) (𝓝 b) := tendsto_of_logRatio hbg (g1.mono fun a h => h.2.2.2) fun δ hδ =>
    (g2 0 δ hδ).mono fun a h x => by simpa [norm_iteratedFDeriv_zero] using h x
  have g5 : Tendsto (fun a => dist (s a) (p' a)) (𝓝[>] 0) (𝓝 0) := by simpa using g3.dist g4
  have g6 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i ∈ Iic (max k 2), ∀ x, ‖iteratedFDeriv ℝ i (v a) x‖ ≤ min (min (δ / 2) (e / 2)) κ :=
    (eventually_all_finite (finite_Iic _)).2 fun i _ => g2 i _ (by positivity)
  obtain ⟨a, ⟨hng, han, hst, hlr⟩, h5, h6⟩ := (g1.and ((g5.eventually (gt_mem_nhds hδ)).and g6)).exists
  have hv2 : ∀ x, ‖iteratedFDeriv ℝ 2 (v a) x‖ ≤ κ := fun x => (h6 2 (mem_Iic.2 (le_max_right _ _)) x).trans (min_le_right _ _)
  have cv2 : ContDiff ℝ 2 (v a) := hlr.1.of_le (by simp)
  have hU' : IsClass m L fun x => W x - v a x := by
    refine ⟨hW.1.sub hlr.1, ?_, ?_⟩
    · have := hW.2.1.sub_small hW.contDiff_two cv2 hv2
      rwa [add_sub_cancel_right] at this
    · have := hW.2.2.sub_small hW.contDiff_two cv2 hv2
      rwa [sub_add_cancel] at this
  have hpU' : HasPotential (p' a) fun x => W x - v a x := hlr.hasPotential hbW hW.1.continuous.measurable
  have hN : Near (max R R₀) (min (δ / 2) (e / 2) + min (δ / 2) (e / 2)) k (fun x => W x - v a x) U := by
    refine Near.trans (fun i hi x hx => ?_) hWN
    have cWi : ContDiffAt ℝ i W x := (hW.1.of_le (by exact_mod_cast le_top)).contDiffAt
    have cvi : ContDiffAt ℝ i (v a) x := (hlr.1.of_le (by exact_mod_cast le_top)).contDiffAt
    have e1 : iteratedFDeriv ℝ i (fun x => W x - v a x) x = iteratedFDeriv ℝ i W x - iteratedFDeriv ℝ i (v a) x := iteratedFDeriv_sub_apply cWi cvi
    rw [e1, sub_sub_cancel_left, norm_neg]
    exact (h6 i (mem_Iic.2 (le_max_of_le_left hi)) x).trans (min_le_left _ _)
  have m1 : min (δ / 2) (e / 2) ≤ δ / 2 := min_le_left _ _
  have m2 : min (δ / 2) (e / 2) ≤ e / 2 := min_le_right _ _
  exact ⟨p' a, s a, _, ⟨hU'.mem hpU', hst, h5⟩, han, hng, hnear _ _ hU' hpU' (hN.mono (le_max_right _ _) (by linarith) (Nat.zero_le _)), hU', hpU',
    hN.mono (le_max_left _ _) (by linarith) le_rfl⟩

end SGF.Dense
