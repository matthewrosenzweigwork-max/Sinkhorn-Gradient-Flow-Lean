module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Strict.Cutoff
import SinkhornGradientFlow.Flow.SiteMass
import SinkhornGradientFlow.Strict.TransferFlow
import SinkhornGradientFlow.Strict.AnalyticApprox

/-! # A separating test at the scale of the sites, l. 10262–10311 (N220) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

theorem IsStrictEquilibrium.exists_discrete {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p s : PTwo V} {n : ℕ} {x : Fin n → V} {a : Fin n → ℝ} {κ : ℝ}
    (hs : IsStrictEquilibrium ε p x a s κ) : ∃ a' : Weights n, a'.1 = a ∧ s = discrete a' x := by
  have h1 : ∑ i, ENNReal.ofReal (a i) = 1 := by
    have h2 : s.meas univ = 1 := measure_univ
    rw [hs.law] at h2
    simpa using h2
  have h3 : ∑ i, a i = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (hs.weight_pos i).le, ENNReal.ofReal_eq_one] at h1; exact h1
  exact ⟨⟨a, fun i => (hs.weight_pos i).le, h3⟩, rfl, PTwo.ext_meas (by rw [hs.law, discrete_meas]; rfl)⟩

/-- the ball around a finite law contains analytic densities -/
theorem isGoodBall_ball_discrete {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {n : ℕ} (a : Weights n) (x : Fin n → V) {ρ : ℝ} (hρ : 0 < ρ) : IsGoodBall (Metric.ball (discrete a x) ρ) := by
  obtain ⟨q₀, h1, h2⟩ := exists_analytic_near_discrete a x hρ
  exact ⟨⟨_, _, hρ, rfl⟩, q₀, h1, h2⟩

variable {d : ℕ}

/-- **l. 10278–10296**: the radius `r` can be prescribed in Theorem 5.2 with `η = 1/4`, as soon as the balls of radius `4r` are disjoint and have mass
below `1/16`; the class of targets is that of `C²` potentials -/
theorem transfer_at_radius {d : ℕ} {m L : ℝ} (hm : 0 < m) (ε : Coeff) {p s : PTwo (E d)} (hp : p ∈ targetClass 2 m L) {n : ℕ} {x : Fin n → E d}
    {a : Fin n → ℝ} {κ : ℝ} (hs : IsStrictEquilibrium ε p x a s κ) {r : ℝ} (hr : 0 < r) (hd : ∀ i j, i ≠ j → 8 * r < dist (x i) (x j))
    (hmass : p.meas.real (⋃ i, Metric.closedBall (x i) (4 * r)) < 1 / 16) :
    ∃ 𝒰 B : Set (PTwo (E d)), IsOpen 𝒰 ∧ p ∈ 𝒰 ∧ IsGoodBall B ∧ (∃ ρ : ℝ, 0 < ρ ∧ B = Metric.ball s ρ) ∧ ∀ p' ∈ 𝒰 ∩ targetClass 2 m L, ∀ q,
      IsFlow (fun _ => ε) p' q → q 0 ∈ B → ∀ t : ℝ, 0 ≤ t → 1 / 2 ≤ gap (siteCutoff x r) (q t) p' := by
  have slc {p : PTwo (E d)} (hp : p ∈ targetClass 2 m L) : IsStronglyLogConcave m p := let ⟨U, h1, h2, _, h3⟩ := hp; ⟨U, h1, h2, h3⟩
  obtain ⟨a, rfl, rfl⟩ := hs.exists_discrete
  have hn : NeZero n := ⟨fun h0 => by subst h0; simpa using a.2.2⟩
  obtain ⟨b, hb, K, hK⟩ := exists_uniform_gaussianMoment_slc hm p
  -- a step that satisfies the condition of the basin
  obtain ⟨hs', hh, hh2⟩ : ∃ hs' : ℝ, 0 < hs' ∧ hs' < 2 / forceBound ε p a x := by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exfalso
      have h1 : (⋃ i, Metric.closedBall (x i) (4 * r)) = univ := eq_univ_of_forall fun y =>
        mem_iUnion.2 ⟨⟨0, NeZero.pos n⟩, by rw [Subsingleton.elim y (x ⟨0, NeZero.pos n⟩)]; exact Metric.mem_closedBall_self (by positivity)⟩
      rw [h1, probReal_univ] at hmass
      norm_num at hmass
    have : NeZero d := ⟨hd0.ne'⟩
    have h0 : 0 < forceBound ε p a x := by
      let i : Fin n := ⟨0, NeZero.pos n⟩
      let v := EuclideanSpace.basisFun (Fin d) ℝ 0
      have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 0
      have h1 := hs.strict i v
      have h2 := abs_le.1 (abs_real_inner_le_norm (fderiv ℝ (velocity ε (discrete a x) p) (x i) v) v)
      have h3 := (fderiv ℝ (velocity ε (discrete a x) p) (x i)).le_opNorm v
      have h4 : ‖fderiv ℝ (velocity ε (discrete a x) p) (x i)‖ ≤ forceBound ε p a x :=
        (le_ciSup (f := fun i => ‖fderiv ℝ (velocity ε (discrete a x) p) (x i)‖) (finite_range _).bddAbove i).trans (le_max_right _ _)
      rw [hv] at h1 h2 h3
      linarith [hs.rate_pos, h2.1]
    exact ⟨1 / forceBound ε p a x, by positivity, by gcongr; norm_num⟩
  obtain ⟨δ, c, c₀, hδ, hc, hc₀, hcr, hD, H⟩ := exists_transfer_core ((slc hp).hasGaussianMoment hm) hs hh hh2 hr
    (fun i j hij => by rw [← dist_eq_norm]; linarith [hd i j hij]) hb K
  set β := min δ (1 / (4 * (n + 1))) with hβ
  have hβ0 : 0 < β := lt_min hδ (by positivity)
  have hnβ : n * β ≤ 1 / 4 := by
    have h1 : β ≤ 1 / (4 * (n + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hφp : ∫ y, siteCutoff x r y ∂p.meas < 1 / 4 := by
    have hS : MeasurableSet (⋃ i, Metric.closedBall (x i) (4 * r)) := MeasurableSet.iUnion fun i => Metric.isClosed_closedBall.measurableSet
    refine lt_of_le_of_lt ?_ (hmass.trans (by norm_num))
    calc _ ≤ ∫ y, (⋃ i, Metric.closedBall (x i) (4 * r)).indicator (fun _ => (1 : ℝ)) y ∂p.meas := by
          refine integral_mono (integrable_siteCutoff x hr p) ((integrable_const _).indicator hS) fun y => ?_
          by_cases hy : siteCutoff x r y = 0
          · rw [hy]; exact indicator_nonneg (fun _ _ => zero_le_one) _
          · have h1 := mem_cthickening_of_siteCutoff_ne hr hy
            rw [(finite_range x).isCompact.cthickening_eq_biUnion_closedBall (by positivity), biUnion_range] at h1
            rw [indicator_of_mem h1]; exact (siteCutoff_mem x r y).2
      _ = _ := by rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
  have hO : IsOpen {p : PTwo (E d) | ∫ y, siteCutoff x r y ∂p.meas < 1 / 4} := by
    let F : BoundedContinuousFunction (E d) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (siteCutoff x r) (continuous_siteCutoff x hr) 1 fun y => by
      rw [Real.norm_of_nonneg (siteCutoff_mem x r y).1]; exact (siteCutoff_mem x r y).2
    exact isOpen_lt ((ProbabilityMeasure.continuous_integral F).comp (WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := E d)))
      continuous_const
  obtain ⟨ρ, hρ, hev⟩ : ∃ ρ > 0, ∀ q₀ ∈ Metric.ball (discrete a x) ρ, (q₀ : ProbabilityMeasure (E d)) ∈ siteNhd a x c₀ β :=
    Metric.mem_nhds_iff.1 ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := E d)).continuousAt.preimage_mem_nhds
      ((isOpen_siteNhd a x c₀ β).mem_nhds (discrete_mem_siteNhd a x c₀ hβ0)))
  refine ⟨Metric.ball p (min δ 1) ∩ {p | ∫ y, siteCutoff x r y ∂p.meas < 1 / 4}, Metric.ball (discrete a x) ρ, Metric.isOpen_ball.inter hO,
    ⟨Metric.mem_ball_self (lt_min hδ one_pos), hφp⟩, isGoodBall_ball_discrete a x hρ, ⟨ρ, hρ, rfl⟩, fun p' hp' q hq hq0 t ht => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp'
  have h1' := Metric.mem_ball.1 h1
  have hg : ∀ i, a.1 i - β ≤ (q 0).meas.real (Metric.closedBall (x i) c₀) := fun i => (hev (q 0) hq0 i).le.trans (integral_bump_le (x i) hc₀ (q 0))
  obtain ⟨y, hy1, hy2⟩ := hq.mass_near_centers hm (slc h3) hh hc₀ (θ := n * β)
    (fun h hh' => (H ε p' (by simp [hδ.le]) (h1'.le.trans (min_le_left _ _)) (hK p' (Metric.mem_ball.2 (h1'.trans_le (min_le_right _ _))) (slc h3)) h hh').1
      (q 0) β (min_le_left _ _) hg) ht
  have he : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h4 := le_integral_siteCutoff hr (by nlinarith : 2 * c₀ * Real.exp (-c * t) ≤ r) hy1 hy2
  have h5 : ∫ y, siteCutoff x r y ∂p'.meas < 1 / 4 := h2
  rw [gap]; linarith

/-- a `1`-Lipschitz function separates two laws at most as much as `W₁` -/
theorem gap_le_W1_of_lipschitz {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {f : V → ℝ} (hf : LipschitzWith 1 f) (q p : PTwo V) : gap f q p ≤ W1 q p := by
  have hfi (r : PTwo V) : Integrable f r.meas := by
    refine ((integrable_const |f 0|).add r.integrable_norm).mono' hf.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h1 := hf.dist_le_mul x 0
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_zero_right] at h1
    have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    linarith
  obtain ⟨π, hπ, h1⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist (p := 1) (by norm_num) (by norm_num) q.meas p.meas ⟨_, isCoupling_prod q.meas p.meas⟩
  have h2 : wassersteinEDist 1 q.meas p.meas ≠ ⊤ :=
    ne_top_of_le_ne_top (WassersteinSpace.wassersteinEDist_ne_top measurable_edist q p) (wassersteinEDist_mono_exponent (by norm_num) _ _)
  have h3 := (hπ.integrable_comp_fst (hfi q)).sub (hπ.integrable_comp_snd (hfi p))
  have h4 : gap f q p = ∫ z : V × V, (f z.1 - f z.2) ∂π := by
    rw [gap, integral_sub (hπ.integrable_comp_fst (hfi q)) (hπ.integrable_comp_snd (hfi p)), hπ.integral_comp_fst (hfi q).1, hπ.integral_comp_snd (hfi p).1]
  rw [h4, W1, ← h1, eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
  refine (Real.le_norm_self _).trans ((norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono ?_ (lintegral_mono fun z => ?_)))
  · rw [← eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable, h1]; exact h2
  · rw [ofReal_norm, eNorm_eq_self, ← eDist_eq_eNorm_sub]
    simpa using hf z.1 z.2

/-- **(sh:gap), first inequality, l. 10297–10300**: `2rφ` is bounded and 1-Lipschitz, so its gap is at most `W₁` -/
theorem gap_le_W1 {d n : ℕ} [NeZero n] (x : Fin n → E d) {r : ℝ} (hr : 0 < r) (q p : PTwo (E d)) :
    LipschitzWith 1 (fun y => 2 * r * siteCutoff x r y) ∧ (∀ y, |2 * r * siteCutoff x r y| ≤ 2 * r) ∧
      gap (fun y => 2 * r * siteCutoff x r y) q p = 2 * r * gap (siteCutoff x r) q p ∧ gap (fun y => 2 * r * siteCutoff x r y) q p ≤ W1 q p := by
  have h1 : LipschitzWith 1 (fun y => 2 * r * siteCutoff x r y) := LipschitzWith.of_dist_le_mul fun y z => by
    have h2 := (lipschitzWith_siteCutoff x hr).dist_le_mul y z
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * r), ← Real.dist_eq]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    change 2 * r * (1 / (2 * r) * dist y z) = 1 * dist y z
    field_simp
  refine ⟨h1, fun y => ?_, ?_, gap_le_W1_of_lipschitz h1 q p⟩
  · rw [abs_of_nonneg (mul_nonneg (by positivity) (siteCutoff_mem x r y).1)]
    exact mul_le_of_le_one_right (by positivity) (siteCutoff_mem x r y).2
  · rw [gap, gap, integral_const_mul, integral_const_mul, mul_sub]

/-- **N220, (sh:gap)**, l. 10264–10311: `ι` depends on `d`, `L` and the constant `c` of the separation only, so it is the same for all factors `v` and
all orders `k` -/
theorem separating_test (d : ℕ) [NeZero d] (L : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ι : ℝ, 0 < ι ∧ ∀ (ε : Coeff) (p s : PTwo (E d)) (n : ℕ) (x : Fin n → E d)
    (a : Fin n → ℝ) (κ l : ℝ), 0 < l → l ≤ 1 → 4 * (ι * l) < 1 → p ∈ targetClass 2 1 L → IsStrictEquilibrium ε p x a s κ →
    (∀ i j, i ≠ j → c * l ≤ dist (x i) (x j)) → ∃ 𝒰 B : Set (PTwo (E d)), IsOpen 𝒰 ∧ p ∈ 𝒰 ∧ IsGoodBall B ∧ ∀ p' ∈ 𝒰 ∩ targetClass 2 1 L, ∀ q,
      IsFlow (fun _ => ε) p' q → q 0 ∈ B → ∀ t : ℝ, 0 ≤ t →
        ι * l ≤ gap (fun y => 2 * (ι * l) * siteCutoff x (ι * l) y) (q t) p' ∧ gap (fun y => 2 * (ι * l) * siteCutoff x (ι * l) y) (q t) p' ≤ W1 (q t) p' := by
  obtain ⟨C, hC, h1⟩ := mass_near_sites d L hc
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  -- `ι` with `C ι^d < 1/16` and `16 ι < c`
  set ι := min (min 1 (c / 32)) (1 / (32 * C)) with hι
  have hι0 : 0 < ι := by positivity
  have hι1 : ι ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hι2 : ι ≤ c / 32 := (min_le_left _ _).trans (min_le_right _ _)
  have hι3 : C * ι ^ d < 1 / 16 := by
    have h2 : ι ^ d ≤ ι := pow_le_of_le_one hι0.le hι1 hd.ne'
    have h3 : ι ≤ 1 / (32 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith
  refine ⟨ι, hι0, fun ε p s n x a κ l hl hl1 hr hp hs hx => ?_⟩
  have hn : NeZero n := ⟨fun h0 => by
    obtain ⟨a', -, -⟩ := hs.exists_discrete
    subst h0; simpa using a'.2.2⟩
  have hr0 : 0 < ι * l := by positivity
  obtain ⟨𝒰, B, u1, u2, u3, -, u4⟩ := transfer_at_radius one_pos ε hp hs hr0
    (fun i j hij => by have := hx i j hij; nlinarith) ((h1 p hp n x l ι hl hl1 hι0 (by linarith) hr hx).trans_lt hι3)
  refine ⟨𝒰, B, u1, u2, u3, fun p' hp' q hq hq0 t ht => ?_⟩
  obtain ⟨_, _, g1, g2⟩ := gap_le_W1 x hr0 (q t) p'
  refine ⟨?_, g2⟩
  rw [g1]
  have := mul_le_mul_of_nonneg_left (u4 p' hp' q hq hq0 t ht) (by positivity : 0 ≤ 2 * (ι * l))
  linarith

end SGF
