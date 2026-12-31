module
public import SinkhornGradientFlow.Generic.FailureNearGaussian
public import SinkhornGradientFlow.Dense.GenericFailure
public import SinkhornGradientFlow.Nested.FixedThenDecreasing
public import SinkhornGradientFlow.Nested.MeanRows
public import SinkhornGradientFlow.Nested.CostRows
public import SinkhornGradientFlow.Nested.PlanGainUpper
public import SinkhornGradientFlow.Generic.GaussianClass
public import SinkhornGradientFlow.Generic.LogRatio
public import SinkhornGradientFlow.Flow.TestTracking
public import SinkhornGradientFlow.Flow.StartFailureProved
public import SinkhornGradientFlow.Flow.SharpRegularization
public import SinkhornGradientFlow.Flow.GaussianEntropy
public import SinkhornGradientFlow.Iteration.Discard

/-! # Three short statements of the introduction and Section 2 (l. 279–283, 416–418, 698–701, 1465–1466)

`kept_of_gap` goes through
`fixed_then_decreasing` with the distance `a / (K + 1)`, `K` a Lipschitz constant of the cutoff. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **l. 416–418**: for `σ² ≥ 12ε` the first condition holds for the covariance `σ² I_d`, whose precision is `1/σ²` -/
theorem explicit_scale_first {d : ℕ} (hd : 3 ≤ d) (ε : Coeff) {σ : ℝ} (h : 12 * ε.1 ≤ σ ^ 2) :
    ε.1 * (1 / σ ^ 2) < 1 / √132 ∧ ExplicitRange d (ε.1 * (1 / σ ^ 2)) := by
  have hε := ε.2
  have hσ : 0 < σ ^ 2 := by linarith
  have h1 : ε.1 * (1 / σ ^ 2) ≤ 1 / 12 := by rw [mul_one_div, div_le_div_iff₀ hσ (by norm_num)]; linarith
  have h2 : ε.1 * (1 / σ ^ 2) < 1 / √132 := by
    refine h1.trans_lt (one_div_lt_one_div_of_lt (by positivity) ?_)
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨h2, Or.inl ⟨hd, h2⟩⟩

theorem map_smul_gaussian {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {l : ℝ} (hl : 0 < l) :
    (multivariateGaussian 0 S).map (fun x : E d => l • x) = multivariateGaussian 0 (l ^ 2 • S) := by
  have hS' : (l ^ 2 • S).PosDef := hS.smul (by positivity)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_smul, charFun_multivariateGaussian hS.posSemidef, charFun_multivariateGaussian hS'.posSemidef]
  congr 1
  simp only [inner_zero_right, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, WithLp.ofLp_smul, smul_eq_mul]
  push_cast; ring

/-- **l. 1465–1466**: the dilation `x ↦ l x` changes the precision `Λ` to `l⁻² Λ`, and the first condition holds for all large `l` -/
theorem dilated_first_range {d : ℕ} (hd : 3 ≤ d) (ε : Coeff) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {lam : ℝ}
    (hlam : IsGreatest (spectrum ℝ Λ) lam) : ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l ≥ l₀,
      (multivariateGaussian 0 Λ⁻¹).map (fun x : E d => l • x) = multivariateGaussian 0 ((l ^ 2)⁻¹ • Λ)⁻¹ ∧
      ((l ^ 2)⁻¹ • Λ).PosDef ∧ IsGreatest (spectrum ℝ ((l ^ 2)⁻¹ • Λ)) ((l ^ 2)⁻¹ * lam) ∧
      ε.1 * ((l ^ 2)⁻¹ * lam) < 1 / √132 ∧ ExplicitRange d (ε.1 * ((l ^ 2)⁻¹ * lam)) := by
  have hε := ε.2
  have hm : 0 < 1 / √132 := by positivity
  have ht : Tendsto (fun l : ℝ => ε.1 * ((l ^ 2)⁻¹ * lam)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)).mul_const lam |>.const_mul ε.1
    simpa using h
  obtain ⟨l₁, h₁⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hm))
  refine ⟨max l₁ 1, by positivity, fun l hl => ?_⟩
  have l0 : 0 < l := one_pos.trans_le ((le_max_right _ _).trans hl)
  have l2 : 0 < (l ^ 2)⁻¹ := by positivity
  have h2 := h₁ l ((le_max_left _ _).trans hl)
  refine ⟨?_, hΛ.smul l2, ?_, h2, Or.inl ⟨hd, h2⟩⟩
  · rw [map_smul_gaussian hΛ.inv l0]
    congr 1
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Λ).1 hΛ.isUnit), smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · have e : spectrum ℝ ((l ^ 2)⁻¹ • Λ) = (fun x => (l ^ 2)⁻¹ * x) '' spectrum ℝ Λ := by
      ext x
      rw [spectrum.mem_iff, Set.mem_image]
      have h3 (y : ℝ) : algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) ((l ^ 2)⁻¹ * y) - (l ^ 2)⁻¹ • Λ =
          (Units.mk0 _ l2.ne') • (algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) y - Λ) := by
        rw [Units.smul_mk0, smul_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
      have h4 (y : ℝ) : ¬ IsUnit (algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) ((l ^ 2)⁻¹ * y) - (l ^ 2)⁻¹ • Λ) ↔ y ∈ spectrum ℝ Λ := by
        rw [h3, isUnit_smul_iff, spectrum.mem_iff]
      constructor
      · intro hx
        have h5 : (l ^ 2)⁻¹ * (l ^ 2 * x) = x := by field_simp
        exact ⟨l ^ 2 * x, (h4 _).1 (by rwa [h5]), h5⟩
      · rintro ⟨y, hy, rfl⟩; exact (h4 y).2 hy
    rw [e]
    exact ⟨mem_image_of_mem _ hlam.1, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hlam.2 hx) l2.le⟩

/-- **l. 279–283**: the point mass at the mean of `p` is stationary, and the constant flow is a flow, for every target in `𝒫₂` and all coefficients -/
theorem point_mass_flow (p : PTwo V) : ∃ s : PTwo V, s.meas = Measure.dirac (∫ y, y ∂p.meas) ∧ (∀ ε : Coeff, IsStationary ε s p) ∧
    ∀ e : ℝ → Coeff, IsFlow e p fun _ => s := by
  set a := ∫ y, y ∂p.meas with ha
  obtain ⟨s, hs⟩ := exists_pointMass a
  have hv (e : Coeff) : velocity e s p a = 0 := by
    rw [velocity, condMean_pointMass e hs, condMean_pointMass e hs, hs, integral_dirac, ← ha, sub_self]
  refine ⟨s, hs, fun ε x hx => ?_, fun e => ?_⟩
  · have hxa : x = a := by
      by_contra hne
      have h1 := (Measure.mem_support_iff_forall x).1 hx _ (isOpen_compl_singleton.mem_nhds hne)
      rw [hs, Measure.dirac_apply' _ (measurableSet_singleton a).compl] at h1
      simp at h1
    rw [hxa]; exact hv ε
  · have hl : lawOf ((memLp_const a).toLp (fun _ : Unit => a) : Lp V 2 (Measure.dirac ())) = s := by
      refine PTwo.ext_meas ?_
      rw [lawOf_meas, Measure.map_congr (memLp_const a).coeFn_toLp, hs]; simp
    refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ => (memLp_const a).toLp _,
      ⟨fun _ => 0, fun t _ => ?_, fun t _ => ⟨by simp, by simp⟩⟩, fun t _ => hl.symm⟩
    filter_upwards [(memLp_const a).coeFn_toLp (μ := Measure.dirac ()) (p := 2), Lp.coeFn_zero V 2 (Measure.dirac ())] with w h1 h2
    rw [h2, h1, hl, hv, Pi.zero_apply]

/-- the flow from `q₀` stays at a distance `c > 0` from `p` while the coefficient is kept at `ε`, for as long as we please, and converges to `p` if the
coefficient then decreases to zero; `c` depends neither on the time `T` nor on the later coefficients -/
@[expose] def KeptThenConverges (ε : Coeff) (p q₀ : PTwo V) : Prop :=
  ∃ c : ℝ, 0 < c ∧ (∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, c ≤ dist (q t) p) ∧
    ∀ T ≥ 0, ∀ e : ℝ → Coeff, (∀ t ∈ Icc 0 T, e t = ε) → AntitoneOn (fun t => (e t).1) (Ici 0) → Tendsto (fun t => (e t).1) atTop (𝓝 0) →
      (∃ q, IsFlow e p q ∧ q 0 = q₀) ∧
        ∀ q, IsFlow e p q → q 0 = q₀ → (∀ t ∈ Icc 0 T, c ≤ dist (q t) p) ∧ Tendsto q atTop (𝓝 p)

/-- **l. 698–701**: a discrepancy seen by one Lipschitz function for all time is enough -/
theorem kept_of_gap (ε : Coeff) {p q₀ : PTwo V} (hp : HasGaussianMoment p.meas) (hq : q₀.meas ≪ volume) {φ : V → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) {a : ℝ}
    (ha : 0 < a) (H : ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, a ≤ gap φ (q t) p) : KeptThenConverges ε p q₀ := by
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  have H' : ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, a / (K + 1) ≤ dist (q t) p := by
    intro q hf h0 t ht
    rw [div_le_iff₀ hK0]
    have h1 := (H q hf h0 t ht).trans ((le_abs_self _).trans (StartText.abs_gap_le_mul_dist hφ (q t) p))
    nlinarith [dist_nonneg (x := q t) (y := p)]
  refine ⟨a / (K + 1), by positivity, H', fun T hT e he hanti hlim => ⟨?_, fixed_then_decreasing ε hp hq H' hT e he hanti hlim⟩⟩
  obtain ⟨X, h0, hX⟩ := ((cooling hp hq e hanti hlim).1 V q₀.meas (idLp q₀) (lawOf_idLp q₀)).1
  exact ⟨fun t => lawOf (X t), ⟨V, inferInstance, q₀.meas, inferInstance, X, hX, fun _ _ => rfl⟩, by simp only [h0, lawOf_idLp]⟩

theorem HasAnalyticDensity.absolutelyContinuous_volume {q : Measure V} (h : HasAnalyticDensity q) : q ≪ volume := by
  obtain ⟨ρ, -, -, rfl⟩ := h
  exact withDensity_absolutelyContinuous _ _

/-- **l. 698–701** for the counterexamples of Theorem 2.6; the first five clauses are those of the theorem -/
theorem near_gaussian_kept : ∃ D : ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (Λ : Matrix (Fin d) (Fin d) ℝ),
    Λ.PosDef → ∀ lam, IsGreatest (spectrum ℝ Λ) lam →
    (ExplicitRange d (ε.1 * lam) ∨ (D (ε.1 * lam) ≤ d ∧ ε.1 * lam < 1 / √2)) →
    ∃ (p q₀ : ℕ → PTwo (E d)) (v : ℕ → E d → ℝ), (∀ j, ¬ IsGaussian (p j).meas) ∧
      (∀ j, HasAnalyticDensity (p j).meas ∧ HasAnalyticDensity (q₀ j).meas) ∧
      (∀ j, ContDiff ℝ ∞ (v j) ∧ (p j).meas = (multivariateGaussian 0 Λ⁻¹).withDensity
        fun x => ENNReal.ofReal (Real.exp (v j x))) ∧
      (∀ k : ℕ, ∀ δ > 0, ∀ᶠ j in atTop, ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ δ) ∧
      Tendsto (fun j => dist (q₀ j) (p j)) atTop (𝓝 0) ∧
      ∀ j, KeptThenConverges ε (p j) (q₀ j) := by
  obtain ⟨D, hD⟩ := failure_near_gaussian
  refine ⟨D, fun d ε Λ hΛ lam hlam hr => ?_⟩
  obtain ⟨p, q₀, v, h1, h2, h3, h4, h5, h6⟩ := hD d ε Λ hΛ lam hlam hr
  have hG : HasFiniteMoment 2 (multivariateGaussian (0 : E d) Λ⁻¹) := hasFiniteMoment_iff_memLp_id.2 IsGaussian.memLp_two_id
  obtain ⟨γ, hγ⟩ : ∃ γ : PTwo (E d), γ.meas = multivariateGaussian 0 Λ⁻¹ :=
    ⟨WassersteinSpace.mk ⟨multivariateGaussian 0 Λ⁻¹, inferInstance⟩ hG, PTwo.meas_mk _ _⟩
  obtain ⟨m, L, hm, -, hmem⟩ := exists_targetClass_gaussian hΛ.inv hγ
  have hg := Lin.hasGaussianMoment_of_mem hm hmem
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h4 0 1 one_pos)
  have hshift : Tendsto (fun j : ℕ => j + J) atTop atTop := tendsto_add_atTop_nat J
  refine ⟨fun j => p (j + J), fun j => q₀ (j + J), fun j => v (j + J), fun j => h1 _, fun j => h2 _, fun j => h3 _,
    fun k δ hδ => hshift.eventually (h4 k δ hδ), h5.comp hshift, fun j => ?_⟩
  obtain ⟨φ, ⟨-, ⟨K, hφ⟩, -⟩, hf, -⟩ := h6 (j + J)
  have hr' : HasLogRatio (p (j + J)) γ (v (j + J)) := ⟨(h3 _).1, by rw [hγ]; exact (h3 _).2⟩
  exact kept_of_gap ε (hr'.hasGaussianMoment hg fun x => hJ _ (Nat.le_add_left _ _) 0 le_rfl x) (h2 _).2.absolutelyContinuous_volume hφ
    (by norm_num) hf

/-- **l. 698–701** for the counterexamples of Theorem 2.7: the targets of an open dense set at each distance `r`, and one analytic target for all `r` -/
theorem generic_kept : ∃ D : ℝ → ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (m L : ℝ), 0 < m → m < L →
    (ExplicitRange d (ε.1 * m) ∨ (D (ε.1 * m) (ε.1 * L) ≤ d ∧ ε.1 * m < 1 / √2)) →
    (∀ r > 0, ∃ O : Set (PTwo (E d)), IsRelOpenDense (targetClass ⊤ m L) O ∧
      ∀ p ∈ O, ∃ q₀ : PTwo (E d), HasAnalyticDensity q₀.meas ∧ dist q₀ p < r ∧ KeptThenConverges ε p q₀) ∧
    ∃ p ∈ targetClass ⊤ m L, HasAnalyticDensity p.meas ∧
      ∀ r > 0, ∃ q₀ : PTwo (E d), HasAnalyticDensity q₀.meas ∧ dist q₀ p < r ∧ KeptThenConverges ε p q₀ := by
  obtain ⟨D, hD⟩ := generic_failure
  refine ⟨D, fun d ε m L hm hmL hr => ?_⟩
  obtain ⟨h1, -, p, hp, hpa, h3⟩ := hD d ε m L hm hmL hr
  have key {J : Set Coeff} (hJ : ε ∈ J) {r a : ℝ} (ha : 0 < a) {B : Set (PTwo (E d))} {φ : E d → ℝ} {hs C : ℝ} (hB : IsGoodBall B) (hφ : IsCutoff φ)
      {p : PTwo (E d)} (hp : p ∈ targetClass ⊤ m L) (hF : FailsOnBall J r a B φ hs C p) :
      ∃ q₀ : PTwo (E d), HasAnalyticDensity q₀.meas ∧ dist q₀ p < r ∧ KeptThenConverges ε p q₀ := by
    obtain ⟨-, q₀, hq, hqa⟩ := hB
    obtain ⟨-, ⟨K, hK⟩, -⟩ := hφ
    obtain ⟨f1, f2, -⟩ := hF q₀ hq
    exact ⟨q₀, hqa, f1, kept_of_gap ε (Lin.hasGaussianMoment_of_mem hm hp) hqa.absolutelyContinuous_volume hK ha (f2 ε hJ)⟩
  obtain ⟨O, hO, -⟩ := h1 (1 / 4) (by norm_num) (by norm_num)
  refine ⟨fun r hr0 => ⟨O r, (hO r hr0).1, fun p hpO => ?_⟩, p, hp, hpa, fun r hr0 => ?_⟩
  · obtain ⟨𝒰, B, φ, hs, C, J, -, hpU, hB, hφ, -, -, -, hJ, hF⟩ := (hO r hr0).2.1 p hpO
    have hpK := (hO r hr0).1.1 hpO
    exact key hJ (by norm_num) hB hφ hpK (hF p ⟨hpU, hpK⟩)
  · obtain ⟨B, φ, hs, C, hB, hφ, -, -, hF⟩ := h3 r hr0
    exact key (mem_singleton ε) (by norm_num) hB hφ hp hF

/-- **l. 698–701** for the counterexamples of Theorem 2.11 with Gaussian initial data: every absolutely continuous initial measure near the standard Gaussian,
in particular the Gaussian itself, and every target of the class near `p` -/
theorem gaussian_start_kept : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ ε₀ : ℝ, ∀ ε : Coeff, ε₀ ≤ ε.1 →
    ∃ (p : PTwo (E d)) (U : E d → ℝ) (m : ℝ), HasPotential p U ∧ AnalyticOnNhd ℝ U univ ∧ ∫ x, x ∂p.meas = 0 ∧ 0 < m ∧ HessianGE m U ∧
      HessianLE ((1 + δ) * m) U ∧ ∀ γ : PTwo (E d), γ.meas = stdGaussian (E d) → KeptThenConverges ε p γ ∧
      ∃ 𝒱 𝒰 : Set (PTwo (E d)), IsOpen 𝒱 ∧ γ ∈ 𝒱 ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
        ∀ q₀ ∈ 𝒱, q₀.meas ≪ volume → ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m ((1 + δ) * m), KeptThenConverges ε p' q₀ := by
  filter_upwards [gaussian_start_failure] with d hd δ hδ
  obtain ⟨ε₀, h⟩ := hd δ hδ
  refine ⟨ε₀, fun ε hε => ?_⟩
  obtain ⟨p, U, φ, h₀, m, h1, h2, h3, ⟨a, b, -, -, hb⟩, -, -, h4, h5, h6, h7⟩ := h ε hε
  refine ⟨p, U, m, h1, h2, h3, h4, h5, h6, fun γ hγ => ?_⟩
  obtain ⟨𝒱, 𝒰, k1, k2, k3, k4, k5⟩ := h7 γ hγ
  have key : ∀ q₀ ∈ 𝒱, q₀.meas ≪ volume → ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m ((1 + δ) * m), KeptThenConverges ε p' q₀ := fun q₀ hq hac p' hp' =>
    kept_of_gap ε (Lin.hasGaussianMoment_of_mem h4 hp'.2) hac hb (by norm_num) (k5 q₀ hq p' hp').1
  exact ⟨key γ k2 (hγ ▸ (rnDeriv_stdGaussian_le d).1) p ⟨k4, U, h2.contDiff.of_le le_top, h5, h6, h1⟩, 𝒱, 𝒰, k1, k2, k3, k4, key⟩

/-- **l. 698–701** for the counterexamples of Corollary 7.2, with an anisotropic Gaussian as initial measure and every coefficient -/
theorem anisotropic_start_kept : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∀ ε : Coeff,
    ∃ (S : Matrix (Fin d) (Fin d) ℝ) (γ p : PTwo (E d)) (U : E d → ℝ) (m : ℝ), S.PosDef ∧ (∀ c : ℝ, S ≠ c • 1) ∧ γ.meas = multivariateGaussian 0 S ∧
      HasPotential p U ∧ AnalyticOnNhd ℝ U univ ∧ 0 < m ∧ HessianGE m U ∧ HessianLE ((1 + δ) * m) U ∧ KeptThenConverges ε p γ := by
  filter_upwards [anisotropic_start_failure] with d hd δ hδ ε
  obtain ⟨S, γ, κ, hS, hc, hγ, hκ, p, U, φ, h₀, m, h1, h2, -, ⟨a, b, -, -, hb⟩, -, -, h4, h5, h6, 𝒱, 𝒰, -, k2, -, k4, k5⟩ := hd δ hδ ε
  have hp : p ∈ 𝒰 ∩ targetClass ⊤ m ((1 + δ) * m) := ⟨k4, U, h2.contDiff.of_le le_top, h5, h6, h1⟩
  exact ⟨S, γ, p, U, m, hS, hc, hγ, h1, h2, h4, h5, h6, kept_of_gap ε (Lin.hasGaussianMoment_of_mem h4 hp.2) (gaussian_absolutelyContinuous hS hγ) hb hκ
    (k5 γ k2 p hp).1⟩

/-- **l. 698–701** for the lower bound of Theorem 2.13: absolutely continuous initial measures in the ball `B`, all targets of the class near `p` -/
theorem sharp_kept (d : ℕ) (hd : 3 ≤ d) (Λ : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (m L : ℝ) (ε : Coeff), 0 < m → m < L → L / m = Λ → m * ε.1 < δ →
    ∃ p ∈ targetClass (V := E d) ⊤ m L, HasAnalyticDensity p.meas ∧ ∃ B 𝒰 : Set (PTwo (E d)), IsGoodBall B ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
      ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m L, ∀ q₀ ∈ B, q₀.meas ≪ volume → KeptThenConverges ε p' q₀ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, C, δ, hc, -, hδ, H⟩ := sharp_regularization d Λ
  refine ⟨min δ 1, by positivity, fun m L ε hm hmL hL hme => ?_⟩
  obtain ⟨p, hp, hpa, B, 𝒰, φ, hB, hU, hpU, -, hφ, h⟩ := (H m L ε hm hmL hL (hme.trans_le (min_le_left _ _))).2 hd
  refine ⟨p, hp, hpa, B, 𝒰, hB, hU, hpU, fun p' hp' q₀ hq hac => ?_⟩
  have hε := ε.2
  have h1 : m * ε.1 < 1 := hme.trans_le (min_le_right _ _)
  have h2 : 0 ≤ Real.log (1 / (m * ε.1)) := Real.log_nonneg ((one_le_div (by positivity)).2 h1.le)
  have h3 : 0 < sharpRate m ε.1 := Real.sqrt_pos.2 (by positivity)
  exact kept_of_gap ε (Lin.hasGaussianMoment_of_mem hm hp'.2) hac hφ (by positivity) fun q hf h0 t ht => (h p' hp' q hf (h0 ▸ hq) t ht).1

end SGF
