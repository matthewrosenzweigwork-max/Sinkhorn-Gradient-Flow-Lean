module
public import SinkhornGradientFlow.Linear.LabelField
public import SinkhornGradientFlow.Linear.PlanLipschitz
public import SinkhornGradientFlow.Linear.PerturbedRows
public import SinkhornGradientFlow.Linear.Displacement

/-! # Comparison of a conditional mean with an explicit nearby plan

Support for the differentiation of the conditional means (l. 5340–5412). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m : ℝ}

section maps
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

theorem condMeanLp_compMeasurePreserving (ε : Coeff) (ν : PTwo V) {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P) (X : Lp V 2 P) :
    condMeanLp ε ν (Lp.compMeasurePreserving φ hφ X) = Lp.compMeasurePreserving φ hφ (condMeanLp ε ν X) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_condMeanLp ε ν (Lp.compMeasurePreserving φ hφ X), Lp.coeFn_compMeasurePreserving (condMeanLp ε ν X) hφ,
    Lp.coeFn_compMeasurePreserving X hφ, hφ.quasiMeasurePreserving.ae (coeFn_condMeanLp ε ν X)] with w h1 h2 h3 h4
  rw [h1, h2, h3, Function.comp_apply, Function.comp_apply, h4, lawOf_compMeasurePreserving]

theorem compL_compMeasurePreserving {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P) {F : V → V} (X : Lp V 2 P) (h : MemLp (fun w => F (X w)) 2 P) :
    compL F (Lp.compMeasurePreserving φ hφ X) = Lp.compMeasurePreserving φ hφ (compL F X) := by
  have h0 := Lp.coeFn_compMeasurePreserving X hφ
  have h' : MemLp (fun w => F (Lp.compMeasurePreserving φ hφ X w)) 2 P' :=
    (h.comp_measurePreserving hφ).ae_eq (h0.mono fun w hw => by simp only [hw, Function.comp_apply])
  refine Lp.ext ?_
  filter_upwards [coeFn_compL h', Lp.coeFn_compMeasurePreserving (compL F X) hφ, h0, hφ.quasiMeasurePreserving.ae (coeFn_compL h)] with w h1 h2 h3 h4
  rw [h1, h2, h3, Function.comp_apply, Function.comp_apply, h4]

end maps

theorem memLp_condMean_comp' (hm : 0 < m) (hp : IsStronglyLogConcave m p) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Lp V 2 P) : MemLp (fun w => condMean ε p p (X w)) 2 P := by
  have hL := lipschitzWith_condMean (ε := ε) hm hp
  have h1 : MemLp (fun w => condMean ε p p (X w) - condMean ε p p 0) 2 P := by
    refine (Lp.memLp X).of_le_mul (c := (2 / (m * ε.1)).toNNReal)
      ((hL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable X)).sub aestronglyMeasurable_const) (ae_of_all _ fun w => ?_)
    have := hL.dist_le_mul (X w) 0
    rwa [dist_eq_norm, dist_zero_right] at this
  exact (h1.add (memLp_const (condMean ε p p 0))).ae_eq (ae_of_all _ fun w => by simp)

theorem law_le_of_density {q : PTwo V} {ϱ : V → ℝ} (h : IsWeight (1 / 2) 2 ϱ) (hq : q.meas = p.meas.withDensity fun x => ENNReal.ofReal (ϱ x)) :
    q.meas ≤ ENNReal.ofReal 2 • p.meas := by
  rw [hq, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (h.2.2 x).2)

/-- **the comparison on one space of labels** -/
theorem norm_condMeanLp_sub_explicit_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X Z G : Lp V 2 P) (ν ν' : PTwo V) {ϱ₁ ϱ₂ : V → ℝ} (h₁ : IsWeight (1 / 2) 2 ϱ₁) (h₂ : IsWeight (1 / 2) 2 ϱ₂)
    (hX : (lawOf X).meas = p.meas.withDensity fun x => ENNReal.ofReal (ϱ₁ x)) (hν : ν.meas = p.meas.withDensity fun x => ENNReal.ofReal (ϱ₂ x))
    {δ W S : ℝ} (hδ : |δ| * W ≤ 1 / 8) {a : V → ℝ} (ha : ∀ x, |a x| ≤ W) {g g' : V → V} (hg' : MemLp g' 2 p.meas) (hS : ∀ x, ‖g' x‖ ≤ S)
    (hB : ∀ x, condMean ε (lawOf X) ν x = condMean ε p p x + (δ * ε.1 / (1 + δ * a x)) • g' x) :
    ‖condMeanLp ε ν' Z - compL (condMean ε p p) Z - (δ * ε.1) • compL g G‖ ≤
      planLip ε (m / 32) * (‖Z - X‖ + dist ν' ν) + 2 / (m * ε.1) * ‖Z - X‖ + |δ| * ε.1 * (2 * W * S * |δ| + ‖compL g' X - compL g G‖) := by
  have hε := ε.2
  have hW : 0 ≤ W := (abs_nonneg _).trans (ha 0)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hm32 : m / (2 * ((2 : ℝ) / (1 / 2)) ^ 2) = m / 32 := by norm_num
  have r1 : HasSubgaussianRows ε (lawOf X) (m / 32) := hm32 ▸ hasSubgaussianRows_of_density hm hp h₁.2.1.measurable h₁.1 h₁.2.2 hX
  have r2 : HasSubgaussianRows ε ν (m / 32) := hm32 ▸ hasSubgaussianRows_of_density hm hp h₂.2.1.measurable h₂.1 h₂.2.2 hν
  have b1 := norm_condMeanLp_sub_le_both (by positivity) X Z r2 r1 ν'
  have mX := memLp_condMean_comp' (ε := ε) hm hp X
  have mZ := memLp_condMean_comp' (ε := ε) hm hp Z
  have b2 := norm_compL_sub_le_lipschitz (lipschitzWith_condMean (ε := ε) hm hp) mX mZ
  rw [Real.coe_toNNReal _ (by positivity), norm_sub_rev X Z] at b2
  have hle : (lawOf X).meas ≤ ENNReal.ofReal 2 • p.meas := law_le_of_density h₁ hX
  have m' := memLp_comp_of_le hle hg'
  -- the explicit plan
  have b3 : ‖condMeanLp ε ν X - compL (condMean ε p p) X - (δ * ε.1) • compL g' X‖ ≤ |δ| * ε.1 * (2 * W * S * |δ|) := by
    have := norm_le_add_of_ae (F := condMeanLp ε ν X - compL (condMean ε p p) X - (δ * ε.1) • compL g' X) (Y := 0) (b := 0)
      (by positivity : 0 ≤ |δ| * ε.1 * (2 * W * S * |δ|)) le_rfl ?_
    · simpa using this
    · filter_upwards [Lp.coeFn_sub (condMeanLp ε ν X - compL (condMean ε p p) X) ((δ * ε.1) • compL g' X), Lp.coeFn_sub (condMeanLp ε ν X) (compL (condMean ε p p) X),
        Lp.coeFn_smul (δ * ε.1) (compL g' X), coeFn_condMeanLp ε ν X, coeFn_compL mX, coeFn_compL m'] with w w1 w2 w3 w4 w5 w6
      rw [w1, Pi.sub_apply, w2, Pi.sub_apply, w3, Pi.smul_apply, w4, w5, w6, hB, zero_mul, add_zero, add_sub_cancel_left, ← sub_smul, norm_smul]
      have h1 : |δ * a (X w)| ≤ 1 / 8 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (ha _) (abs_nonneg _)).trans hδ
      have h2 := abs_le.1 h1
      have h3 : 0 < 1 + δ * a (X w) := by linarith
      have e : δ * ε.1 / (1 + δ * a (X w)) - δ * ε.1 = -(δ * ε.1 * (δ * a (X w)) / (1 + δ * a (X w))) := by field_simp; ring
      have h4 : ‖δ * ε.1 / (1 + δ * a (X w)) - δ * ε.1‖ ≤ |δ| * ε.1 * (2 * W * |δ|) := by
        rw [e, norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos h3, div_le_iff₀ h3, abs_mul, abs_mul, abs_of_pos hε, mul_assoc (|δ| * ε.1)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [abs_mul]
        have h5 := mul_le_mul_of_nonneg_left (ha (X w)) (abs_nonneg δ)
        nlinarith [mul_nonneg (abs_nonneg δ) hW]
      refine (mul_le_mul h4 (hS _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have b4 : ‖(δ * ε.1) • (compL g' X - compL g G)‖ = |δ| * ε.1 * ‖compL g' X - compL g G‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
  have e : condMeanLp ε ν' Z - compL (condMean ε p p) Z - (δ * ε.1) • compL g G = (condMeanLp ε ν' Z - condMeanLp ε ν X) +
      (condMeanLp ε ν X - compL (condMean ε p p) X - (δ * ε.1) • compL g' X) + (compL (condMean ε p p) X - compL (condMean ε p p) Z) +
        (δ * ε.1) • (compL g' X - compL g G) := by rw [smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have a1 := norm_add_le ((condMeanLp ε ν' Z - condMeanLp ε ν X) + (condMeanLp ε ν X - compL (condMean ε p p) X - (δ * ε.1) • compL g' X))
    (compL (condMean ε p p) X - compL (condMean ε p p) Z)
  have a2 := norm_add_le (condMeanLp ε ν' Z - condMeanLp ε ν X) (condMeanLp ε ν X - compL (condMean ε p p) X - (δ * ε.1) • compL g' X)
  rw [b4, mul_add (|δ| * ε.1)]
  linarith

end SGF.Lin
