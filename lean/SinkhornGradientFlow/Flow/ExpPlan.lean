module
public import SinkhornGradientFlow.Plans.RowLaw

/-! # Couplings with density `e^s` on two spaces of labels

General estimates behind Section 3.2 of the manuscript (lines 2820–2868): the symmetrised entropy identity
(ng:eq:transfer-entropy), the resulting bound on the distance of two such couplings in total variation, and the
averages of a vector field over the rows of a coupling. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂}
  [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂] {s s' : Ω₁ × Ω₂ → ℝ}

/-- the measure with density `e^s` with respect to the product of two laws of labels -/
def expPlan (l₁ : Measure Ω₁) (l₂ : Measure Ω₂) (s : Ω₁ × Ω₂ → ℝ) : Measure (Ω₁ × Ω₂) :=
  (l₁.prod l₂).withDensity fun z => ENNReal.ofReal (Real.exp (s z))

theorem integrable_expPlan_iff (hs : Measurable s) {F : Ω₁ × Ω₂ → ℝ} :
    Integrable F (expPlan l₁ l₂ s) ↔ Integrable (fun z => Real.exp (s z) * F z) (l₁.prod l₂) :=
  integrable_withDensity_ofReal_iff (by fun_prop) fun z => (Real.exp_pos _).le

theorem integral_expPlan (hs : Measurable s) {F : Ω₁ × Ω₂ → ℝ} :
    ∫ z, F z ∂(expPlan l₁ l₂ s) = ∫ z, Real.exp (s z) * F z ∂(l₁.prod l₂) :=
  integral_withDensity_ofReal (by fun_prop) fun z => (Real.exp_pos _).le

theorem lintegral_expPlan (hs : Measurable s) {F : Ω₁ × Ω₂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂(expPlan l₁ l₂ s) = ∫⁻ u, ∫⁻ v, ENNReal.ofReal (Real.exp (s (u, v))) * F (u, v) ∂l₂ ∂l₁ := by
  rw [expPlan, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF, lintegral_prod _ (by fun_prop)]
  rfl

theorem absolutelyContinuous_expPlan (hs : Measurable s) : expPlan l₁ l₂ s' ≪ expPlan l₁ l₂ s :=
  (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun z => by simp [Real.exp_pos]))

section coupling
variable (hs : Measurable s) (h : IsCoupling (expPlan l₁ l₂ s) l₁ l₂)
include hs h

/-- almost every row of the density has mass one -/
theorem ae_row_expPlan : ∀ᵐ u ∂l₁, Integrable (fun v => Real.exp (s (u, v))) l₂ ∧
    ∫ v, Real.exp (s (u, v)) ∂l₂ = 1 := by
  filter_upwards [ae_lintegral_row_eq_one (by fun_prop) h] with u hu
  have hm : Measurable fun v => Real.exp (s (u, v)) := by fun_prop
  have hi : Integrable (fun v => Real.exp (s (u, v))) l₂ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le)]
    exact hu ▸ ENNReal.one_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) hm.aestronglyMeasurable, hu]
  rfl

theorem integrable_exp_of_isCoupling : Integrable (fun z => Real.exp (s z)) (l₁.prod l₂) := by
  have := h.isProbabilityMeasure
  simpa using (integrable_expPlan_iff hs).1 (integrable_const (μ := expPlan l₁ l₂ s) (1 : ℝ))

theorem integral_exp_of_isCoupling : ∫ z, Real.exp (s z) ∂(l₁.prod l₂) = 1 := by
  have := h.isProbabilityMeasure
  simpa using (integral_expPlan (l₁ := l₁) (l₂ := l₂) hs (F := fun _ => 1)).symm

end coupling

section compare
variable (hs : Measurable s) (h : IsCoupling (expPlan l₁ l₂ s) l₁ l₂) (hs' : Measurable s')
  (h' : IsCoupling (expPlan l₁ l₂ s') l₁ l₂)

/-- if the exponents differ by `k` up to a sum of functions of one label, the symmetrised difference of the exponents
is that of `k` -/
theorem integral_sub_integral_of_split {k : Ω₁ × Ω₂ → ℝ} {a : Ω₁ → ℝ} {b : Ω₂ → ℝ}
    (h : IsCoupling (expPlan l₁ l₂ s) l₁ l₂) (h' : IsCoupling (expPlan l₁ l₂ s') l₁ l₂)
    (hk : Integrable k (expPlan l₁ l₂ s)) (hk' : Integrable k (expPlan l₁ l₂ s'))
    (ha : Integrable a l₁) (hb : Integrable b l₂) (hsplit : ∀ z, s z - s' z = k z - a z.1 - b z.2) :
    Integrable (fun z => s z - s' z) (expPlan l₁ l₂ s) ∧ Integrable (fun z => s z - s' z) (expPlan l₁ l₂ s') ∧
    ∫ z, (s z - s' z) ∂(expPlan l₁ l₂ s) - ∫ z, (s z - s' z) ∂(expPlan l₁ l₂ s') =
      ∫ z, k z ∂(expPlan l₁ l₂ s) - ∫ z, k z ∂(expPlan l₁ l₂ s') := by
  simp only [hsplit]
  refine ⟨(hk.sub (h.integrable_comp_fst ha)).sub (h.integrable_comp_snd hb),
    (hk'.sub (h'.integrable_comp_fst ha)).sub (h'.integrable_comp_snd hb), ?_⟩
  have aux : ∀ {t : Ω₁ × Ω₂ → ℝ}, IsCoupling (expPlan l₁ l₂ t) l₁ l₂ → Integrable k (expPlan l₁ l₂ t) →
      ∫ z, (k z - a z.1 - b z.2) ∂(expPlan l₁ l₂ t) = ∫ z, k z ∂(expPlan l₁ l₂ t) - ∫ u, a u ∂l₁ - ∫ v, b v ∂l₂ := by
    intro t ht hkt
    have h1 : Integrable (fun z : Ω₁ × Ω₂ => a z.1) (expPlan l₁ l₂ t) := ht.integrable_comp_fst ha
    have h2 : Integrable (fun z : Ω₁ × Ω₂ => k z - a z.1) (expPlan l₁ l₂ t) := hkt.sub h1
    rw [integral_sub h2 (ht.integrable_comp_snd hb), integral_sub hkt h1, ht.integral_comp_fst ha.aestronglyMeasurable,
      ht.integral_comp_snd hb.aestronglyMeasurable]
  rw [aux h hk, aux h' hk']
  ring

/-- `(x - y) (e^x - e^y) ≥ (e^x - e^y)² / (e^x + e^y)` in the linearised form -/
theorem abs_exp_sub_exp_le (x y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |Real.exp x - Real.exp y| ≤
      δ * (Real.exp x + Real.exp y) / 2 + (Real.exp x * (x - y) - Real.exp y * (x - y)) / (2 * δ) := by
  -- it suffices to treat `y ≤ x`
  wlog hxy : y ≤ x generalizing x y
  · have := this y x (le_of_not_ge hxy)
    rw [abs_sub_comm]
    refine this.trans (le_of_eq ?_)
    ring
  have hy := Real.exp_pos y
  have hx := Real.exp_pos x
  have hle : Real.exp y ≤ Real.exp x := Real.exp_le_exp.2 hxy
  rw [abs_of_nonneg (sub_nonneg.2 hle)]
  have key : Real.exp x - Real.exp y ≤ (x - y) * (Real.exp x + Real.exp y) := by
    have h1 := Real.add_one_le_exp (y - x)
    have h2 : Real.exp y = Real.exp (y - x) * Real.exp x := by rw [← Real.exp_add]; ring_nf
    have h3 : 0 ≤ (x - y) * Real.exp y := mul_nonneg (sub_nonneg.2 hxy) hy.le
    nlinarith
  set A := Real.exp x - Real.exp y
  set S := Real.exp x + Real.exp y
  have hS : 0 < S := by positivity
  have hA : 0 ≤ A := sub_nonneg.2 hle
  have h3 : A ^ 2 / S ≤ Real.exp x * (x - y) - Real.exp y * (x - y) := by
    rw [div_le_iff₀ hS]
    have : (Real.exp x * (x - y) - Real.exp y * (x - y)) * S = A * ((x - y) * S) := by ring
    rw [this]
    nlinarith
  have h4 : A ≤ δ * S / 2 + A ^ 2 / S / (2 * δ) := by
    have : δ * S / 2 + A ^ 2 / S / (2 * δ) - A = (δ * S - A) ^ 2 / (2 * δ * S) := by
      field_simp
      ring
    have h5 : 0 ≤ (δ * S - A) ^ 2 / (2 * δ * S) := by positivity
    linarith
  refine h4.trans ?_
  gcongr

include hs h hs' h' in
/-- the total variation of the difference of two couplings is controlled by the symmetrised difference of the
exponents -/
theorem integral_abs_exp_sub_le (hi : Integrable (fun z => s z - s' z) (expPlan l₁ l₂ s))
    (hi' : Integrable (fun z => s z - s' z) (expPlan l₁ l₂ s')) {δ : ℝ} (hδ : 0 < δ) :
    ∫ z, |Real.exp (s z) - Real.exp (s' z)| ∂(l₁.prod l₂) ≤
      δ + (∫ z, (s z - s' z) ∂(expPlan l₁ l₂ s) - ∫ z, (s z - s' z) ∂(expPlan l₁ l₂ s')) / (2 * δ) := by
  have e1 := integrable_exp_of_isCoupling hs h
  have e2 := integrable_exp_of_isCoupling hs' h'
  rw [integrable_expPlan_iff hs] at hi
  rw [integrable_expPlan_iff hs'] at hi'
  rw [integral_expPlan hs, integral_expPlan hs']
  have i1 : Integrable (fun z => δ * (Real.exp (s z) + Real.exp (s' z)) / 2) (l₁.prod l₂) :=
    ((e1.add e2).const_mul δ).div_const 2
  have i2 : Integrable (fun z => (Real.exp (s z) * (s z - s' z) - Real.exp (s' z) * (s z - s' z)) / (2 * δ))
      (l₁.prod l₂) := (hi.sub hi').div_const (2 * δ)
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) (i1.add i2)
    (ae_of_all _ fun z => abs_exp_sub_exp_le (s z) (s' z) hδ)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add i1 i2, integral_div, integral_div, integral_const_mul, integral_add e1 e2, integral_sub hi hi',
    integral_exp_of_isCoupling hs h, integral_exp_of_isCoupling hs' h']
  ring

include hs h hs' h' in
/-- the symmetrised relative entropy is nonnegative -/
theorem integral_sub_integral_nonneg (hi : Integrable (fun z => s z - s' z) (expPlan l₁ l₂ s))
    (hi' : Integrable (fun z => s z - s' z) (expPlan l₁ l₂ s')) :
    0 ≤ ∫ z, (s z - s' z) ∂(expPlan l₁ l₂ s) - ∫ z, (s z - s' z) ∂(expPlan l₁ l₂ s') := by
  rw [integrable_expPlan_iff hs] at hi
  rw [integrable_expPlan_iff hs'] at hi'
  rw [integral_expPlan hs, integral_expPlan hs', ← integral_sub hi hi']
  refine integral_nonneg fun z => ?_
  rcases le_total (s z) (s' z) with h | h
  · have := Real.exp_le_exp.2 h
    simp only [Pi.zero_apply]; nlinarith
  · have := Real.exp_le_exp.2 h
    simp only [Pi.zero_apply]; nlinarith

include hs h hs' h' in
/-- the relative entropy of two couplings is nonnegative -/
theorem integral_sub_nonneg_of_isCoupling (hi : Integrable (fun z => s z - s' z) (expPlan l₁ l₂ s)) :
    0 ≤ ∫ z, (s z - s' z) ∂(expPlan l₁ l₂ s) := by
  have e1 := integrable_exp_of_isCoupling hs h
  have e2 := integrable_exp_of_isCoupling hs' h'
  rw [integrable_expPlan_iff hs] at hi
  rw [integral_expPlan hs]
  have h1 : ∫ z, (Real.exp (s z) - Real.exp (s' z)) ∂(l₁.prod l₂) = 0 := by
    rw [integral_sub e1 e2, integral_exp_of_isCoupling hs h, integral_exp_of_isCoupling hs' h', sub_self]
  rw [← h1]
  refine integral_mono (e1.sub e2) hi fun z => ?_
  have h2 := Real.add_one_le_exp (s' z - s z)
  have h3 : Real.exp (s' z) = Real.exp (s' z - s z) * Real.exp (s z) := by rw [← Real.exp_add]; ring_nf
  simp only
  rw [h3]
  nlinarith [Real.exp_pos (s z)]

end compare
end SGF
