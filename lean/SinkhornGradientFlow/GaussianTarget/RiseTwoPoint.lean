module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Flow.Laws
public import SinkhornGradientFlow.GaussianTarget.RiseTail
import SinkhornGradientFlow.Flow.Continuity
import SinkhornGradientFlow.Plans.RowLaw
import SinkhornGradientFlow.Plans.DualPair
import SinkhornGradientFlow.GaussianTarget.RiseSign

/-! # The two-point law of Remark 4.2

Remark 4.2 (`rise`) of the manuscript (lines 4238–4275): the plans of `(1 - w) δ_A + w δ_B`, the velocity at the
outer atom, and the displacement of this atom. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {ε : Coeff} {γ : PTwo ℝ} {A B z : ℝ}

/-- the step function with values `A` on `(-∞, z]` and `B` on `(z, ∞)` -/
@[expose] def step₂ (z A B y : ℝ) : ℝ := if z < y then B else A

theorem measurable_step₂ (z A B : ℝ) : Measurable (step₂ z A B) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem integral_comp_step₂ (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℝ → ℝ) :
    ∫ y, F (step₂ z A B y) ∂μ = (1 - μ.real (Ioi z)) * F A + μ.real (Ioi z) * F B := by
  have h : (fun y => F (step₂ z A B y)) = fun y => F A + (Ioi z).indicator (fun _ => F B - F A) y := by
    funext y
    by_cases hy : z < y
    · simp [step₂, hy]
    · simp [step₂, hy]
  rw [h, integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ioi),
    integral_indicator measurableSet_Ioi, setIntegral_const, integral_const]
  simp only [probReal_univ, smul_eq_mul]
  ring

theorem ae_comp_step₂ {μ : Measure ℝ} {p : ℝ → Prop} (h1 : μ (Ioi z) ≠ 0) (h2 : μ (Iic z) ≠ 0)
    (h : ∀ᵐ y ∂μ, p (step₂ z A B y)) : p A ∧ p B := by
  constructor
  · have : NeBot (ae (μ.restrict (Iic z))) := ae_restrict_neBot.2 h2
    obtain ⟨y, hy, hy'⟩ := ((ae_restrict_of_ae h).and (ae_restrict_mem (s := Iic z) measurableSet_Iic)).exists
    simpa [step₂, not_lt.2 (mem_Iic.1 hy')] using hy
  · have : NeBot (ae (μ.restrict (Ioi z))) := ae_restrict_neBot.2 h1
    obtain ⟨y, hy, hy'⟩ := ((ae_restrict_of_ae h).and (ae_restrict_mem (s := Ioi z) measurableSet_Ioi)).exists
    simpa [step₂, mem_Ioi.1 hy'] using hy

section plans
variable {q : PTwo ℝ} {w : ℝ}

/-- the weight at `B` in the plan with the Gaussian is the logistic function `ℓ` -/
theorem cross_row (hw0 : 0 < w) (hw1 : w < 1) (hq : ∀ F : ℝ → ℝ, Measurable F → ∫ x, F x ∂q.meas =
      (1 - w) * F A + w * F B) (hae : ∀ p : ℝ → Prop, (∀ᵐ x ∂q.meas, p x) → p A ∧ p B) :
    ∃ K, 0 < K ∧ ∫ y, logit K ((B - A) / ε.1) y ∂γ.meas = w ∧
      condMean ε q γ B = (∫ y, y * logit K ((B - A) / ε.1) y ∂γ.meas) / w := by
  have hε := ε.2
  obtain ⟨u, v, h⟩ := exists_isDualPair ε q γ
  have hu := h.measurable_left
  have hB := (hae _ h.ae_exp_eq).2
  have hw1' : 0 < 1 - w := by linarith
  have hcol : ∀ᵐ y ∂γ.meas, logit (w / (1 - w) * Real.exp ((u A - u B) / ε.1)) ((B - A) / ε.1) y =
      w * Real.exp (-(u B / ε.1)) * Real.exp ((⟪B, y⟫ - v y) / ε.1) := by
    filter_upwards [h.swap.ae_exp_eq] with y hy
    have h1 := hy.2
    rw [hq _ (by fun_prop)] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1 ⊢
    have e1 : Real.exp ((A * y - u A) / ε.1) = Real.exp (A * y / ε.1) * (Real.exp (u A / ε.1))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp ((B * y - u B) / ε.1) = Real.exp (B * y / ε.1) * (Real.exp (u B / ε.1))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have e3 : Real.exp ((y * B - v y) / ε.1) = Real.exp (B * y / ε.1) * (Real.exp (v y / ε.1))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have e4 : Real.exp ((u A - u B) / ε.1) = Real.exp (u A / ε.1) * (Real.exp (u B / ε.1))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have e5 : Real.exp ((B - A) / ε.1 * y) = Real.exp (B * y / ε.1) * (Real.exp (A * y / ε.1))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [e1, e2] at h1
    rw [logit, e3, ← h1, e4, e5, Real.exp_neg]
    have a1 := Real.exp_pos (A * y / ε.1)
    have a2 := Real.exp_pos (B * y / ε.1)
    have a3 := Real.exp_pos (u A / ε.1)
    have a4 := Real.exp_pos (u B / ε.1)
    field_simp
  have hc : w * Real.exp (-(u B / ε.1)) * Real.exp (u B / ε.1) = w := by
    rw [mul_assoc, ← Real.exp_add]; simp
  refine ⟨w / (1 - w) * Real.exp ((u A - u B) / ε.1), by positivity, ?_, ?_⟩
  · rw [integral_congr_ae hcol, integral_const_mul, hB.2, hc]
  · have h2 : ∫ y, y * logit (w / (1 - w) * Real.exp ((u A - u B) / ε.1)) ((B - A) / ε.1) y ∂γ.meas =
        w * Real.exp (-(u B / ε.1)) * ∫ y, Real.exp ((⟪B, y⟫ - v y) / ε.1) * y ∂γ.meas := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hcol] with y hy
      rw [hy]; ring
    rw [h2, h.condMean_eq, rowLaw, integral_tilted, hB.2]
    simp only [smul_eq_mul, div_mul_eq_mul_div]
    rw [integral_div, Real.exp_neg]
    field_simp

/-- the self plan of a two-point law -/
theorem self_row (hw0 : 0 < w) (hw1 : w < 1) (hq : ∀ F : ℝ → ℝ, Measurable F → ∫ x, F x ∂q.meas =
      (1 - w) * F A + w * F B) (hae : ∀ p : ℝ → Prop, (∀ᵐ x ∂q.meas, p x) → p A ∧ p B) :
    ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ (1 - w) * (1 - s') = w * (1 - s) ∧
      s * s' = (1 - s) * (1 - s') * Real.exp ((B - A) ^ 2 / ε.1) ∧ condMean ε q q B = B - (1 - s) * (B - A) := by
  have hε := ε.2
  obtain ⟨f, h⟩ := exists_isDualPair_self ε q
  have hf := h.measurable_left
  obtain ⟨hA, hB⟩ := hae _ h.ae_exp_eq
  have hw1' : 0 < 1 - w := by linarith
  have h1 := hA.2
  have h2 := hB.2
  rw [hq _ (by fun_prop)] at h1 h2
  have h3 : condMean ε q q B = ((1 - w) * (Real.exp ((⟪B, A⟫ - f A) / ε.1) * A) +
      w * (Real.exp ((⟪B, B⟫ - f B) / ε.1) * B)) / Real.exp (f B / ε.1) := by
    rw [h.condMean_eq, rowLaw, integral_tilted, hB.2]
    simp only [smul_eq_mul, div_mul_eq_mul_div]
    rw [integral_div, hq _ (by fun_prop)]
  simp only [RCLike.inner_apply, conj_trivial] at h1 h2 h3
  set a := Real.exp (f A / ε.1) with ha
  set b := Real.exp (f B / ε.1) with hb
  have a0 : 0 < a := Real.exp_pos _
  have b0 : 0 < b := Real.exp_pos _
  set x := Real.exp (A * A / ε.1) with hx
  set y := Real.exp (B * B / ε.1) with hy
  set c := Real.exp (A * B / ε.1) with hc
  have x0 : 0 < x := Real.exp_pos _
  have y0 : 0 < y := Real.exp_pos _
  have c0 : 0 < c := Real.exp_pos _
  have e1 : Real.exp ((A * A - f A) / ε.1) = x / a := by rw [hx, ha, ← Real.exp_sub]; congr 1; ring
  have e2 : Real.exp ((B * A - f B) / ε.1) = c / b := by rw [hc, hb, ← Real.exp_sub]; congr 1; ring
  have e3 : Real.exp ((A * B - f A) / ε.1) = c / a := by rw [hc, ha, ← Real.exp_sub]; congr 1; ring
  have e4 : Real.exp ((B * B - f B) / ε.1) = y / b := by rw [hy, hb, ← Real.exp_sub]; congr 1; ring
  have e5 : Real.exp ((B - A) ^ 2 / ε.1) = x * y / c ^ 2 := by
    rw [hx, hy, hc, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
  rw [e1, e2] at h1
  rw [e3, e4] at h2 h3
  have h1' : (1 - w) * (x / a ^ 2) + w * (c / (a * b)) = 1 := by
    have := h1
    field_simp at this ⊢
    linarith
  have h2' : (1 - w) * (c / (a * b)) + w * (y / b ^ 2) = 1 := by
    have := h2
    field_simp at this ⊢
    linarith
  have p1 : 0 ≤ (1 - w) * (x / a ^ 2) := by positivity
  have p2 : 0 ≤ w * (c / (a * b)) := by positivity
  have p3 : 0 ≤ (1 - w) * (c / (a * b)) := by positivity
  have p4 : 0 ≤ w * (y / b ^ 2) := by positivity
  have q1 : 1 - w * (y / b ^ 2) = (1 - w) * (c / (a * b)) := by linarith
  have q2 : 1 - (1 - w) * (x / a ^ 2) = w * (c / (a * b)) := by linarith
  refine ⟨w * (y / b ^ 2), (1 - w) * (x / a ^ 2), p4, by linarith, p1, by linarith, ?_, ?_, ?_⟩
  · rw [q1, q2]; ring
  · rw [q1, q2, e5]; field_simp
  · rw [h3, q1]
    have h4 : ((1 - w) * (c / a * A) + w * (y / b * B)) / b =
        (1 - w) * (c / (a * b)) * A + w * (y / b ^ 2) * B := by field_simp
    rw [h4]
    linear_combination B * h2'

end plans

/-- **the two-point laws of Remark 4.2**: for some threshold and some position of the outer atom, the initial
derivative is positive -/
theorem exists_step_inner_pos (ε : Coeff) (hγ : γ.meas = gaussianReal 0 1) : ∃ (A a z : ℝ) (Z : Lp ℝ 2 γ.meas),
    A ≤ a ∧ Z =ᵐ[γ.meas] step₂ z A a ∧ 0 < ⟪Z - idLp γ, drift ε γ Z⟫ := by
  obtain ⟨z, hz, H⟩ := exists_outerVelocity_ne ε.2
  obtain ⟨hw, hw4, -, -, hB, hzR, -⟩ := tail_facts hz
  have hφ := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hwd : γ.meas.real (Ioi z) = tailMass z := by rw [hγ]; rfl
  have hgap : tailGap z = gaussianPDFReal 0 1 z / tailMass z + gaussianPDFReal 0 1 z / (1 - tailMass z) := rfl
  set w := tailMass z
  set φ := gaussianPDFReal 0 1 z
  set B := φ / w with hBd
  set A := -(φ / (1 - w)) with hAd
  have hw1 : 0 < 1 - w := by linarith
  have hA : A < 0 := by rw [hAd, neg_lt_zero]; positivity
  have hR : tailGap z = B - A := by rw [hgap, hAd]; ring
  have m1 : γ.meas (Ioi z) ≠ 0 := fun h => by
    rw [measureReal_def, h] at hwd; exact hw.ne hwd
  have m2 : γ.meas (Iic z) ≠ 0 := fun h => by
    have h1 := probReal_compl_eq_one_sub (μ := γ.meas) (measurableSet_Ioi (a := z))
    rw [compl_Ioi, measureReal_def, h, hwd] at h1
    simp only [ENNReal.toReal_zero] at h1
    linarith
  -- the step functions in `L²`
  let one : Lp ℝ 2 γ.meas := (memLp_const (1 : ℝ)).toLp _
  let ind : Lp ℝ 2 γ.meas := indicatorConstLp 2 (measurableSet_Ioi (a := z)) (measure_ne_top _ _) (1 : ℝ)
  have hone : one =ᵐ[γ.meas] fun _ => 1 := MemLp.coeFn_toLp _
  have hind : ind =ᵐ[γ.meas] (Ioi z).indicator fun _ => 1 := indicatorConstLp_coeFn
  let Z : ℝ → Lp ℝ 2 γ.meas := fun a => A • one + (a - A) • ind
  have hcomb (c d : ℝ) : (c • one + d • ind : Lp ℝ 2 γ.meas) =ᵐ[γ.meas] step₂ z c (c + d) := by
    filter_upwards [Lp.coeFn_add (c • one) (d • ind), Lp.coeFn_smul c one, Lp.coeFn_smul d ind, hone, hind]
      with y h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5]
    by_cases hy : z < y
    · simp [step₂, hy]
    · simp [step₂, hy]
  have hZ (a : ℝ) : Z a =ᵐ[γ.meas] step₂ z A a := by
    have h := hcomb A (a - A)
    rwa [add_sub_cancel] at h
  have hZc : Continuous Z := by fun_prop
  have hdc : Continuous fun a => drift ε γ (Z a) := (continuous_drift ε γ).comp hZc
  have hlaw (a : ℝ) (F : ℝ → ℝ) (hF : Measurable F) :
      ∫ x, F x ∂(lawOf (Z a)).meas = (1 - w) * F A + w * F a := by
    rw [lawOf_meas, integral_map (Lp.stronglyMeasurable (Z a)).measurable.aemeasurable hF.aestronglyMeasurable,
      ← hwd, ← integral_comp_step₂ γ.meas F]
    refine integral_congr_ae ?_
    filter_upwards [hZ a] with y hy
    rw [hy]
  have hatoms (a : ℝ) (p : ℝ → Prop) (hp : ∀ᵐ x ∂(lawOf (Z a)).meas, p x) : p A ∧ p a := by
    refine ae_comp_step₂ (z := z) m1 m2 ?_
    filter_upwards [(measurePreserving_lawOf (Z a)).quasiMeasurePreserving.ae hp, hZ a] with y h1 h2
    rwa [← h2]
  -- the velocity is a step function
  have hdr (a : ℝ) : drift ε γ (Z a) = velocity ε (lawOf (Z a)) γ A • one +
      (velocity ε (lawOf (Z a)) γ a - velocity ε (lawOf (Z a)) γ A) • ind := by
    refine Lp.ext ?_
    filter_upwards [coeFn_drift ε γ (Z a), hcomb (velocity ε (lawOf (Z a)) γ A)
      (velocity ε (lawOf (Z a)) γ a - velocity ε (lawOf (Z a)) γ A), hZ a] with y h1 h2 h3
    rw [h1, h2, h3, add_sub_cancel]
    by_cases hy : z < y
    · simp [step₂, hy]
    · simp [step₂, hy]
  -- the elementary inner products
  have i11 : ⟪one, one⟫ = 1 := by
    rw [L2.inner_def, show (1 : ℝ) = ∫ _, (1 : ℝ) ∂γ.meas by simp]
    refine integral_congr_ae ?_
    filter_upwards [hone] with y h1
    rw [h1]; simp
  have iX (X : Lp ℝ 2 γ.meas) : ⟪X, ind⟫ = ∫ y in Ioi z, X y ∂γ.meas := by
    rw [L2.inner_def, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [hind] with y h1
    rw [h1]
    by_cases hy : y ∈ Ioi z
    · simp [hy]
    · simp [hy]
  have i12 : ⟪one, ind⟫ = w := by
    rw [iX, ← hwd, setIntegral_congr_ae (g := fun _ => (1 : ℝ)) measurableSet_Ioi (hone.mono fun y h _ => h)]
    simp
  have i22 : ⟪ind, ind⟫ = w := by
    rw [iX, ← hwd, setIntegral_congr_ae (g := fun _ => (1 : ℝ)) measurableSet_Ioi
      (hind.mono fun y h hy => by rw [h, indicator_of_mem hy])]
    simp
  have i32 : ⟪idLp γ, ind⟫ = φ := by
    rw [iX, setIntegral_congr_ae (g := fun y => y) measurableSet_Ioi ((coeFn_idLp γ).mono fun y h _ => h), hγ,
      setIntegral_Ioi_id]
  have i31 : ⟪idLp γ, one⟫ = 0 := by
    have h0 : ∫ y, y ∂γ.meas = 0 := by rw [hγ]; exact integral_id_gaussianReal
    rw [L2.inner_def, ← h0]
    refine integral_congr_ae ?_
    filter_upwards [hone, coeFn_idLp γ] with y h1 h2
    rw [h1, h2]; simp
  have hwB : w * B = φ := by rw [hBd]; field_simp
  have hwA : (1 - w) * A = -φ := by rw [hAd]; field_simp
  have hinner (a : ℝ) : ⟪Z a - idLp γ, drift ε γ (Z a)⟫ = (a - B) * (w * velocity ε (lawOf (Z a)) γ a) := by
    rw [hdr a]
    simp only [Z, inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      i11, i12, i22, i32, i31, real_inner_comm one ind]
    linear_combination (velocity ε (lawOf (Z a)) γ a) * hwB + (velocity ε (lawOf (Z a)) γ A) * hwA
  have hg (a : ℝ) : ⟪ind, drift ε γ (Z a)⟫ = w * velocity ε (lawOf (Z a)) γ a := by
    rw [hdr a]
    simp only [inner_add_right, real_inner_smul_right, i12, i22, real_inner_comm one ind]
    ring
  -- the velocity at `B`
  have hne : w * velocity ε (lawOf (Z B)) γ B ≠ 0 := by
    refine mul_ne_zero hw.ne' ?_
    obtain ⟨K, hK, hK1, hN⟩ := cross_row (ε := ε) (γ := γ) hw (by linarith) (hlaw B) (hatoms B)
    obtain ⟨s, s', h1, h2, h3, h4, h5, h6, hM⟩ := self_row (ε := ε) hw (by linarith) (hlaw B) (hatoms B)
    rw [← hR] at hK1 hN h6 hM
    rw [hγ] at hK1
    have := H K s s' hK h1 h2 h3 h4 h5 h6 hK1
    rw [velocity, hN, hM, hγ]
    exact this
  have hAB : A < B := by linarith
  have hgc : Continuous fun a => ⟪ind, drift ε γ (Z a)⟫ := continuous_const.inner hdc
  rcases lt_or_gt_of_ne hne with hn | hp
  · -- the velocity is negative: move the atom to the left
    have h1 : ∀ᶠ a in 𝓝[<] B, ⟪ind, drift ε γ (Z a)⟫ < 0 :=
      (hgc.tendsto B).mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds (by rw [hg]; exact hn))
    obtain ⟨a, h2, h3, h4⟩ := (h1.and ((Ioo_mem_nhdsLT hAB : ∀ᶠ a in 𝓝[<] B, a ∈ Ioo A B))).exists
    rw [hg] at h2
    refine ⟨A, a, z, Z a, h3.le, hZ a, ?_⟩
    rw [hinner]
    exact mul_pos_of_neg_of_neg (by linarith) h2
  · have h1 : ∀ᶠ a in 𝓝[>] B, 0 < ⟪ind, drift ε γ (Z a)⟫ :=
      (hgc.tendsto B).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds (by rw [hg]; exact hp))
    obtain ⟨a, h2, h3⟩ := (h1.and (self_mem_nhdsWithin : ∀ᶠ a in 𝓝[>] B, a ∈ Ioi B)).exists
    rw [hg] at h2
    refine ⟨A, a, z, Z a, (hAB.trans h3).le, hZ a, ?_⟩
    rw [hinner]
    exact mul_pos (sub_pos.2 h3) h2

end SGF
