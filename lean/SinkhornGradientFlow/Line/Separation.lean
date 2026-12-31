module
public import SinkhornGradientFlow.Line.CrossShift
public import SinkhornGradientFlow.Line.TwoSite

/-!
# The separation velocity of the two-site example (equation `sepvel`, line 3549)

With `p = N(0, ε/2)` the conditional means of the cross and self plans are explicit, the mean
velocity vanishes, and the separation after an Euler step is `R + h F(R)`.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Real Polynomial
open scoped NNReal ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Line

variable (ε : Coeff)

/-- `F(R) = R/(1-w) ((1-b)/2 - s + w)` -/
def sepF (w R : ℝ) : ℝ := R / (1 - w) * ((1 - crossB ε w R) / 2 - selfProb ε w R + w)

variable {ε} {w R : ℝ}

lemma integrable_ell (α R : ℝ) : Integrable (fun y => ell ε α R y) (gam ε) := by
  have h := integrable_integrand ε 0 X (α, R / ε.1)
  simpa only [pow_zero, one_mul, eval_X, ← ell_eq] using h

/-! ### the cross plan -/

/-- the potentials of the pair (two sites, `γ`) -/
lemma exists_crossPair (hw : 0 < w) (hw1 : w < 1) (hR : 0 < R) {q γ : PTwo ℝ}
    (hq : IsTwoSite q w R) (hγ : γ.meas = gam ε) :
    ∃ f g, IsDualPair ε q γ f g ∧
      (∀ y, w * exp ((⟪(1 - w) * R, y⟫ - f ((1 - w) * R) - g y) / ε.1)
        = ell ε (crossShift ε w R) R y) ∧
      ∀ y, (1 - w) * exp ((⟪-(w * R), y⟫ - f (-(w * R)) - g y) / ε.1)
        = 1 - ell ε (crossShift ε w R) R y := by
  have hε := ε.2
  set α := crossShift ε w R with hα
  set u := (1 - w) * R with hu
  set l := -(w * R) with hl
  have hul : l ≠ u := by
    rw [hu, hl]; intro h; linarith
  have h1w : 0 < 1 - w := sub_pos.2 hw1
  set fu := ε.1 * (log (w / (1 - w)) - α) with hfu
  set f : ℝ → ℝ := fun x => if x = u then fu else 0 with hf
  set Z : ℝ → ℝ := fun y => w * exp ((u * y - fu) / ε.1) + (1 - w) * exp (l * y / ε.1) with hZ
  have hZ0 : ∀ y, 0 < Z y := fun y =>
    add_pos (mul_pos hw (exp_pos _)) (mul_pos h1w (exp_pos _))
  set g : ℝ → ℝ := fun y => ε.1 * log (Z y) with hg
  have hfu' : f u = fu := by simp [hf]
  have hfl : f l = 0 := by simp [hf, hul]
  have eg : ∀ t y : ℝ, exp ((t - g y) / ε.1) = exp (t / ε.1) / Z y := by
    intro t y
    simp only [hg]
    rw [sub_div, mul_div_cancel_left₀ _ hε.ne', exp_sub, exp_log (hZ0 y)]
  have du : ∀ y, w * exp ((⟪u, y⟫ - f u - g y) / ε.1) = ell ε α R y := by
    intro y
    rw [inner_real, hfu', eg, ell_eq, sigmoid_def]
    have key : (1 - w) * exp (l * y / ε.1)
        = w * exp ((u * y - fu) / ε.1) * exp (-(α + R / ε.1 * y)) := by
      have e1 : w * exp ((u * y - fu) / ε.1) * exp (-(α + R / ε.1 * y))
          = w * exp (l * y / ε.1) * exp (-log (w / (1 - w))) := by
        simp only [mul_assoc, ← exp_add]
        congr 2
        rw [hfu, hu, hl]
        field_simp
        ring
      rw [e1, exp_neg, exp_log (div_pos hw h1w)]
      field_simp
    simp only [hZ]
    rw [key]
    have : 0 < w * exp ((u * y - fu) / ε.1) := mul_pos hw (exp_pos _)
    field_simp
  have dl : ∀ y, (1 - w) * exp ((⟪l, y⟫ - f l - g y) / ε.1) = 1 - ell ε α R y := by
    intro y
    have h2 : w * exp ((⟪u, y⟫ - f u - g y) / ε.1) + (1 - w) * exp ((⟪l, y⟫ - f l - g y) / ε.1)
        = 1 := by
      rw [inner_real, inner_real, hfu', hfl, sub_zero, eg, eg, mul_div_assoc', mul_div_assoc',
        ← add_div]
      exact div_self (hZ0 y).ne'
    rw [du y] at h2
    linarith
  refine ⟨f, g, ⟨?_, ?_, ?_⟩, du, dl⟩
  · exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  · fun_prop
  have hfm : Measurable f :=
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have hgm : Measurable g := by fun_prop
  have hmass : ∫ y, ell ε α R y ∂gam ε = w := by
    have := crossShift_spec ε hw hw1 R
    simpa only [J_zero, eval_X, ← ell_eq, ← hα] using this
  have row : ∀ x c : ℝ, 0 < c → ∀ φ : ℝ → ℝ, Integrable φ (gam ε) → (∀ y, 0 ≤ φ y) →
      (∀ y, c * exp ((⟪x, y⟫ - f x - g y) / ε.1) = φ y) → ∫ y, φ y ∂gam ε = c →
      ∫⁻ y, ENNReal.ofReal (exp ((⟪x, y⟫ - f x - g y) / ε.1)) ∂γ.meas = 1 := by
    intro x c hc φ hφ hφ0 h hi
    have e : ∀ y, exp ((⟪x, y⟫ - f x - g y) / ε.1) = c⁻¹ * φ y := fun y => by
      rw [← h y, inv_mul_cancel_left₀ hc.ne']
    simp_rw [e]
    rw [hγ, ← ofReal_integral_eq_lintegral_ofReal (hφ.const_mul _)
      (Eventually.of_forall fun y => mul_nonneg (inv_nonneg.2 hc.le) (hφ0 y)),
      integral_const_mul, hi, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  have ell01 : ∀ y, 0 ≤ ell ε α R y ∧ ell ε α R y ≤ 1 := fun y => by
    rw [ell_eq]; exact ⟨sigmoid_nonneg _, sigmoid_le_one _⟩
  refine isCoupling_withDensity_of_lintegral_eq (by simp) (by fun_prop) ?_ (κ := 1)
    (ae_of_all _ fun t => ?_)
  · have hu1 := row u w hw _ (integrable_ell α R) (fun y => (ell01 y).1) du hmass
    have hl1 := row l (1 - w) h1w (fun y => 1 - ell ε α R y)
      ((integrable_const 1).sub (integrable_ell α R)) (fun y => sub_nonneg.2 (ell01 y).2) dl
      (by rw [integral_sub (integrable_const 1) (integrable_ell α R), hmass]; simp)
    refine ae_iff.2 ?_
    rw [hq]
    simp only [weightedPoints, Fin.sum_univ_two, siteW, sitePos, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hu, ← hl, Measure.coe_add, Measure.coe_smul,
      Pi.add_apply, Pi.smul_apply]
    rw [Measure.dirac_apply, Measure.dirac_apply]
    simp only [RCLike.inner_apply, conj_trivial] at hu1 hl1 ⊢
    simp [hu1, hl1]
  · rw [hq, lintegral_weightedPoints _ _ (by fun_prop), Fin.sum_univ_two]
    simp only [siteW, sitePos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← hu, ← hl]
    rw [← ENNReal.ofReal_mul hw.le, ← ENNReal.ofReal_mul h1w.le, du, dl,
      ← ENNReal.ofReal_add (ell01 t).1 (sub_nonneg.2 (ell01 t).2), add_sub_cancel,
      ENNReal.ofReal_one]

lemma integral_tilted_of_eq {μ : Measure ℝ} {φ h : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (e : ∀ y, exp (φ y) = c * h y) : ∫ y, y ∂μ.tilted φ = (∫ y, y * h y ∂μ) / ∫ y, h y ∂μ := by
  have e2 : ∀ y, (exp (φ y) / ∫ z, exp (φ z) ∂μ) • y = (∫ z, h z ∂μ)⁻¹ * (y * h y) := by
    intro y
    simp only [e, integral_const_mul, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc]
    ring
  rw [integral_tilted]
  simp_rw [e2]
  rw [integral_const_mul]
  ring

/-- Gaussian integration by parts: `E[Yℓ] / w = R(1-b)/2` -/
lemma cross_moment (hw : 0 < w) (hw1 : w < 1) (R : ℝ) :
    (∫ y, y * ell ε (crossShift ε w R) R y ∂gam ε) / w = R / 2 * (1 - crossB ε w R) := by
  have hε := ε.2.ne'
  set α := crossShift ε w R with hα
  obtain ⟨C, -, hC⟩ := exists_bound_sig (Dq (X : ℝ[X]))
  have h := integral_stein ε (f := fun y => ell ε α R y)
    (f' := fun y => (Dq X).eval (sigmoid (α + R / ε.1 * y)) * (R / ε.1))
    (C := max 1 (C * |R / ε.1|))
    (fun y => by
      have h1 := (hasDerivAt_sig X (α + R / ε.1 * y)).comp y
        (((hasDerivAt_id y).const_mul (R / ε.1)).const_add α)
      simp only [eval_X, mul_one] at h1
      simpa only [ell_eq, Function.comp_def, id_eq] using h1)
    (((Dq X).continuous.comp (continuous_sigmoid.comp (by fun_prop))).mul continuous_const)
    (fun y => by
      rw [ell_eq, abs_of_pos (sigmoid_pos _)]
      exact (sigmoid_le_one _).trans (le_max_left _ _))
    (fun y => by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)).trans (le_max_right _ _))
  rw [h, integral_mul_const]
  have e1 : ∫ y, (Dq X).eval (sigmoid (α + R / ε.1 * y)) ∂gam ε
      = w - J ε 0 (X ^ 2) (α, R / ε.1) := by
    have h0 := crossShift_spec ε hw hw1 R
    rw [← hα] at h0
    rw [← h0, J_zero, J_zero, ← integral_sub]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [Dq, derivative_X, one_mul, eval_mul, eval_sub, eval_one, eval_X, eval_pow]
      ring
    · simpa only [pow_zero, one_mul] using integrable_integrand ε 0 X (α, R / ε.1)
    · simpa only [pow_zero, one_mul] using integrable_integrand ε 0 (X ^ 2) (α, R / ε.1)
  rw [e1, crossB, ← hα]
  field_simp

/-- the conditional means of the cross plan at the two sites -/
lemma condMean_cross (hw : 0 < w) (hw1 : w < 1) (hR : 0 < R) {q γ : PTwo ℝ}
    (hq : IsTwoSite q w R) (hγ : γ.meas = gam ε) :
    condMean ε q γ ((1 - w) * R) = R / 2 * (1 - crossB ε w R) ∧
    condMean ε q γ (-(w * R)) = -(w / (1 - w)) * (R / 2 * (1 - crossB ε w R)) := by
  obtain ⟨f, g, h, du, dl⟩ := exists_crossPair hw hw1 hR hq hγ
  set α := crossShift ε w R with hα
  have h1w : 0 < 1 - w := sub_pos.2 hw1
  have hmass : ∫ y, ell ε α R y ∂gam ε = w := by
    have := crossShift_spec ε hw hw1 R
    simpa only [J_zero, eval_X, ← ell_eq, ← hα] using this
  have split : ∀ x y : ℝ, (⟪x, y⟫ - g y) / ε.1 = (⟪x, y⟫ - f x - g y) / ε.1 + f x / ε.1 := by
    intro x y; ring
  have ey : Integrable (fun y => y * ell ε α R y) (gam ε) := by
    have h := integrable_integrand ε 1 X (α, R / ε.1)
    simpa only [pow_one, eval_X, ← ell_eq] using h
  have ey1 : Integrable (fun y : ℝ => y) (gam ε) := by simpa using integrable_pow ε 1
  have mean0 : ∫ y, y ∂gam ε = 0 := integral_id_gaussianReal
  have key := cross_moment (ε := ε) hw hw1 R
  rw [← hα] at key
  constructor
  · rw [h.condMean_eq, rowLaw, hγ,
      integral_tilted_of_eq (h := fun y => ell ε α R y) (c := exp (f ((1 - w) * R) / ε.1) / w)
        (div_ne_zero (exp_ne_zero _) hw.ne') fun y => by
          rw [split, exp_add, ← du y]; field_simp,
      hmass, key]
  · rw [h.condMean_eq, rowLaw, hγ,
      integral_tilted_of_eq (h := fun y => 1 - ell ε α R y)
        (c := exp (f (-(w * R)) / ε.1) / (1 - w))
        (div_ne_zero (exp_ne_zero _) h1w.ne') fun y => by
          rw [split, exp_add, ← dl y]; field_simp]
    have e1 : ∫ y, (1 - ell ε α R y) ∂gam ε = 1 - w := by
      rw [integral_sub (integrable_const 1) (integrable_ell α R), hmass]; simp
    have e2 : ∫ y, y * (1 - ell ε α R y) ∂gam ε = -∫ y, y * ell ε α R y ∂gam ε := by
      simp_rw [mul_sub, mul_one]
      rw [integral_sub ey1 ey, mean0, zero_sub]
    rw [e1, e2, ← key]
    field_simp

/-- for the cross plan the probability of the upper site given `Y ~ p` is `ℓ(Y)` -/
theorem crossPlan_upper (ε : Coeff) {w R : ℝ} (hw : 0 < w) (hw1 : w < 1) (hR : 0 < R)
    {q γ : PTwo ℝ} (hq : IsTwoSite q w R) (hγ : γ.meas = gaussianReal 0 (Coeff.nn ε / 2))
    (A : Set ℝ) (hA : MeasurableSet A) :
    (optimalPlan ε q γ).real ({(1 - w) * R} ×ˢ A)
      = ∫ y in A, ell ε (crossShift ε w R) R y ∂gaussianReal 0 (Coeff.nn ε / 2) := by
  change γ.meas = gam ε at hγ
  change _ = ∫ y in A, ell ε (crossShift ε w R) R y ∂gam ε
  obtain ⟨f, g, h, du, -⟩ := exists_crossPair hw hw1 hR hq hγ
  set u := (1 - w) * R with hu
  have hul : -(w * R) ≠ u := by
    rw [hu]; intro h; linarith
  have hqu : q.meas.restrict {u} = ENNReal.ofReal w • Measure.dirac u := by
    rw [hq]
    simp only [weightedPoints, Fin.sum_univ_two, siteW, sitePos, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hu, Measure.restrict_add,
      Measure.restrict_smul, restrict_dirac]
    rw [ite_eq_left (mem_singleton u), ite_eq_right (by simpa using hul), smul_zero, add_zero]
  have hfm := h.measurable_left
  have hgm := h.measurable_right
  have mF : Measurable fun z : ℝ × ℝ =>
      ENNReal.ofReal (exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1)) := by fun_prop
  have h1 : optimalPlan ε q γ ({u} ×ˢ A)
      = ∫⁻ y in A, ENNReal.ofReal (ell ε (crossShift ε w R) R y) ∂gam ε := by
    rw [h.optimalPlan_eq, withDensity_apply _ ((measurableSet_singleton u).prod hA),
      ← Measure.prod_restrict, lintegral_prod_symm _ mF.aemeasurable, hqu, hγ]
    refine lintegral_congr fun y => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← ENNReal.ofReal_mul hw.le, du]
  have h0 : ∀ y, 0 ≤ ell ε (crossShift ε w R) R y := fun y => by
    rw [ell_eq]; exact sigmoid_nonneg _
  rw [measureReal_def, h1, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_ell _ R).integrableOn (Eventually.of_forall h0),
    ENNReal.toReal_ofReal (integral_nonneg h0)]

/-! ### the self plan -/

/-- the conditional means of the self plan at the two sites -/
lemma condMean_self (hw : 0 < w) (hw1 : w < 1) {q : PTwo ℝ} (hq : IsTwoSite q w R) :
    condMean ε q q ((1 - w) * R) = R * (selfProb ε w R - w) ∧
    condMean ε q q (-(w * R)) = -(w / (1 - w)) * (R * (selfProb ε w R - w)) := by
  have h1w : 0 < 1 - w := sub_pos.2 hw1
  have ha := siteW_pos hw hw1
  obtain ⟨f, g, h, -, hg⟩ := exists_isDualPair_weightedPoints (ε := ε) ha ha (sum_siteW w)
    (sum_siteW w) hq hq
  set c : Fin 2 → Fin 2 → ℝ := fun i j => ⟪sitePos w R i, sitePos w R j⟫ with hc
  set pot := potential ε (siteW w) (siteW w) c with hpot
  have row : ∀ i, condMean ε q q (sitePos w R i)
      = (∑ j, selfTable ε w R i j * sitePos w R j) / siteW w i := by
    intro i
    have term : ∀ j, siteW w j * exp ((⟪sitePos w R i, sitePos w R j⟫ - g (sitePos w R j)) / ε.1)
        = exp (pot.1 i / ε.1) / siteW w i * selfTable ε w R i j := by
      intro j
      have e : (⟪sitePos w R i, sitePos w R j⟫ - g (sitePos w R j)) / ε.1
          = (c i j - pot.1 i - pot.2 j) / ε.1 + pot.1 i / ε.1 := by
        rw [hg j]; simp only [hc]; ring
      rw [e, exp_add, selfTable, optimalTable, gibbsTable, ← hc, ← hpot]
      have := (ha i).ne'
      field_simp
      rfl
    have hrow : ∑ j, selfTable ε w R i j = siteW w i := by
      have := (isTable_optimalTable ε ha ha (sum_siteW w) (sum_siteW w) c).2.1 i
      exact this
    have hk : exp (pot.1 i / ε.1) / siteW w i ≠ 0 := div_ne_zero (exp_ne_zero _) (ha i).ne'
    rw [h.condMean_eq, rowLaw, integral_tilted]
    rw [hq, integral_weightedPoints fun j => (ha j).le, integral_weightedPoints fun j => (ha j).le]
    have e2 : ∀ j, siteW w j
        * ((exp ((⟪sitePos w R i, sitePos w R j⟫ - g (sitePos w R j)) / ε.1)
          / (exp (pot.1 i / ε.1) / siteW w i * siteW w i)) • sitePos w R j)
        = (selfTable ε w R i j * sitePos w R j) / siteW w i := by
      intro j
      rw [smul_eq_mul, show ∀ a b d e : ℝ, a * (b / d * e) = a * b * e / d by intro a b d e; ring,
        term j]
      field_simp
    simp_rw [term, ← Finset.mul_sum, hrow, e2]
    rw [Finset.sum_div]
  obtain ⟨t0, t1, t2, t3⟩ := selfTable_eq (ε := ε) (R := R) hw hw1
  constructor
  · have := row 0
    simp only [sitePos, siteW, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    rw [this, t0, t1]
    field_simp
    ring
  · have := row 1
    simp only [sitePos, siteW, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    rw [this, t2, t3]
    field_simp
    ring

/-! ### equation `sepvel` -/

/-- the mean velocity vanishes and the separation velocity is `F(R)` -/
lemma velocity_twoSite (hw : 0 < w) (hw1 : w < 1) (hR : 0 < R) {q γ : PTwo ℝ}
    (hq : IsTwoSite q w R) (hγ : γ.meas = gam ε) :
    w * velocity ε q γ ((1 - w) * R) + (1 - w) * velocity ε q γ (-(w * R)) = 0 ∧
    velocity ε q γ ((1 - w) * R) - velocity ε q γ (-(w * R)) = sepF ε w R := by
  have h1w : (1 - w) ≠ 0 := (sub_pos.2 hw1).ne'
  obtain ⟨c0, c1⟩ := condMean_cross hw hw1 hR hq hγ
  obtain ⟨s0, s1⟩ := condMean_self (ε := ε) hw hw1 hq
  simp only [velocity, c0, c1, s0, s1, sepF]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **Equation `sepvel` (line 3549).**  `N ≥ 2` particles, one at `(1-w)R` and the others at `-wR`,
`w = 1/N`, target `p = N(0, ε/2)`: the separation after an Euler step of size `h`, as a signed
difference, is `R + h F(R)`. -/
theorem two_site_separation (ε : Coeff) (N : ℕ) [NeZero N] (hN : 2 ≤ N) (R h : ℝ) (hR : 0 < R)
    {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 (Coeff.nn ε / 2)) (i : Fin N) (hi : i ≠ 0) :
    particleStep ε γ h (config N R) 0 - particleStep ε γ h (config N R) i
      = R + h * sepF ε (N : ℝ)⁻¹ R := by
  obtain ⟨hw, hw1⟩ := inv_nat_mem hN
  have hq := isTwoSite_config N hN R
  have h2 := (velocity_twoSite (ε := ε) hw hw1 hR hq hγ).2
  have e0 : config N R 0 = (1 - (N : ℝ)⁻¹) * R := by simp [config]
  have ei : config N R i = -((N : ℝ)⁻¹ * R) := by simp [config, hi]
  simp only [particleStep, e0, ei, smul_eq_mul]
  rw [← h2]
  ring

end SGF.Line
