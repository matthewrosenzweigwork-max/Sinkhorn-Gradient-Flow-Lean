module
public import SinkhornGradientFlow.Linear.Smoothing
public import TauCeti.Probability.Moments.LaplaceDeterminacy.InnerProduct

/-! # Injectivity of the gradient of the smoothing operator (l. 5243–5261)

A field annihilated by all kernels `∇_y sm(z,·)` is orthogonal to the gradients of test functions. The text uses analytic continuation and
Fourier inversion; here a convolution with a test function has a vanishing Laplace transform. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ}

/-- the Laplace transform of a reflected translate of a test function and of its gradient -/
theorem integral_exp_mul_shift {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (t y v : V) :
    ∫ s, Real.exp ⟪t, s⟫ * ψ (y - s) = Real.exp ⟪t, y⟫ * ∫ r, Real.exp (-⟪t, r⟫) * ψ r ∧
    ∫ s, Real.exp ⟪t, s⟫ * ⟪gradient ψ (y - s), v⟫ = ⟪t, v⟫ * ∫ s, Real.exp ⟪t, s⟫ * ψ (y - s) := by
  constructor
  · rw [← integral_const_mul, ← integral_sub_left_eq_self _ volume y]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [sub_sub_cancel]
    rw [← mul_assoc, ← Real.exp_add, inner_sub_right, sub_eq_add_neg]
  · have hsh : ContDiff ℝ ∞ fun s => ψ (y - s) := hψ.comp (contDiff_const.sub contDiff_id)
    have hc : HasCompactSupport fun s => ψ (y - s) := hψc.comp_homeomorph (Homeomorph.subLeft y)
    have hE : ContDiff ℝ ∞ fun s : V => Real.exp ⟪t, s⟫ := (contDiff_const.inner ℝ contDiff_id).exp
    have e1 : ∀ s, fderiv ℝ (fun s => ψ (y - s)) s v = -⟪gradient ψ (y - s), v⟫ := fun s => by
      have h1 := (hψ.differentiable (by simp) (y - s)).hasFDerivAt.comp s ((hasFDerivAt_const y s).sub (hasFDerivAt_id s))
      have h2 : fderiv ℝ (fun s => ψ (y - s)) s = _ := h1.fderiv
      rw [h2, real_inner_comm, inner_gradient]; simp
    have e2 : ∀ s, fderiv ℝ (fun s : V => Real.exp ⟪t, s⟫) s v = Real.exp ⟪t, s⟫ * ⟪t, v⟫ := fun s => by
      have h1 := ((innerSL ℝ t).hasFDerivAt (x := s)).exp
      have h2 : fderiv ℝ (fun s : V => Real.exp ⟪t, s⟫) s = _ := h1.fderiv
      rw [h2]; simp
    have hc' : HasCompactSupport fun s => fderiv ℝ (fun s => ψ (y - s)) s v :=
      (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun T : V →L[ℝ] ℝ => T v) rfl
    have hcv := (contDiff_fderiv_apply hsh v).continuous
    have hcE := (contDiff_fderiv_apply hE v).continuous
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure V)) (v := v)
      (f := fun s : V => Real.exp ⟪t, s⟫) (g := fun s => ψ (y - s))
      ((hcE.mul hsh.continuous).integrable_of_hasCompactSupport hc.mul_left)
      ((hE.continuous.mul hcv).integrable_of_hasCompactSupport hc'.mul_left)
      ((hE.continuous.mul hsh.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun s _ => hE.differentiable (by simp) s) (fun s _ => hsh.differentiable (by simp) s)
    simp only [e1, e2, mul_neg, integral_neg, neg_inj] at h
    rw [h, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only; ring

/-- the product of an exponential, a reflected translate and a weight is integrable -/
theorem integrable_prod_exp_shift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure V} [IsFiniteMeasure μ]
    {F : V → E} (hF : Continuous F) (hFc : HasCompactSupport F) {w : V → E}
    (hwm : AEStronglyMeasurable w μ) (hw : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w y‖) μ) (t : V) :
    Integrable (fun q : V × V => Real.exp ⟪t, q.1⟫ * ⟪F (q.2 - q.1), w q.2⟫) ((volume : Measure V).prod μ) := by
  have i1 : Integrable (fun y => Real.exp ⟪t, y⟫ • w y) μ := integrable_exp_inner_smul hwm hw t
  have hFc' : HasCompactSupport fun r : V => Real.exp ⟪t, r⟫ • F (-r) := by
    have : HasCompactSupport fun r => F (-r) := hFc.comp_homeomorph (Homeomorph.neg V)
    exact this.smul_left (f := fun r : V => Real.exp ⟪t, r⟫)
  have i2 : Integrable (fun r : V => Real.exp ⟪t, r⟫ • F (-r)) (volume : Measure V) :=
    (by fun_prop : Continuous fun r : V => Real.exp ⟪t, r⟫ • F (-r)).integrable_of_hasCompactSupport hFc'
  have h := Integrable.convolution_integrand (L := innerSL ℝ) (μ := (volume : Measure V)) i1 i2
  refine h.congr (ae_of_all _ fun q => ?_)
  simp only [neg_sub]
  change ⟪Real.exp ⟪t, q.2⟫ • w q.2, Real.exp ⟪t, q.1 - q.2⟫ • F (q.2 - q.1)⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (F _), ← mul_assoc, ← Real.exp_add, ← inner_add_right, add_sub_cancel]

/-- **weights with vanishing first-order Laplace transform vanish against test functions** -/
theorem integral_gradient_add_eq_zero {μ : Measure V} [IsFiniteMeasure μ] {w₁ : V → V} {w₂ : V → ℝ}
    (hm₁ : AEStronglyMeasurable w₁ μ) (hw₁ : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w₁ y‖) μ)
    (hm₂ : AEStronglyMeasurable w₂ μ) (hw₂ : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w₂ y‖) μ)
    (h : ∀ t, ∫ y, Real.exp ⟪t, y⟫ * (⟪t, w₁ y⟫ + w₂ y) ∂μ = 0) {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ y, (⟪gradient ψ y, w₁ y⟫ + ψ y * w₂ y) ∂μ = 0 := by
  have hgc : Continuous (gradient ψ) := continuous_gradient (hψ.of_le (by exact WithTop.coe_le_coe.2 le_top))
  have hgs := hasCompactSupport_gradient hψc
  have hψ0 := hψ.continuous
  set K : V → V → ℝ := fun s y => ⟪gradient ψ (y - s), w₁ y⟫ + ψ (y - s) * w₂ y with hK
  set j : V → ℝ := fun s => ∫ y, K s y ∂μ with hj
  have i1 : Integrable w₁ μ := by
    have := hw₁ 0; simp only [zero_mul, Real.exp_zero, one_mul] at this
    exact (integrable_norm_iff hm₁).1 this
  have i2 : Integrable w₂ μ := by
    have := hw₂ 0; simp only [zero_mul, Real.exp_zero, one_mul] at this
    exact (integrable_norm_iff hm₂).1 this
  -- the double integral
  have i3 : ∀ t, Integrable (fun q : V × V => Real.exp ⟪t, q.1⟫ * K q.1 q.2) ((volume : Measure V).prod μ) := fun t => by
    have h1 := (integrable_prod_exp_shift hgc hgs hm₁ hw₁ t).add (integrable_prod_exp_shift hψ0 hψc hm₂ hw₂ t)
    refine h1.congr (ae_of_all _ fun q => ?_)
    simp only [Pi.add_apply, hK, RCLike.inner_apply, conj_trivial]; ring
  have e1 : ∀ t y, ∫ s, Real.exp ⟪t, s⟫ * K s y = (∫ r, Real.exp (-⟪t, r⟫) * ψ r) * (Real.exp ⟪t, y⟫ * (⟪t, w₁ y⟫ + w₂ y)) := fun t y => by
    obtain ⟨h1, h2⟩ := integral_exp_mul_shift hψ hψc t y (w₁ y)
    have hs1 : HasCompactSupport fun s => ψ (y - s) := hψc.comp_homeomorph (Homeomorph.subLeft y)
    have hs2 : HasCompactSupport fun s => ⟪gradient ψ (y - s), w₁ y⟫ :=
      (hgs.comp_homeomorph (Homeomorph.subLeft y)).comp_left (g := fun z => ⟪z, w₁ y⟫) (inner_zero_left _)
    have j1 : Integrable (fun s => Real.exp ⟪t, s⟫ * ⟪gradient ψ (y - s), w₁ y⟫) (volume : Measure V) :=
      (by fun_prop : Continuous fun s => Real.exp ⟪t, s⟫ * ⟪gradient ψ (y - s), w₁ y⟫).integrable_of_hasCompactSupport hs2.mul_left
    have j2 : Integrable (fun s => Real.exp ⟪t, s⟫ * ψ (y - s)) (volume : Measure V) :=
      (by fun_prop : Continuous fun s => Real.exp ⟪t, s⟫ * ψ (y - s)).integrable_of_hasCompactSupport hs1.mul_left
    have e : ∀ s, Real.exp ⟪t, s⟫ * K s y = Real.exp ⟪t, s⟫ * ⟪gradient ψ (y - s), w₁ y⟫ + (Real.exp ⟪t, s⟫ * ψ (y - s)) * w₂ y :=
      fun s => by simp only [hK]; ring
    simp only [e]
    rw [integral_add j1 (j2.mul_const _), integral_mul_const, h2, h1]; ring
  -- the convolution vanishes almost everywhere
  have h0 : j =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_exp_inner_mul_eq_zero (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · refine (i3 t).integral_prod_left.congr (ae_of_all _ fun s => ?_)
      simp only [integral_const_mul]; rfl
    · have h1 : ∫ s, Real.exp ⟪t, s⟫ * j s = ∫ s, ∫ y, Real.exp ⟪t, s⟫ * K s y ∂μ :=
        integral_congr_ae (ae_of_all _ fun s => (integral_const_mul _ _).symm)
      rw [h1, integral_integral_swap (f := fun s y => Real.exp ⟪t, s⟫ * K s y) (i3 t)]
      simp only [e1, integral_const_mul, h, mul_zero]
  -- it is continuous
  obtain ⟨C₁, hC₁⟩ := hgc.bounded_above_of_compact_support hgs
  obtain ⟨C₂, hC₂⟩ := hψ0.bounded_above_of_compact_support hψc
  have hjc : Continuous j := by
    refine continuous_of_dominated (bound := fun y => C₁ * ‖w₁ y‖ + C₂ * ‖w₂ y‖) (fun s => ?_) (fun s => ae_of_all _ fun y => ?_)
      ((i1.norm.const_mul _).add (i2.norm.const_mul _)) (ae_of_all _ fun y => by simp only [hK]; fun_prop)
    · have h1 : AEStronglyMeasurable (fun y => gradient ψ (y - s)) μ := (by fun_prop : Continuous fun y => gradient ψ (y - s)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun y => ψ (y - s)) μ := (by fun_prop : Continuous fun y => ψ (y - s)).aestronglyMeasurable
      exact (h1.inner hm₁).add (h2.mul hm₂)
    · refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_) ((norm_mul_le _ _).trans ?_))
      · exact mul_le_mul_of_nonneg_right (hC₁ _) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (hC₂ _) (norm_nonneg _)
  have h1 : j = 0 := (Continuous.ae_eq_iff_eq volume hjc continuous_const).1 h0
  have h2 := congrFun h1 0
  simpa [hj, hK] using h2

/-- the weight that turns `sm` into an exponential -/
def bw (ε : Coeff) (p : PTwo V) (y : V) : ℝ := -(‖y‖ ^ 2 / 2 + selfPot ε p y) / ε.1

theorem continuous_bw : Continuous (bw ε p) := by unfold bw; fun_prop

theorem contDiff_bw : ContDiff ℝ ∞ (bw ε p) := by
  have h1 : ContDiff ℝ ∞ fun y : V => ‖y‖ ^ 2 := contDiff_id.norm_sq ℝ
  exact ((h1.div_const _).add (contDiff_selfPot ε p)).neg.div_const _

theorem hasFDerivAt_bw (y : V) : HasFDerivAt (bw ε p) (-(ε.1)⁻¹ • innerSL ℝ (y + condMean ε p p y)) y := by
  have h2 : HasFDerivAt (fun y : V => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
    refine (hasFDerivAt_id y).norm_sq.congr_fderiv ?_
    ext v; simp
  have h3 := (((h2.mul_const (2 : ℝ)⁻¹).add (hasFDerivAt_selfPot ε p y)).neg).mul_const (ε.1)⁻¹
  refine h3.congr_fderiv ?_
  ext v
  simp [map_add]
  ring

theorem gsm_eq (z y : V) (h : V) : ⟪gsm ε p z y, h⟫ = cst V ε * (ε.1)⁻¹ * Real.exp (-‖z‖ ^ 2 / ε.1) *
    (Real.exp ⟪(2 / ε.1) • z, y⟫ * (⟪(2 / ε.1) • z, ε.1 • Real.exp (bw ε p y) • h⟫ + -(Real.exp (bw ε p y) * ⟪y + condMean ε p p y, h⟫))) := by
  have hε := ε.2
  have e : sm ε p z y = cst V ε * Real.exp (-‖z‖ ^ 2 / ε.1) * Real.exp ⟪(2 / ε.1) • z, y⟫ * Real.exp (bw ε p y) := by
    rw [sm, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, bw, real_inner_smul_left, norm_sub_sq_real]
    congr 2; field_simp; ring
  rw [gsm, e]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_left]
  field_simp; ring

/-- **a field annihilated by the kernels `∇_y sm(z,y)` is orthogonal to the gradients of test functions** -/
theorem integral_inner_gradient_eq_zero (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hG : HasGaussianMoment p.meas) {H : V → V}
    (hH : MemLp H 2 p.meas) (h : ∀ᵐ z ∂(volume : Measure V), ∫ y, ⟪gsm ε p z y, H y⟫ ∂p.meas = 0) {φ : V → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) : ∫ y, ⟪gradient φ y, H y⟫ ∂p.meas = 0 := by
  have hε := ε.2
  have hbc := continuous_bw (ε := ε) (p := p)
  set w₁ : V → V := fun y => ε.1 • Real.exp (bw ε p y) • H y with hw₁
  set w₂ : V → ℝ := fun y => -(Real.exp (bw ε p y) * ⟪y + condMean ε p p y, H y⟫) with hw₂
  have hHm := hH.aestronglyMeasurable
  have m₁ : AEStronglyMeasurable w₁ p.meas := (AEStronglyMeasurable.smul (by fun_prop) hHm).const_smul _
  have m₂ : AEStronglyMeasurable w₂ p.meas :=
    (AEStronglyMeasurable.mul (by fun_prop) (AEStronglyMeasurable.inner (by fun_prop) hHm)).neg
  -- bounds for the weights
  have hb : ∀ y, Real.exp (bw ε p y) ≤ Real.exp (-selfPot ε p 0 / ε.1) * Real.exp (‖condMean ε p p 0‖ / ε.1 * ‖y‖) := fun y => by
    refine le_trans (Real.exp_le_exp.2 ?_) (exp_neg_selfPot_le y)
    rw [bw]
    refine div_le_div_of_nonneg_right ?_ hε.le
    linarith [sq_nonneg ‖y‖]
  set c₀ := Real.exp (-selfPot ε p 0 / ε.1)
  set r₀ := ‖condMean ε p p 0‖ / ε.1
  set A := 1 + ‖condMean ε p p 0‖ + (1 + 2 / (m * ε.1)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hl : ∀ y, ‖y + condMean ε p p y‖ ≤ A * Real.exp ‖y‖ := fun y => by
    have h1 := norm_condMean_le (ε := ε) hm hp y
    have h2 := norm_add_le y (condMean ε p p y)
    have h3 := Real.add_one_le_exp ‖y‖
    have h4 : 0 ≤ 2 / (m * ε.1) := by positivity
    have h5 := norm_nonneg y
    have h6 := norm_nonneg (condMean ε p p 0)
    have h7 : ‖y + condMean ε p p y‖ ≤ A * (‖y‖ + 1) := by rw [hA]; nlinarith [mul_nonneg h6 h5]
    exact h7.trans (mul_le_mul_of_nonneg_left h3 hA0)
  have hbase : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖H y‖) p.meas := fun r => (memLp_exp_norm hG r).integrable_mul hH.norm
  have g₁ : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w₁ y‖) p.meas := fun r => by
    refine ((hbase (r + r₀)).const_mul (ε.1 * c₀)).mono' (AEStronglyMeasurable.mul (by fun_prop) m₁.norm) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity), hw₁, norm_smul, norm_smul, Real.norm_of_nonneg hε.le, Real.norm_of_nonneg (Real.exp_pos _).le,
      add_mul, Real.exp_add]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb y) (norm_nonneg (H y))) (by positivity : 0 ≤ Real.exp (r * ‖y‖) * ε.1)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  have g₂ : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w₂ y‖) p.meas := fun r => by
    refine ((hbase (r + r₀ + 1)).const_mul (c₀ * A)).mono' (AEStronglyMeasurable.mul (by fun_prop) m₂.norm) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity), hw₂, norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, add_mul, add_mul, Real.exp_add,
      Real.exp_add, one_mul]
    have h1 := (norm_inner_le_norm (𝕜 := ℝ) (y + condMean ε p p y) (H y)).trans (mul_le_mul_of_nonneg_right (hl y) (norm_nonneg (H y)))
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul (hb y) h1 (norm_nonneg _) (by positivity)) (Real.exp_pos (r * ‖y‖)).le
    exact h2.trans (le_of_eq (by ring))
  -- the transform vanishes at almost every point, hence everywhere
  have hT : ∀ t, ∫ y, Real.exp ⟪t, y⟫ * (⟪t, w₁ y⟫ + w₂ y) ∂p.meas = 0 := by
    have e1 : ∀ t, ∫ y, Real.exp ⟪t, y⟫ * (⟪t, w₁ y⟫ + w₂ y) ∂p.meas =
        ⟪t, ∫ y, Real.exp ⟪t, y⟫ • w₁ y ∂p.meas⟫ + ∫ y, Real.exp ⟪t, y⟫ • w₂ y ∂p.meas := fun t => by
      have i1 := integrable_exp_inner_smul m₁ g₁ t
      have i2 := integrable_exp_inner_smul m₂ g₂ t
      rw [← integral_inner i1, ← integral_add (i1.const_inner t) i2]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [real_inner_smul_right, smul_eq_mul]; ring
    have hc : Continuous fun z : V => ∫ y, Real.exp ⟪(2 / ε.1) • z, y⟫ * (⟪(2 / ε.1) • z, w₁ y⟫ + w₂ y) ∂p.meas := by
      simp only [e1]
      have c1 := (contDiff_exp_weight m₁ g₁).continuous
      have c2 := (contDiff_exp_weight m₂ g₂).continuous
      have c3 : Continuous fun z : V => (2 / ε.1) • z := by fun_prop
      exact (c3.inner (c1.comp c3)).add (c2.comp c3)
    have h1 : (fun z : V => ∫ y, Real.exp ⟪(2 / ε.1) • z, y⟫ * (⟪(2 / ε.1) • z, w₁ y⟫ + w₂ y) ∂p.meas) = 0 := by
      refine (Continuous.ae_eq_iff_eq volume hc continuous_const).1 ?_
      filter_upwards [h] with z hz
      simp only [gsm_eq, integral_const_mul] at hz
      refine (mul_eq_zero.1 hz).resolve_left ?_
      have := cst_pos (V := V) ε
      positivity
    intro t
    have h2 := congrFun h1 ((ε.1 / 2) • t)
    simp only [smul_smul, Pi.zero_apply] at h2
    rwa [show 2 / ε.1 * (ε.1 / 2) = 1 by field_simp, one_smul] at h2
  -- the test function in the variables of the transform
  set ψ : V → ℝ := fun y => Real.exp (-bw ε p y) * φ y with hψ
  have hψ1 : ContDiff ℝ ∞ ψ := (contDiff_bw.neg.exp).mul hφ
  have h2 := integral_gradient_add_eq_zero m₁ g₁ m₂ g₂ hT hψ1 hφc.mul_left
  have e : ∀ y, ⟪gradient ψ y, w₁ y⟫ + ψ y * w₂ y = ε.1 * ⟪gradient φ y, H y⟫ := fun y => by
    have h3 : gradient ψ y = Real.exp (-bw ε p y) • gradient φ y + (Real.exp (-bw ε p y) * φ y * (ε.1)⁻¹) • (y + condMean ε p p y) := by
      refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
      have h4 := ((hasFDerivAt_bw (ε := ε) (p := p) y).neg.exp).mul (hφ.differentiable (by simp) y).hasFDerivAt
      refine h4.congr_fderiv ?_
      ext v
      simp only [map_add, map_smul, add_apply, smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        real_inner_comm v, inner_gradient, Pi.neg_apply]
      rw [← inner_gradient φ y v, real_inner_comm]
      ring
    have h5 : Real.exp (-bw ε p y) * Real.exp (bw ε p y) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [h3]
    simp only [hw₁, hw₂, hψ, inner_add_left, real_inner_smul_left, real_inner_smul_right]
    have h6 : ε.1 * (ε.1)⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    linear_combination (ε.1 * ⟪gradient φ y, H y⟫ ) * h5 + (Real.exp (-bw ε p y) * φ y * Real.exp (bw ε p y) *
      (⟪y, H y⟫ + ⟪condMean ε p p y, H y⟫)) * h6
  simp only [e, integral_const_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left hε.ne'

end SGF.Lin
