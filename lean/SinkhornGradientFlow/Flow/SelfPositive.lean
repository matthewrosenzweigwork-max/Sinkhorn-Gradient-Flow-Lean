module
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Plans.GaussianKernel

/-! # The self plan is positive definite on the space of labels

The inequality `∫ H(u)·H(v) dP(u,v) ≥ 0` for the self plan of two copies of the labels, manuscript lines 2972–2982.
The density is `a(u) a(v) K(X(u), X(v))`, and `K` is an integral of products `k(z - x) k(z - y)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {Ω : Type*} [MeasurableSpace Ω] {l : Measure Ω} [IsProbabilityMeasure l]
  {ε : Coeff} {q : PTwo V} {f : V → ℝ} {X : Ω → V}

/-- a density which is an integral of products `k(y,u) k(y,v)` is positive definite -/
theorem integral_mul_inner_nonneg_of_lintegral_mul {S : Type*} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {k : S × Ω → ℝ} (hk : Measurable k) (hk0 : ∀ w, 0 ≤ k w) {D : Ω × Ω → ℝ} (hD0 : ∀ z, 0 ≤ D z)
    (hD : ∀ z : Ω × Ω, ∫⁻ y, ENNReal.ofReal (k (y, z.1) * k (y, z.2)) ∂μ = ENNReal.ofReal (D z))
    {H : Ω → V} (hH : Measurable H) (hi : Integrable (fun z : Ω × Ω => D z * (‖H z.1‖ * ‖H z.2‖)) (l.prod l)) :
    0 ≤ ∫ z, D z * ⟪H z.1, H z.2⟫ ∂(l.prod l) := by
  set A : S × (Ω × Ω) → ℝ := fun w => k (w.1, w.2.1) * k (w.1, w.2.2) with hA
  have hA0 (w) : 0 ≤ A w := mul_nonneg (hk0 _) (hk0 _)
  have hAm : Measurable A := by simp only [hA]; fun_prop
  have hB : Measurable fun w : S × (Ω × Ω) => ENNReal.ofReal (A w * (‖H w.2.1‖ * ‖H w.2.2‖)) := by fun_prop
  -- the triple integral converges absolutely
  have hfin : ∫⁻ w, ENNReal.ofReal (A w * (‖H w.2.1‖ * ‖H w.2.2‖)) ∂(μ.prod (l.prod l)) < ⊤ := by
    rw [lintegral_prod_symm _ hB.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) hi.lintegral_lt_top
    simp_rw [fun y => ENNReal.ofReal_mul (q := ‖H z.1‖ * ‖H z.2‖) (hA0 (y, z))]
    have hm : Measurable fun y : S => ENNReal.ofReal (A (y, z)) := by fun_prop
    rw [lintegral_mul_const _ hm, hD, ENNReal.ofReal_mul (hD0 z)]
  have hTi : Integrable (fun w : S × (Ω × Ω) => A w * ⟪H w.2.1, H w.2.2⟫) (μ.prod (l.prod l)) := by
    have hm : Measurable fun w : S × (Ω × Ω) => A w * ⟪H w.2.1, H w.2.2⟫ := by fun_prop
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun w => ?_) hfin
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, Real.norm_of_nonneg (hA0 w)]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hA0 w)
  -- integrate over the auxiliary point first, or last
  have e1 : ∫ z, D z * ⟪H z.1, H z.2⟫ ∂(l.prod l) = ∫ y, ∫ z, A (y, z) * ⟪H z.1, H z.2⟫ ∂(l.prod l) ∂μ := by
    rw [← integral_prod _ hTi, integral_prod_symm _ hTi]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [integral_mul_const]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => hA0 (y, z))
      (hAm.comp measurable_prodMk_right).aestronglyMeasurable, hD, ENNReal.toReal_ofReal (hD0 z)]
  rw [e1]
  refine integral_nonneg_of_ae ?_
  rw [lintegral_prod _ hB.aemeasurable] at hfin
  filter_upwards [hTi.prod_right_ae, ae_lt_top hB.lintegral_prod_right' hfin.ne] with y hy hfy
  -- at almost every auxiliary point the weighted field is integrable over the labels
  have hgm : Measurable fun u => k (y, u) • H u := by fun_prop
  have hg : Integrable (fun u => k (y, u) • H u) l := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have e2 : ∫⁻ z : Ω × Ω, ENNReal.ofReal (A (y, z) * (‖H z.1‖ * ‖H z.2‖)) ∂(l.prod l) =
        (∫⁻ u, ‖k (y, u) • H u‖ₑ ∂l) * ∫⁻ u, ‖k (y, u) • H u‖ₑ ∂l := by
      rw [← lintegral_prod_mul hgm.eNorm.aemeasurable hgm.eNorm.aemeasurable]
      refine lintegral_congr fun z => ?_
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), norm_smul, norm_smul,
        Real.norm_of_nonneg (hk0 _), Real.norm_of_nonneg (hk0 _)]
      congr 1
      simp only [hA]
      ring
    rw [e2] at hfy
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    simp [hcon] at hfy
  -- the inner integral is the square of a norm
  have e3 : ∫ z, A (y, z) * ⟪H z.1, H z.2⟫ ∂(l.prod l) =
      ⟪∫ u, k (y, u) • H u ∂l, ∫ u, k (y, u) • H u ∂l⟫ := by
    rw [integral_prod _ hy, real_inner_comm, ← integral_inner hg]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only
    rw [real_inner_comm, ← integral_inner hg]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [hA, real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [Pi.zero_apply]
  rw [e3]
  exact real_inner_self_nonneg

/-- the self density at two labels, as an integral of products -/
theorem lintegral_gaussk_label (ε : Coeff) (f : V → ℝ) (X : Ω → V) (z : Ω × Ω) :
    ∫⁻ y : V, ENNReal.ofReal (Real.exp ((‖X z.1‖ ^ 2 / 2 - f (X z.1)) / ε.1) * gaussk ε (y - X z.1) *
      (Real.exp ((‖X z.2‖ ^ 2 / 2 - f (X z.2)) / ε.1) * gaussk ε (y - X z.2))) =
      ENNReal.ofReal (Real.exp (labelExp ε f f X X z)) := by
  have hε := ε.2
  have h1 (y : V) : ENNReal.ofReal (Real.exp ((‖X z.1‖ ^ 2 / 2 - f (X z.1)) / ε.1) * gaussk ε (y - X z.1) *
      (Real.exp ((‖X z.2‖ ^ 2 / 2 - f (X z.2)) / ε.1) * gaussk ε (y - X z.2))) =
      ENNReal.ofReal (Real.exp ((‖X z.1‖ ^ 2 / 2 - f (X z.1)) / ε.1 + (‖X z.2‖ ^ 2 / 2 - f (X z.2)) / ε.1)) *
        (ENNReal.ofReal (gaussk ε (y - X z.1)) * ENNReal.ofReal (gaussk ε (y - X z.2))) := by
    rw [← ENNReal.ofReal_mul (gaussk_nonneg _ _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]
    congr 1
    ring
  simp_rw [h1]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_gaussk_mul, gaussK, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, labelExp]
  congr 2
  rw [norm_sub_sq_real]
  field_simp
  ring

/-- **positivity of the self plan** against products of a square-integrable field of labels -/
theorem IsDualPair.integral_inner_self_nonneg (h : IsDualPair ε q q f f) (hX : MeasurePreserving X l q.meas)
    {H : Ω → V} (hH : Measurable H) (hH2 : MemLp H 2 l) :
    0 ≤ ∫ z, ⟪H z.1, H z.2⟫ ∂(expPlan l l (labelExp ε f f X X)) := by
  have hf := h.measurable_left
  have hXm := hX.measurable
  have hs := h.measurable_label hXm hXm
  have hc := h.isCoupling_label hX hX
  have hN : Integrable (fun z : Ω × Ω => ‖H z.1‖ * ‖H z.2‖) (expPlan l l (labelExp ε f f X X)) :=
    ((hH2.comp_measurePreserving hc.measurePreserving_fst).norm).integrable_mul
      (hH2.comp_measurePreserving hc.measurePreserving_snd).norm
  rw [integral_expPlan hs]
  refine integral_mul_inner_nonneg_of_lintegral_mul (μ := (volume : Measure V))
    (k := fun w : V × Ω => Real.exp ((‖X w.2‖ ^ 2 / 2 - f (X w.2)) / ε.1) * gaussk ε (w.1 - X w.2)) (by fun_prop)
    (fun w => mul_nonneg (Real.exp_pos _).le (gaussk_nonneg _ _)) (fun z => (Real.exp_pos _).le)
    (fun z => lintegral_gaussk_label ε f X z) hH ((integrable_expPlan_iff hs).1 hN)

end SGF
