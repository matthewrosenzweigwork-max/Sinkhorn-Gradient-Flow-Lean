module
public import SinkhornGradientFlow.Background.ComplexWave
public import SinkhornGradientFlow.Background.Residual
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Background.WaveHeat

/-! # Tubes, and the heat operator at complex points

Manuscript, Section 5.7 (l. 7700–7710 and l. 7740): the sets `D_l(ϱ)`, here with the Euclidean norm of the real part, and the entire
extension of `H f` for bounded `f`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Strip
variable {d : ℕ}

/-- the real part -/
def reC : CE d →L[ℝ] E d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => Complex.reCLM ∘L (EuclideanSpace.proj i : CE d →L[ℂ] ℂ).restrictScalars ℝ

/-- the imaginary part -/
def imC : CE d →L[ℝ] E d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => Complex.imCLM ∘L (EuclideanSpace.proj i : CE d →L[ℂ] ℂ).restrictScalars ℝ

@[simp] theorem reC_apply (z : CE d) (i : Fin d) : reC z i = (z i).re := rfl
@[simp] theorem imC_apply (z : CE d) (i : Fin d) : imC z i = (z i).im := rfl

theorem reC_toC (x : E d) : reC (toC x) = x := by ext i; simp
theorem imC_toC (x : E d) : imC (toC x) = 0 := by ext i; simp

theorem norm_sq_eq (z : CE d) : ‖z‖ ^ 2 = ‖reC z‖ ^ 2 + ‖imC z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reC_apply, imC_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

theorem norm_reC_le (z : CE d) : ‖reC z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [norm_sq_eq]; linarith [sq_nonneg ‖imC z‖]

theorem norm_imC_le (z : CE d) : ‖imC z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [norm_sq_eq]; linarith [sq_nonneg ‖reC z‖]

/-- the point `x + iθ` -/
def pt (x θ : E d) : CE d := toC x + Complex.I • toC θ

theorem pt_apply (x θ : E d) (i : Fin d) : pt x θ i = x i + Complex.I * θ i := by simp [pt]
@[simp] theorem reC_pt (x θ : E d) : reC (pt x θ) = x := by ext i; simp [pt_apply]
@[simp] theorem imC_pt (x θ : E d) : imC (pt x θ) = θ := by ext i; simp [pt_apply]
theorem pt_eq (z : CE d) : pt (reC z) (imC z) = z := by
  ext i; rw [pt_apply, reC_apply, imC_apply, mul_comm]; exact Complex.re_add_im _
theorem pt_zero (x : E d) : pt x 0 = toC x := by ext i; simp [pt_apply]
theorem pt_add_toC (x θ y : E d) : pt x θ + toC y = pt (x + y) θ := by ext i; simp [pt_apply]; ring

theorem continuous_pt : Continuous fun q : E d × E d => pt q.1 q.2 := by
  have := continuous_toC (d := d); unfold pt; fun_prop

/-- the set `{x + iθ : x ∈ Q, |θ| ≤ ϱ}`; for `Q = {|x|_∞ ≤ j}` it is the box `D_j(ϱ)` of the text -/
def strip (Q : Set (E d)) (ϱ : ℝ) : Set (CE d) := {z | reC z ∈ Q ∧ ‖imC z‖ ≤ ϱ}

theorem isCompact_strip {Q : Set (E d)} (hQ : IsCompact Q) (ϱ : ℝ) : IsCompact (strip Q ϱ) := by
  have h : strip Q ϱ = (fun q : E d × E d => pt q.1 q.2) '' (Q ×ˢ Metric.closedBall 0 ϱ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(reC z, imC z), ⟨hz.1, by simpa using hz.2⟩, pt_eq z⟩
    · rintro ⟨⟨x, θ⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using h1, by simpa using h2⟩
  rw [h]
  exact (hQ.prod (isCompact_closedBall _ _)).image continuous_pt

theorem strip_mono {Q Q' : Set (E d)} {ϱ ϱ' : ℝ} (h : Q ⊆ Q') (h' : ϱ ≤ ϱ') : strip Q ϱ ⊆ strip Q' ϱ' := fun _ hz => ⟨h hz.1, hz.2.trans h'⟩

theorem subset_of_nbhd {Q Q' : Set (E d)} (h : ∀ x ∈ Q, ∀ y : E d, ‖y‖ ≤ 1 → x + y ∈ Q') : Q ⊆ Q' := fun x hx => by simpa using h x hx 0 (by simp)

/-- the set `{x + iθ : |x| ≤ l, |θ| ≤ ϱ}` -/
def tube (d : ℕ) (l ϱ : ℝ) : Set (CE d) := {z | ‖reC z‖ ≤ l ∧ ‖imC z‖ ≤ ϱ}

theorem tube_eq (l ϱ : ℝ) : tube d l ϱ = strip (Metric.closedBall 0 l) ϱ := by ext z; simp [tube, strip]

theorem tube_mono {l l' ϱ ϱ' : ℝ} (h : l ≤ l') (h' : ϱ ≤ ϱ') : tube d l ϱ ⊆ tube d l' ϱ' :=
  fun _ hz => ⟨hz.1.trans h, hz.2.trans h'⟩

/-! ### the heat operator -/

theorem norm_gaussC (z : CE d) : ‖gaussC z‖ = Real.exp (‖imC z‖ ^ 2 / 2) * gauss (reC z) := by
  rw [gaussC, Complex.norm_exp, gauss, ← Real.exp_add]
  congr 1
  rw [Complex.neg_re, show (∑ i, z i ^ 2) / 2 = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, z i ^ 2 by push_cast; ring, Complex.re_ofReal_mul, Complex.re_sum,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h : ∀ i, (z i ^ 2).re = ‖reC z i‖ ^ 2 - ‖imC z i‖ ^ 2 := fun i => by
    rw [reC_apply, imC_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq, Complex.mul_re]; ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib]; ring

/-- `H f` at complex points -/
def heatC (f : E d → ℝ) (z : CE d) : ℂ := ∫ w, gaussC (z - toC w) * ((gaussConst (E d) * f w : ℝ) : ℂ)

theorem integral_gaussConst_gauss (x : E d) : ∫ w, gauss (x - w) * gaussConst (E d) = 1 := by
  have h := heat_eq_gconv (V := E d) (fun _ => 1) x
  simp only [heat, integral_const, probReal_univ, gconv, mul_one, smul_eq_mul] at h
  exact h.symm

theorem integrable_gauss_sub (x : E d) : Integrable fun w : E d => gauss (x - w) := by
  have h : Integrable fun w : E d => gauss (x - w) * gaussConst (E d) := by
    by_contra h
    have := integral_gaussConst_gauss x
    rw [integral_undef h] at this
    exact zero_ne_one this
  exact (integrable_mul_const_iff (IsUnit.mk0 _ (gaussConst_pos (V := E d)).ne') _).1 h

variable {f g : E d → ℝ} {M : ℝ}

theorem integrable_heatC (hf : Continuous f) (hM : ∀ x, |f x| ≤ M) (z : CE d) :
    Integrable fun w => gaussC (z - toC w) * ((gaussConst (E d) * f w : ℝ) : ℂ) := by
  have h1 := differentiable_gaussC (d := d).continuous
  have h2 := continuous_toC (d := d)
  have hc := gaussConst_pos (V := E d)
  refine ((integrable_gauss_sub (reC z)).const_mul (Real.exp (‖imC z‖ ^ 2 / 2) * (gaussConst (E d) * M))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun w => ?_)
  rw [norm_mul, norm_gaussC, Complex.norm_real, norm_mul, Real.norm_of_nonneg hc.le, map_sub, map_sub, reC_toC, imC_toC, sub_zero, Real.norm_eq_abs]
  calc _ ≤ Real.exp (‖imC z‖ ^ 2 / 2) * gauss (reC z - w) * (gaussConst (E d) * M) := by
        gcongr
        · exact mul_nonneg (Real.exp_pos _).le (gauss_pos _).le
        · exact hM w
    _ = _ := by ring

theorem heatC_toC (f : E d → ℝ) (x : E d) : heatC f (toC x) = (heat 1 f x : ℝ) := by
  rw [heat_eq_gconv, gconv, heatC, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have h : toC x - toC w = toC (x - w) := by ext i; simp
  beta_reduce
  rw [h, gaussC_toC]; push_cast; rfl

theorem heatC_sub (hf : Continuous f) (hM : ∀ x, |f x| ≤ M) (hg : Continuous g) {N : ℝ} (hN : ∀ x, |g x| ≤ N) (z : CE d) :
    heatC f z - heatC g z = heatC (fun x => f x - g x) z := by
  rw [heatC, heatC, heatC, ← integral_sub (integrable_heatC hf hM z) (integrable_heatC hg hN z)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce; push_cast; ring

/-- `|H f (x + iθ)| ≤ e^{|θ|²/2} sup |f|` -/
theorem norm_heatC_le (hM : ∀ x, |f x| ≤ M) (z : CE d) : ‖heatC f z‖ ≤ Real.exp (‖imC z‖ ^ 2 / 2) * M := by
  have hc := gaussConst_pos (V := E d)
  have h1 : ∫ w, Real.exp (‖imC z‖ ^ 2 / 2) * M * (gauss (reC z - w) * gaussConst (E d)) = Real.exp (‖imC z‖ ^ 2 / 2) * M := by
    rw [integral_const_mul, integral_gaussConst_gauss, mul_one]
  rw [← h1]
  refine norm_integral_le_of_norm_le (((integrable_gauss_sub (reC z)).mul_const _).const_mul _) (ae_of_all _ fun w => ?_)
  rw [norm_mul, norm_gaussC, Complex.norm_real, norm_mul, Real.norm_of_nonneg hc.le, map_sub, map_sub, reC_toC, imC_toC, sub_zero, Real.norm_eq_abs]
  calc _ ≤ Real.exp (‖imC z‖ ^ 2 / 2) * gauss (reC z - w) * (gaussConst (E d) * M) := by
        gcongr
        · exact mul_nonneg (Real.exp_pos _).le (gauss_pos _).le
        · exact hM w
    _ = _ := by ring

theorem gaussC_sub_toC (z : CE d) (w : E d) : gaussC (z - toC w) = gaussC z * (Complex.exp (Complex.I * ⟪toC w, (-Complex.I) • z⟫_ℂ) * gauss w) := by
  have h : Complex.I * ⟪toC w, (-Complex.I) • z⟫_ℂ = ⟪toC w, z⟫_ℂ := by
    rw [inner_smul_right, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [h, ← gaussC_toC, gaussC, gaussC, gaussC, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [PiLp.inner_apply, Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp; ring

/-- **`H f` is entire** for bounded `f` -/
theorem differentiable_heatC (hf : Continuous f) (hM : ∀ x, |f x| ≤ M) : Differentiable ℂ (heatC f) := by
  have hc := gaussConst_pos (V := E d)
  have h1 : ∀ R : ℝ, Integrable fun w : E d => Real.exp (R * ‖w‖) * ‖((gauss w * (gaussConst (E d) * f w) : ℝ) : ℂ)‖ := fun R => by
    have h2 := (integrable_exp_neg_mul_sq (V := E d) (c := 1 / 4) (by norm_num)).const_mul (Real.exp (R ^ 2) * (gaussConst (E d) * M))
    refine h2.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity), Complex.norm_real, norm_mul, norm_mul, Real.norm_of_nonneg (gauss_pos _).le, Real.norm_of_nonneg hc.le, Real.norm_eq_abs]
    have h3 : Real.exp (R * ‖w‖) * gauss w ≤ Real.exp (R ^ 2) * Real.exp (-(1 / 4 * ‖w‖ ^ 2)) := by
      rw [gauss, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (R - ‖w‖ / 2)])
    calc _ = Real.exp (R * ‖w‖) * gauss w * (gaussConst (E d) * |f w|) := by ring
      _ ≤ Real.exp (R ^ 2) * Real.exp (-(1 / 4 * ‖w‖ ^ 2)) * (gaussConst (E d) * M) := by gcongr; exact hM w
      _ = _ := by ring
  have h2 : Differentiable ℂ (cwave (volume : Measure (E d)) (fun w => w) fun w => ((gauss w * (gaussConst (E d) * f w) : ℝ) : ℂ)) :=
    differentiable_cwave aestronglyMeasurable_id (Continuous.aestronglyMeasurable (by fun_prop)) h1
  have h3 : heatC f = fun z => gaussC z * cwave (volume : Measure (E d)) (fun w => w) (fun w => ((gauss w * (gaussConst (E d) * f w) : ℝ) : ℂ)) ((-Complex.I) • z) :=
    funext fun z => by
      rw [heatC, cwave, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      beta_reduce
      rw [gaussC_sub_toC]; push_cast; ring
  rw [h3]
  exact differentiable_gaussC.mul (h2.comp (by fun_prop))

end SGF.Strip
