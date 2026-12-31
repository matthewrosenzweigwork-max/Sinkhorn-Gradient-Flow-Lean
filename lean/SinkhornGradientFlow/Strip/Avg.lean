module
public import SinkhornGradientFlow.Strip.HeatC
public import SinkhornGradientFlow.Scaling.Average
import SinkhornGradientFlow.Strip.NonVanishing
import SinkhornGradientFlow.Background.FactorMeasures

/-! # The Gaussian average `P_α` at complex points

Manuscript, l. 7739–7765 and 7819–7822: `P_α U` is entire, it has no zeros in the strip `|θ| < ε√m`, and it depends continuously on `U`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Strip
variable {d : ℕ} {α s M : ℝ} {U U' : E d → ℝ}

/-- `P_α U` at complex points -/
def avgZ (α s : ℝ) (U : E d → ℝ) (z : CE d) : ℂ := heatC (fun w => U (√s • w)) (((α / √s : ℝ) : ℂ) • z)

theorem imC_ofReal_smul (c : ℝ) (z : CE d) : imC ((c : ℂ) • z) = c • imC z := by ext i; simp

theorem avgZ_toC (hs : 0 < s) (U : E d → ℝ) (x : E d) : avgZ α s U (toC x) = (avg α s U x : ℝ) := by
  have hr : 0 < √s := Real.sqrt_pos.2 hs
  have e : ((α / √s : ℝ) : ℂ) • toC x = toC ((α / √s) • x) := by ext i; simp
  rw [avgZ, e, heatC_toC, avg, heat, heat]
  congr 2
  funext g
  rw [Real.sqrt_one, one_smul, smul_add, smul_smul, mul_div_cancel₀ _ hr.ne']

theorem differentiable_avgZ (hU : Continuous U) (hM : ∀ x, |U x| ≤ M) : Differentiable ℂ (avgZ α s U) :=
  (differentiable_heatC (f := fun w => U (√s • w)) (by fun_prop) fun _ => hM _).comp (by fun_prop)

theorem norm_avgZ_sub_le (hU : Continuous U) (hM : ∀ x, |U x| ≤ M) (hU' : Continuous U') (hM' : ∀ x, |U' x| ≤ M) {δ : ℝ} (h : ∀ x, |U x - U' x| ≤ δ) (z : CE d) :
    ‖avgZ α s U z - avgZ α s U' z‖ ≤ Real.exp ((α / √s) ^ 2 * ‖imC z‖ ^ 2 / 2) * δ := by
  rw [avgZ, avgZ, heatC_sub (f := fun w => U (√s • w)) (g := fun w => U' (√s • w)) (by fun_prop) (fun _ => hM _) (by fun_prop) fun _ => hM' _]
  refine (norm_heatC_le (f := fun w => U (√s • w) - U' (√s • w)) (fun _ => h _) _).trans_eq ?_
  rw [imC_ofReal_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- **no zeros in the strip**, l. 7739–7765: the hypothesis is the convexity of the potential of the density `e^{-λ|x|²/2} U P_α U`, `λ = (1-α²)/s` -/
theorem avgZ_ne_zero (hα : 0 < α) (hs : 0 < s) (hU : Continuous U) {c C m : ℝ} (hc : 0 < c) (hcU : ∀ x, c ≤ U x) (hUC : ∀ x, U x ≤ C) (hm : 0 < m)
    (hW : StrongConvexOn univ m fun x : E d => (1 - α ^ 2) / s / 2 * ‖x‖ ^ 2 - Real.log (U x) - Real.log (avg α s U x)) {z : CE d} (hz : α * ‖imC z‖ < s * √m) :
    avgZ α s U z ≠ 0 := by
  have hr : 0 < √s := Real.sqrt_pos.2 hs
  have hr2 : √s ^ 2 = s := Real.sq_sqrt hs.le
  refine heatC_ne_zero (u := fun w => U (√s • w)) (α := α) (κ := m * s) (by fun_prop) hc (fun _ => hcU _) (fun _ => hUC _) (by positivity) ?_ ?_
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    obtain ⟨-, h⟩ := hW
    have h1 := h (mem_univ (√s • x)) (mem_univ (√s • y)) ha hb hab
    have e1 : ∀ v : E d, avg α s U (√s • v) = heat 1 (fun w => U (√s • w)) (α • v) := fun v => by
      rw [avg, heat, heat]
      congr 1; funext g
      rw [Real.sqrt_one, one_smul, smul_add, smul_comm]
    have e2 : ∀ v : E d, (1 - α ^ 2) / s / 2 * ‖√s • v‖ ^ 2 = (1 - α ^ 2) / 2 * ‖v‖ ^ 2 := fun v => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr2]; field_simp
    have e3 : a • √s • x + b • √s • y = √s • (a • x + b • y) := by rw [smul_add, smul_comm a, smul_comm b]
    have e4 : ‖√s • x - √s • y‖ ^ 2 = s * ‖x - y‖ ^ 2 := by rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr2]
    beta_reduce at h1 ⊢
    rw [e3, e1, e1, e1, e2, e2, e2, e4] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  · rw [imC_ofReal_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, hr2]
    have h1 : (α * ‖imC z‖) ^ 2 < (s * √m) ^ 2 := by gcongr
    rw [mul_pow, mul_pow, Real.sq_sqrt hm.le] at h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs]
    linarith

/-- **l. 7771–7774, 7819–7822**: bounded functions that agree on large balls have close averages on a strip -/
theorem tendsto_avgZ_strip {Q : Set (E d)} (hQ : IsCompact Q) {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {f : ι → E d → ℝ} {h : E d → ℝ} (hf : ∀ i, Continuous (f i)) (hh : Continuous h)
    (hfM : ∀ i x, |f i x| ≤ M) (hhM : ∀ x, |h x| ≤ M) (hfh : ∀ x, ∀ᶠ i in L, f i x = h x) (ϱ : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in L, ∀ z ∈ strip Q ϱ, ‖avgZ α s (f i) z - avgZ α s h z‖ ≤ e := by
  obtain ⟨B, hB⟩ := (isCompact_strip hQ ϱ).isBounded.exists_norm_le
  set R := |α / √s| * B with hR
  have hg := gaussConst_pos (V := E d)
  have h0 : Tendsto (fun i => ∫ w : E d, Real.exp (R ^ 2 / 2) * Real.exp (-(1 / 4 * ‖w‖ ^ 2)) * (gaussConst (E d) * |f i (√s • w) - h (√s • w)|)) L (𝓝 (∫ _ : E d, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => Real.exp (R ^ 2 / 2) * (gaussConst (E d) * (2 * M)) * Real.exp (-(1 / 4 * ‖w‖ ^ 2))) (.of_forall fun i => ?_)
      (.of_forall fun i => ae_of_all _ fun w => ?_) ((integrable_exp_neg_mul_sq (V := E d) (c := 1 / 4) (by norm_num)).const_mul _) (ae_of_all _ fun w => ?_)
    · have := hf i; exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (by positivity)]
      have : |f i (√s • w) - h (√s • w)| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hfM i (√s • w), hhM (√s • w)])
      calc _ ≤ Real.exp (R ^ 2 / 2) * Real.exp (-(1 / 4 * ‖w‖ ^ 2)) * (gaussConst (E d) * (2 * M)) := by gcongr
        _ = _ := by ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hfh (√s • w)] with i hi
      rw [hi, sub_self, abs_zero, mul_zero, mul_zero]
  rw [integral_zero] at h0
  filter_upwards [h0.eventually (Iic_mem_nhds he)] with i hi z hz
  rw [avgZ, avgZ, heatC_sub (f := fun w => f i (√s • w)) (g := fun w => h (√s • w)) (by have := hf i; fun_prop) (fun _ => hfM i _) (by fun_prop) fun _ => hhM _]
  refine le_trans (norm_integral_le_of_norm_le ?_ (ae_of_all _ fun w => ?_)) hi
  · refine ((integrable_exp_neg_mul_sq (V := E d) (c := 1 / 4) (by norm_num)).const_mul (Real.exp (R ^ 2 / 2) * (gaussConst (E d) * (2 * M)))).mono'
      (by have := hf i; exact Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have : |f i (√s • w) - h (√s • w)| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hfM i (√s • w), hhM (√s • w)])
    calc _ ≤ Real.exp (R ^ 2 / 2) * Real.exp (-(1 / 4 * ‖w‖ ^ 2)) * (gaussConst (E d) * (2 * M)) := by gcongr
      _ = _ := by ring
  · rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_of_nonneg hg.le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((norm_gaussC_sub_le _ w).trans ?_) (by positivity)
    have h1 : ‖((α / √s : ℝ) : ℂ) • z‖ ≤ R := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB z hz) (abs_nonneg _)
    gcongr

end SGF.Strip
