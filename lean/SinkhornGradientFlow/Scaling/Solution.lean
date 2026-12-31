module
public import SinkhornGradientFlow.Scaling.Gradient
public import SinkhornGradientFlow.Scaling.JetTools

/-! # Bounds for solutions of the scaling equation

(eq:relative-scaling), l. 7423, and the decay of the gradient, l. 7461–7515, for the equation `v + θ log P e^v = f` with `0 ≤ θ ≤ 1`. All
constants are independent of `θ`. A barrier replaces the series over the chain in the text. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {α s θ : ℝ} {f v : V → ℝ}

/-- a bounded continuous solution of `v + θ log P e^v = f` -/
def IsSolution (α s θ : ℝ) (f v : V → ℝ) : Prop :=
  Continuous v ∧ (∃ M, ∀ x, |v x| ≤ M) ∧ ∀ x, v x + θ * Real.log (avg α s (fun y => Real.exp (v y)) x) = f x

theorem contDiff_log_avg (hs : 0 < s) (hv : Continuous v) {M : ℝ} (hM : ∀ x, |v x| ≤ M) :
    ContDiff ℝ ∞ fun x => Real.log (avg α s (fun y => Real.exp (v y)) x) := by
  obtain ⟨_, _, h⟩ := exists_avg_bound (V := V) α hs 0
  exact contDiff_log_of_pos (h _ _ (by fun_prop) (exp_bdd hM)).1 fun x => avg_exp_pos hv hM x

/-- the derivatives of `log P e^v` are bounded in terms of `sup |v|` only -/
theorem bddJets_log_avg {ι : Type*} {L : Filter ι} (hs : 0 < s) {v : ι → V → ℝ} (hv : ∀ i, Continuous (v i)) {M : ℝ}
    (hM : ∀ᶠ i in L, ∀ x, |v i x| ≤ M) : BddJets L fun i x => Real.log (avg α s (fun y => Real.exp (v i y)) x) := by
  obtain ⟨_, _, h⟩ := exists_avg_bound (V := V) α hs 0
  refine BddJets.log (.of_forall fun j => ?_) (hM.mono fun i hi => (h _ _ (by have := hv i; fun_prop) (exp_bdd hi)).1) (Real.exp_pos (-M))
    (hM.mono fun i hi x => (avg_exp_mem (hv i) hi x).1)
  obtain ⟨C, _, h1⟩ := exists_avg_bound (V := V) α hs j
  exact ⟨C * Real.exp M, hM.mono fun i hi => (h1 _ _ (by have := hv i; fun_prop) (exp_bdd hi)).2⟩

namespace IsSolution

theorem eq (h : IsSolution α s θ f v) : v = fun x => f x - θ * Real.log (avg α s (fun y => Real.exp (v y)) x) :=
  funext fun x => by linarith [h.2.2 x]

theorem contDiff (h : IsSolution α s θ f v) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ v := by
  obtain ⟨M, hM⟩ := h.2.1
  rw [h.eq]; exact hf.sub (contDiff_const.mul (contDiff_log_avg hs h.1 hM))

/-- uniformly bounded solutions have uniformly bounded derivatives -/
theorem bddJets {ι : Type*} {L : Filter ι} (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {v : ι → V → ℝ} {θ : ι → ℝ}
    (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1) (h : ∀ i, IsSolution α s (θ i) f (v i)) {M : ℝ} (hM : ∀ i x, |v i x| ≤ M) : BddJets L v := by
  have h1 := bddJets_log_avg (L := L) (α := α) hs (fun i => (h i).1) (.of_forall hM)
  have hd : ∀ᶠ i in L, ContDiff ℝ ∞ fun x => Real.log (avg α s (fun y => Real.exp (v i y)) x) := .of_forall fun i => contDiff_log_avg hs (h i).1 (hM i)
  have h2 := (bddJets_of_hasCompactSupport hf hfc).sub (h1.const_mul_bdd hd (c := θ) fun i => by rw [abs_of_nonneg (hθ i).1]; exact (hθ i).2)
    (.of_forall fun _ => hf) (hd.mono fun i hi => contDiff_const.mul hi)
  have e : v = fun i x => f x - θ i * Real.log (avg α s (fun y => Real.exp (v i y)) x) := funext fun i => (h i).eq
  rw [e]; exact h2

theorem exists_fderiv_bound (h : IsSolution α s θ f v) (hθ : θ ∈ Icc (0 : ℝ) 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ K, ∀ x, ‖fderiv ℝ v x‖ ≤ K := by
  obtain ⟨M, hM⟩ := h.2.1
  obtain ⟨K, -, h1⟩ := bddJets (ι := Unit) (L := ⊤) hs hf hfc (v := fun _ => v) (θ := fun _ => θ) (fun _ => hθ) (fun _ => h) (fun _ => hM) 1
  refine ⟨K, fun x => ?_⟩
  rw [← norm_iteratedFDeriv_one]
  exact (Filter.eventually_top.1 h1) () x 1 le_rfl

/-- the gradient equation, as an inequality -/
theorem norm_fderiv_le (h : IsSolution α s θ f v) (hθ : θ ∈ Icc (0 : ℝ) 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (x : V) :
    ‖fderiv ℝ v x‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ (fun x => Real.log (avg α s (fun y => Real.exp (v y)) x)) x‖ := by
  obtain ⟨M, hM⟩ := h.2.1
  have h1 : Differentiable ℝ fun x => Real.log (avg α s (fun y => Real.exp (v y)) x) := (contDiff_log_avg hs h.1 hM).differentiable (by simp)
  have h2 : fderiv ℝ v x = fderiv ℝ f x - θ • fderiv ℝ (fun x => Real.log (avg α s (fun y => Real.exp (v y)) x)) x := by
    conv_lhs => rw [h.eq]
    rw [fderiv_fun_sub (hf.differentiable (by simp) x) ((h1 x).const_mul θ), fderiv_const_mul (h1 x)]
  rw [h2]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, Real.norm_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ.2

end IsSolution

/-- a function bounded above that satisfies `G ≤ g + m → G ≤ g + αm` is bounded by `g` -/
theorem le_of_improve {G g : V → ℝ} (hα : 0 ≤ α) (hα1 : α < 1) {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ x, G x ≤ g x + B)
    (h : ∀ m ≥ 0, (∀ x, G x ≤ g x + m) → ∀ x, G x ≤ g x + α * m) (x : V) : G x ≤ g x := by
  have h1 : ∀ n : ℕ, ∀ x, G x ≤ g x + α ^ n * B := fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih => intro x; rw [pow_succ', mul_assoc]; exact h _ (by positivity) ih x
  have h2 : Tendsto (fun n : ℕ => g x + α ^ n * B) atTop (𝓝 (g x + 0 * B)) := ((tendsto_pow_atTop_nhds_zero_of_lt_one hα hα1).mul_const B).const_add _
  rw [zero_mul, add_zero] at h2
  exact ge_of_tendsto' h2 fun n => h1 n x

/-- `|∇v| ≤ sup |∇f| / (1 - α)`, l. 7430–7459 -/
theorem IsSolution.norm_fderiv_le_div (h : IsSolution α s θ f v) (hθ : θ ∈ Icc (0 : ℝ) 1) (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {F : ℝ} (hF : ∀ x, ‖fderiv ℝ f x‖ ≤ F) (x : V) : ‖fderiv ℝ v x‖ ≤ F / (1 - α) := by
  obtain ⟨M, hM⟩ := h.2.1
  obtain ⟨K, hK⟩ := h.exists_fderiv_bound hθ hs hf hfc
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  have ha : 0 < 1 - α := by linarith
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine le_of_improve (G := fun x => ‖fderiv ℝ v x‖) (g := fun _ => F / (1 - α)) hα.le hα1 hK0 (fun x => (hK x).trans (by linarith [div_nonneg hF0 ha.le])) (fun m hm h1 x => ?_) x
  have h2 := norm_fderiv_log_avg_le_barrier (s := s) (A := 1) (C := 0) hα hα1.le ((h.contDiff hs hf).of_le (by simp)) hK hM one_pos le_rfl
    (m := F / (1 - α) + m) (fun y => by simpa using h1 y) x
  rw [zero_mul, mul_zero, zero_add] at h2
  refine ((h.norm_fderiv_le hθ hs hf x).trans (add_le_add (hF x) h2)).trans_eq ?_
  field_simp; ring

/-- **decay of the gradient**, `|∇v(x)| ≤ C (A + |x|)^{-1/2}`, l. 7461–7497 -/
theorem exists_barrier_bound (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ A > 0, ∃ C ≥ 0, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v, IsSolution α s θ f v → ∀ x, ‖fderiv ℝ v x‖ ≤ C * barrier A x := by
  have cD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hDc : HasCompactSupport (fderiv ℝ f) := hfc.fderiv ℝ
  obtain ⟨F, hF⟩ := hDc.exists_bound_of_continuous cD
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  have ha : 0 < 1 - α := by linarith
  set K := F / (1 - α)
  set q := momentRatio V (K * √s)
  have hq : 0 ≤ q := momentRatio_nonneg _
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have hr : √α < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hα1
  have hr0 := Real.sqrt_pos.2 hα
  set ρ := (1 + √α) / 2 with hρ
  have hρ1 : 0 < 1 - ρ := by rw [hρ]; linarith
  set A := √s * q * 2 / (1 - √α) + 1 with hA
  have hr2 : 0 < 1 - √α := by linarith
  have hA0 : 0 < A := by positivity
  have hρA : √α * (1 + √s / A * q) ≤ ρ := by
    have h1 : √s / A * q ≤ (1 - √α) / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hA0, hA]
      have : (1 - √α) / 2 * (√s * q * 2 / (1 - √α) + 1) = √s * q + (1 - √α) / 2 := by field_simp
      linarith
    have h0 : 0 ≤ √s / A * q := by positivity
    rw [hρ]; nlinarith
  -- the constant
  obtain ⟨R, hR⟩ := hDc.isBounded.exists_norm_le
  have hbR : 0 < (√(A + |R|))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  set C := F / ((1 - ρ) * (√(A + |R|))⁻¹) with hC
  have hC0 : 0 ≤ C := by positivity
  have hfC : ∀ x, ‖fderiv ℝ f x‖ ≤ (1 - ρ) * (C * barrier A x) := fun x => by
    have hB := barrier_pos hA0 x
    by_cases hx : x ∈ tsupport (fderiv ℝ f)
    · have h1 : (√(A + |R|))⁻¹ ≤ barrier A x :=
        inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by linarith [(hR x hx).trans (le_abs_self R)]))
      calc _ ≤ F := hF x
        _ = (1 - ρ) * (C * (√(A + |R|))⁻¹) := by rw [hC]; field_simp
        _ ≤ _ := by gcongr
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; positivity
  refine ⟨A, hA0, C, hC0, fun θ hθ v h x => ?_⟩
  obtain ⟨M, hM⟩ := h.2.1
  have hK := h.norm_fderiv_le_div hθ hα hα1 hs hf hfc hF
  have hK0 : 0 ≤ K := by positivity
  refine le_of_improve (G := fun x => ‖fderiv ℝ v x‖) (g := fun x => C * barrier A x) hα.le hα1 hK0
    (fun x => (hK x).trans (by linarith [mul_nonneg hC0 (barrier_pos hA0 x).le])) (fun m hm h1 x => ?_) x
  have h2 := norm_fderiv_log_avg_le_barrier (s := s) hα hα1.le ((h.contDiff hs hf).of_le (by simp)) hK hM hA0 hC0 h1 x
  have hB : 0 ≤ C * barrier A x := mul_nonneg hC0 (barrier_pos hA0 x).le
  have h3 := mul_le_mul_of_nonneg_right hρA hB
  have h4 := h.norm_fderiv_le hθ hs hf x
  linarith [hfC x]

end SGF.Scaling
