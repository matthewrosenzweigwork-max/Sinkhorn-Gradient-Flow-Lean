module
public import SinkhornGradientFlow.Linear.WeightedPlan
public import SinkhornGradientFlow.Linear.Contraction

/-! # Optimal plans at first order around the self plan

For bounded mean-zero functions `w₁, w₂` the plan `(1 + δ w₁(X)) (1 + δ w₂(Y)) dπ_{p,p} / Z` is the optimal plan of its marginals. Their
densities are `1 + δ (w₁ + P w₂) + O(δ²)` and `1 + δ (w₂ + P w₁) + O(δ²)`, and the conditional mean is `B + δ ε ∇P w₂ / (1 + δ P w₂)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {w w₁ w₂ : V → ℝ} {W : ℝ} {m : ℝ}

/-- continuous functions bounded by `W` with mean zero -/
def IsBump (p : PTwo V) (W : ℝ) (w : V → ℝ) : Prop := Continuous w ∧ (∀ x, |w x| ≤ W) ∧ ∫ x, w x ∂p.meas = 0

namespace IsBump

theorem memLp (h : IsBump p W w) : MemLp w 2 p.meas := MemLp.of_bound h.1.aestronglyMeasurable W (ae_of_all _ h.2.1)
theorem integrable (h : IsBump p W w) : Integrable w p.meas := h.memLp.integrable (by norm_num)

theorem abs_avg_le (hG : HasGaussianMoment p.meas) (h : IsBump p W w) (x : V) : |avg ε p w x| ≤ W := by
  have i := integrable_kern_mul (ε := ε) hG h.memLp x
  have e : ∫ y, kern ε p x y * W ∂p.meas = W := by rw [integral_mul_const, integral_kern, one_mul]
  refine (abs_integral_le_integral_abs).trans ((integral_mono i.abs ((integrable_kern ε p x).mul_const W) fun y => ?_).trans_eq e)
  simp only [abs_mul, abs_of_pos (kern_pos ε p x y)]
  exact mul_le_mul_of_nonneg_left (h.2.1 y) (kern_pos ε p x y).le

theorem avg (hG : HasGaussianMoment p.meas) (h : IsBump p W w) : IsBump p W (avg ε p w) :=
  ⟨(contDiff_avg hG h.memLp).continuous, h.abs_avg_le hG, (integral_avg h.integrable).2.trans h.2.2⟩

theorem add {W' : ℝ} (h₁ : IsBump p W w₁) (h₂ : IsBump p W' w₂) : IsBump p (W + W') fun x => w₁ x + w₂ x :=
  ⟨h₁.1.add h₂.1, fun x => (abs_add_le _ _).trans (add_le_add (h₁.2.1 x) (h₂.2.1 x)), by
    rw [integral_add h₁.integrable h₂.integrable, h₁.2.2, h₂.2.2, add_zero]⟩

theorem neg (h : IsBump p W w) : IsBump p W fun x => -w x :=
  ⟨h.1.neg, fun x => by rw [abs_neg]; exact h.2.1 x, by rw [integral_neg, h.2.2, neg_zero]⟩

/-- the gradient of the average of a bounded function is bounded -/
theorem norm_gradient_avg_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hG : HasGaussianMoment p.meas) (h : IsBump p W w) (x : V) :
    ‖gradient (Lin.avg ε p w) x‖ ≤ W / (√m * ε.1) := by
  have hε := ε.2
  have hW : 0 ≤ W := (abs_nonneg _).trans (h.2.1 x)
  have hb : ∀ y, w y ^ 2 ≤ W ^ 2 := fun y => sq_le_sq' (abs_le.1 (h.2.1 y)).1 (abs_le.1 (h.2.1 y)).2
  have m2 : MemLp (fun y => w y ^ 2) 2 p.meas := MemLp.of_bound (h.1.pow 2).aestronglyMeasurable (W ^ 2) (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb y)
  have i := integrable_kern_mul (ε := ε) hG m2 x
  have h1 := norm_gradient_avg_sq_le hm hp hG h.memLp i
  have h2 : Lin.avg ε p (fun y => w y ^ 2) x ≤ W ^ 2 := by
    refine (integral_mono i ((integrable_kern ε p x).mul_const (W ^ 2)) fun y => mul_le_mul_of_nonneg_left (hb y) (kern_pos ε p x y).le).trans_eq ?_
    rw [integral_mul_const, integral_kern, one_mul]
  rw [le_div_iff₀ (by positivity)]
  refine abs_le_of_sq_le_sq' ?_ hW |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt hm.le]
  nlinarith [sq_nonneg (Lin.avg ε p w x)]

theorem exists_lipschitz_avg (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hG : HasGaussianMoment p.meas) (h : IsBump p W w) :
    ∃ K, LipschitzWith K (Lin.avg ε p w) := by
  refine ⟨(W / (√m * ε.1)).toNNReal, lipschitzWith_of_nnnorm_fderiv_le ((contDiff_avg hG h.memLp).differentiable (by simp)) fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, ← norm_gradient_eq]
  exact (h.norm_gradient_avg_le hm hp hG x).trans (Real.le_coe_toNNReal _)

/-- the average is symmetric -/
theorem integral_mul_avg {W' : ℝ} (h₁ : IsBump p W w₁) (h₂ : IsBump p W' w₂) :
    ∫ x, w₁ x * Lin.avg ε p w₂ x ∂p.meas = ∫ x, w₂ x * Lin.avg ε p w₁ x ∂p.meas := by
  have hk : Continuous fun z : V × V => kern ε p z.1 z.2 := continuous_kern ε p
  have c1 := h₁.1
  have c2 := h₂.1
  have hW : 0 ≤ W := (abs_nonneg _).trans (h₁.2.1 0)
  have hi : Integrable (fun z : V × V => w₁ z.1 * (kern ε p z.1 z.2 * w₂ z.2)) (p.meas.prod p.meas) := by
    refine ((integrable_prod_kern_mul (ε := ε) h₂.integrable).norm.const_mul W).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((c1.comp continuous_fst).mul (hk.mul (c2.comp continuous_snd))).aestronglyMeasurable
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h₁.2.1 _) (norm_nonneg _)
  calc _ = ∫ x, ∫ y, w₁ x * (kern ε p x y * w₂ y) ∂p.meas ∂p.meas := integral_congr_ae (ae_of_all _ fun x => (integral_const_mul _ _).symm)
    _ = ∫ y, ∫ x, w₁ x * (kern ε p x y * w₂ y) ∂p.meas ∂p.meas := integral_integral_swap hi
    _ = _ := integral_congr_ae (ae_of_all _ fun y => by
      simp only [Lin.avg]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [kern_comm ε p x y]; ring)

end IsBump

theorem density_expansion {δ a b Z W : ℝ} (hδ : |δ| * W ≤ 1 / 8) (ha : |a| ≤ W) (hb : |b| ≤ W) (hZ : |Z - 1| ≤ δ ^ 2 * W ^ 2) :
    63 / 64 ≤ Z ∧ Z ≤ 65 / 64 ∧ 1 / 2 ≤ (1 + δ * a) * (1 + δ * b) / Z ∧ (1 + δ * a) * (1 + δ * b) / Z ≤ 2 ∧
      |(1 + δ * a) * (1 + δ * b) / Z - 1 - δ * (a + b)| ≤ 3 * W ^ 2 * δ ^ 2 := by
  have hW : 0 ≤ W := (abs_nonneg _).trans ha
  have h0 : δ ^ 2 * W ^ 2 ≤ 1 / 64 := by
    have : δ ^ 2 * W ^ 2 = (|δ| * W) ^ 2 := by rw [mul_pow, sq_abs]
    rw [this]; nlinarith [mul_nonneg (abs_nonneg δ) hW]
  have h1 := abs_le.1 hZ
  have ha' : |δ * a| ≤ 1 / 8 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans hδ
  have hb' : |δ * b| ≤ 1 / 8 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans hδ
  have a1 := abs_le.1 ha'
  have b1 := abs_le.1 hb'
  have z1 : 63 / 64 ≤ Z := by linarith
  have z2 : Z ≤ 65 / 64 := by linarith
  have z0 : 0 < Z := by linarith
  refine ⟨z1, z2, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ z0]; nlinarith
  · rw [div_le_iff₀ z0]; nlinarith
  · have hab : |δ ^ 2 * (a * b)| ≤ δ ^ 2 * W ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg δ), abs_mul, sq W]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (abs_nonneg _) hW) (sq_nonneg _)
    have hc : |(Z - 1) * (1 + δ * (a + b))| ≤ δ ^ 2 * W ^ 2 * (5 / 4) := by
      rw [abs_mul]
      refine mul_le_mul hZ ?_ (abs_nonneg _) (by positivity)
      rw [abs_le]; constructor <;> nlinarith
    have e : (1 + δ * a) * (1 + δ * b) / Z - 1 - δ * (a + b) = (δ ^ 2 * (a * b) - (Z - 1) * (1 + δ * (a + b))) / Z := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos z0, div_le_iff₀ z0]
    refine (abs_sub _ _).trans ?_
    nlinarith [sq_nonneg (δ * W)]

/-- **plans near the self plan** -/
theorem exists_perturbed_plan (hG : HasGaussianMoment p.meas) (h₁ : IsBump p W w₁) (h₂ : IsBump p W w₂) {δ : ℝ} (hδ : |δ| * W ≤ 1 / 8) :
    ∃ (q ν : PTwo V) (ϱ₁ ϱ₂ : V → ℝ), IsWeight (1 / 2) 2 ϱ₁ ∧ IsWeight (1 / 2) 2 ϱ₂ ∧
      q.meas = p.meas.withDensity (fun x => ENNReal.ofReal (ϱ₁ x)) ∧ ν.meas = p.meas.withDensity (fun x => ENNReal.ofReal (ϱ₂ x)) ∧
      (∀ x, |ϱ₁ x - 1 - δ * (w₁ x + avg ε p w₂ x)| ≤ 3 * W ^ 2 * δ ^ 2) ∧
      (∀ x, |ϱ₂ x - 1 - δ * (w₂ x + avg ε p w₁ x)| ≤ 3 * W ^ 2 * δ ^ 2) ∧
      ∀ x, condMean ε q ν x = condMean ε p p x + (δ * ε.1 / (1 + δ * avg ε p w₂ x)) • gradient (avg ε p w₂) x := by
  have hε := ε.2
  have hW : 0 ≤ W := (abs_nonneg _).trans (h₁.2.1 0)
  have g₁ := h₁.avg (ε := ε) hG
  have g₂ := h₂.avg (ε := ε) hG
  set Z := 1 + δ ^ 2 * ∫ x, w₁ x * avg ε p w₂ x ∂p.meas with hZdef
  have mass {u v : V → ℝ} (hu : IsBump p W u) (hv : IsBump p W v) : ∫ x, (1 + δ * u x) * (1 + δ * v x) ∂p.meas = 1 + δ ^ 2 * ∫ x, u x * v x ∂p.meas := by
    have i3 : Integrable (fun x => u x * v x) p.meas := hu.memLp.integrable_mul hv.memLp
    have e : ∀ x, (1 + δ * u x) * (1 + δ * v x) = (1 + δ * (u x + v x)) + δ ^ 2 * (u x * v x) := fun x => by ring
    simp only [e]
    have i1 : Integrable (fun x => 1 + δ * (u x + v x)) p.meas := (integrable_const _).add ((hu.integrable.add hv.integrable).const_mul δ)
    rw [integral_add i1 (i3.const_mul _),
      integral_add (integrable_const _) ((hu.integrable.fun_add hv.integrable).const_mul δ), integral_const_mul, integral_const_mul,
      integral_add hu.integrable hv.integrable, hu.2.2, hv.2.2]
    simp
  have hZ : |Z - 1| ≤ δ ^ 2 * W ^ 2 := by
    rw [hZdef, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg δ)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := W ^ 2) (ae_of_all _ fun x => ?_)).trans (by simp)
    rw [norm_mul, sq]; exact mul_le_mul (h₁.2.1 x) (g₂.2.1 x) (norm_nonneg _) hW
  have D₁ := fun x => density_expansion hδ (h₁.2.1 x) (g₂.2.1 x) hZ
  have D₂ := fun x => density_expansion hδ (h₂.2.1 x) (g₁.2.1 x) hZ
  have z1 := (D₁ 0).1
  have z2 := (D₁ 0).2.1
  have z0 : 0 < Z := by linarith
  have bd : ∀ {t : ℝ}, |t| ≤ W → 7 / 8 ≤ 1 + δ * t ∧ 1 + δ * t ≤ 9 / 8 := fun {t} ht => by
    have : |δ * t| ≤ 1 / 8 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans hδ
    have := abs_le.1 this
    constructor <;> linarith
  have ha : IsWeight (1 / 2) 2 fun x => (1 + δ * w₁ x) / Z := by
    refine ⟨by norm_num, (continuous_const.add (continuous_const.mul h₁.1)).div_const _, fun x => ⟨?_, ?_⟩⟩
    · rw [le_div_iff₀ z0]; linarith [(bd (h₁.2.1 x)).1]
    · rw [div_le_iff₀ z0]; linarith [(bd (h₁.2.1 x)).2]
  have hc : IsWeight (1 / 2) 2 fun x => 1 + δ * w₂ x :=
    ⟨by norm_num, continuous_const.add (continuous_const.mul h₂.1), fun x => ⟨by linarith [(bd (h₂.2.1 x)).1], by linarith [(bd (h₂.2.1 x)).2]⟩⟩
  have avg_lin {u : V → ℝ} (hu : IsBump p W u) (x : V) : avg ε p (fun y => 1 + δ * u y) x = 1 + δ * avg ε p u x := by
    have i := integrable_kern_mul (ε := ε) hG hu.memLp x
    have e : ∀ y, kern ε p x y * (1 + δ * u y) = kern ε p x y + δ * (kern ε p x y * u y) := fun y => by ring
    simp only [avg, e]
    rw [integral_add (integrable_kern ε p x) (i.const_mul δ), integral_kern, integral_const_mul]
  have e₂ : avg ε p (fun y => 1 + δ * w₂ y) = fun x => 1 + δ * avg ε p w₂ x := funext (avg_lin h₂)
  have e₁ : avg ε p (fun y => (1 + δ * w₁ y) / Z) = fun x => (1 + δ * avg ε p w₁ x) / Z := funext fun x => by
    rw [← avg_lin h₁ x]; simp only [avg, ← mul_div_assoc, integral_div]
  have k₁ : IsWeight (1 / 2) 2 fun x => (1 + δ * w₁ x) * (1 + δ * avg ε p w₂ x) / Z :=
    ⟨by norm_num, ((continuous_const.add (continuous_const.mul h₁.1)).mul (continuous_const.add (continuous_const.mul g₂.1))).div_const _,
      fun x => ⟨(D₁ x).2.2.1, (D₁ x).2.2.2.1⟩⟩
  have k₂ : IsWeight (1 / 2) 2 fun x => (1 + δ * w₂ x) * (1 + δ * avg ε p w₁ x) / Z :=
    ⟨by norm_num, ((continuous_const.add (continuous_const.mul h₂.1)).mul (continuous_const.add (continuous_const.mul g₁.1))).div_const _,
      fun x => ⟨(D₂ x).2.2.1, (D₂ x).2.2.2.1⟩⟩
  obtain ⟨q, hq⟩ := exists_law k₁ (by rw [integral_div, mass h₁ g₂, ← hZdef, div_self z0.ne'])
  obtain ⟨ν, hν⟩ := exists_law k₂ (by rw [integral_div, mass h₂ g₁, ← h₁.integral_mul_avg h₂, ← hZdef, div_self z0.ne'])
  refine ⟨q, ν, _, _, k₁, k₂, hq, hν, fun x => (D₁ x).2.2.2.2, fun x => (D₂ x).2.2.2.2, fun x => ?_⟩
  rw [condMean_weighted hG ha hc (hq.trans ?_) (hν.trans ?_) x, e₂]
  · have hd : DifferentiableAt ℝ (avg ε p w₂) x := (contDiff_avg hG h₂.memLp).differentiable (by simp) x
    have : gradient (fun x => 1 + δ * avg ε p w₂ x) x = δ • gradient (avg ε p w₂) x := by
      rw [gradient, gradient, fderiv_const_add, fderiv_const_mul hd, map_smul]
    simp only [this, smul_smul]
    congr 2; ring
  · rw [e₂]; congr with x; congr 1; ring
  · rw [e₁]; congr with x; congr 1; ring

end SGF.Lin
