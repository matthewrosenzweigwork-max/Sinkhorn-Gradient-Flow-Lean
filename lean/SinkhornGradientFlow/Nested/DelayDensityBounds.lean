module
public import SinkhornGradientFlow.Nested.DelayPerturbation

/-! # The bounds and the curvature of the density of the text in Section 4.4, l. 4792–4808; steps of N110 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {ε : Coeff} {ρ a b n : ℝ}

section trig
/-- `1 + A cos(Nx) + B cos(Mx)` -/
def trig (A N B M x : ℝ) : ℝ := 1 + A * Real.cos (N * x) + B * Real.cos (M * x)
variable {A N B M : ℝ}

theorem delayFactor_eq_trig (a b n : ℝ) : delayFactor a b n = trig a n b 1 := by funext x; simp [delayFactor, trig]

theorem lineAverage_eq_trig (h1 : ρ ^ 2 ≤ 1) (a b n : ℝ) : lineAverage ρ (delayFactor a b n) =
    trig (a * Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2))) (ρ * n) (b * Real.exp (-((1 - ρ ^ 2) / 2))) ρ := by
  funext x; rw [lineAverage_delayFactor h1, trig]

theorem trig_sub_one (x : ℝ) : |trig A N B M x - 1| ≤ |A| + |B| := by
  rw [show trig A N B M x - 1 = A * Real.cos (N * x) + B * Real.cos (M * x) by unfold trig; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem continuous_trig : Continuous (trig A N B M) := by unfold trig; fun_prop

theorem trig_neg (x : ℝ) : trig A N B M (-x) = trig A N B M x := by simp [trig]

theorem analyticAt_trig (x : ℝ) : AnalyticAt ℝ (trig A N B M) x := by
  have h2 : ∀ t : ℝ, AnalyticAt ℝ (fun x : ℝ => Real.cos (t * x)) x := fun t =>
    Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)
  exact (analyticAt_const.add (analyticAt_const.mul (h2 N))).add (analyticAt_const.mul (h2 M))

theorem hasDerivAt_trig (x : ℝ) :
    HasDerivAt (trig A N B M) (-(A * N * Real.sin (N * x)) - B * M * Real.sin (M * x)) x := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.cos (t * x)) (-Real.sin (t * x) * (t * 1)) x := fun t =>
    ((hasDerivAt_id x).const_mul t).cos
  exact ((((h1 N).const_mul A).const_add 1).add ((h1 M).const_mul B)).congr_deriv (by ring)

theorem hasDerivAt_trig' (x : ℝ) : HasDerivAt (fun x => -(A * N * Real.sin (N * x)) - B * M * Real.sin (M * x))
    (-(A * N ^ 2 * Real.cos (N * x)) - B * M ^ 2 * Real.cos (M * x)) x := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.sin (t * x)) (Real.cos (t * x) * (t * 1)) x := fun t =>
    ((hasDerivAt_id x).const_mul t).sin
  exact (((h1 N).const_mul (A * N)).neg.sub ((h1 M).const_mul (B * M))).congr_deriv (by ring)

/-- the second derivative of `log h`, l. 4796 -/
theorem trig_log_curvature {D : ℝ} (hD : D ≤ 1 / 20) (h0 : ∀ x, 9 / 10 ≤ trig A N B M x)
    (hd1 : |A * N| + |B * M| ≤ 2 * D) (hd2 : |A * N ^ 2| + |B * M ^ 2| ≤ 2 * D) (x : ℝ) :
    |((-(A * N ^ 2 * Real.cos (N * x)) - B * M ^ 2 * Real.cos (M * x)) * trig A N B M x -
      (-(A * N * Real.sin (N * x)) - B * M * Real.sin (M * x)) * (-(A * N * Real.sin (N * x)) - B * M * Real.sin (M * x))) /
        trig A N B M x ^ 2| ≤ 3 * D := by
  have hD0 : 0 ≤ D := by linarith [abs_nonneg (A * N), abs_nonneg (B * M)]
  have key : ∀ P Q s t : ℝ, |s| ≤ 1 → |t| ≤ 1 → |P| + |Q| ≤ 2 * D → |-(P * s) - Q * t| ≤ 2 * D := fun P Q s t hs ht h => by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
    linarith [mul_le_of_le_one_right (abs_nonneg P) hs, mul_le_of_le_one_right (abs_nonneg Q) ht]
  have k1 := key _ _ _ _ (Real.abs_sin_le_one (N * x)) (Real.abs_sin_le_one (M * x)) hd1
  have k2 := key _ _ _ _ (Real.abs_cos_le_one (N * x)) (Real.abs_cos_le_one (M * x)) hd2
  set h1 := -(A * N * Real.sin (N * x)) - B * M * Real.sin (M * x)
  set h2 := -(A * N ^ 2 * Real.cos (N * x)) - B * M ^ 2 * Real.cos (M * x)
  set w := trig A N B M x
  have hw := h0 x
  have hw0 : 0 < w := by linarith
  rw [abs_div, abs_of_pos (by positivity : 0 < w ^ 2), div_le_iff₀ (by positivity)]
  have a1 : |h2 * w - h1 * h1| ≤ 2 * D * w + (2 * D) ^ 2 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hw0]; gcongr
    · rw [abs_mul, sq]; gcongr
  refine a1.trans ?_
  have a2 : (2 * D) ^ 2 ≤ D / 5 := by nlinarith
  have a3 : 2 * D * w ≤ 2 * D * w ^ 2 / (9 / 10) := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [mul_nonneg hD0 hw0.le]
  have a4 : D / 5 ≤ D * w ^ 2 * (1 / 4) := by nlinarith [mul_nonneg hD0 (by nlinarith : 0 ≤ w ^ 2 - 81 / 100)]
  nlinarith [mul_nonneg hD0 (sq_nonneg w)]
end trig

section main
/-- the two factors and the density `F_b`, l. 4792 and l. 4808 -/
theorem delayProduct_bounds (h1 : ρ ^ 2 ≤ 1) (ha : 0 < a) (ha' : a ≤ 1 / 20) (hb : |b| ≤ 1 / 20) (n : ℝ) :
    (∀ x, 9 / 10 ≤ delayFactor a b n x ∧ delayFactor a b n x ≤ 11 / 10) ∧
    (∀ x, 9 / 10 ≤ lineAverage ρ (delayFactor a b n) x ∧ lineAverage ρ (delayFactor a b n) x ≤ 11 / 10) ∧
    81 / 100 ≤ ∫ y, delayFactor a b n y * lineAverage ρ (delayFactor a b n) y ∂gaussianReal 0 1 ∧
    Continuous (delayProduct ρ a b n) ∧
    ∀ x, 1 / 2 ≤ delayProduct ρ a b n x ∧ delayProduct ρ a b n x ≤ 2 ∧
      |delayProduct ρ a b n x - delayFactor a b n x| ≤ 5 * (a * Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) + |b|) ∧
      |lineAverage ρ (delayProduct ρ a b n) x - 1| ≤ 6 * (a * Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) + |b|) := by
  set e := Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hel : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg n)])
  set e1 := Real.exp (-((1 - ρ ^ 2) / 2)) with he1
  have he10 : 0 < e1 := Real.exp_pos _
  have he1l : e1 ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set u := delayFactor a b n with hu
  set w := lineAverage ρ u with hw
  set η := a * e + |b| with hη
  have hae : a * e ≤ a := mul_le_of_le_one_right ha.le hel
  have hη0 : 0 ≤ η := by positivity
  have cu : Continuous u := by rw [hu, delayFactor_eq_trig]; exact continuous_trig
  have cw : Continuous w := by rw [hw, hu, lineAverage_eq_trig h1]; exact continuous_trig
  have u1 : ∀ x, |u x - 1| ≤ a + |b| := fun x => by
    rw [hu, delayFactor_eq_trig]; refine (trig_sub_one x).trans_eq ?_; rw [abs_of_pos ha]
  have w1 : ∀ x, |w x - 1| ≤ η := fun x => by
    rw [hw, hu, lineAverage_eq_trig h1]; refine (trig_sub_one x).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos he0, abs_of_pos he10, hη]
    linarith [mul_le_of_le_one_right (abs_nonneg b) he1l]
  have u2 : ∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10 := fun x => by have := abs_le.1 (u1 x); constructor <;> linarith
  have w2 : ∀ x, 9 / 10 ≤ w x ∧ w x ≤ 11 / 10 := fun x => by have := abs_le.1 (w1 x); constructor <;> linarith
  have iB : ∀ g : ℝ → ℝ, Continuous g → (∀ x, |g x| ≤ 10) → ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], Integrable g μ := fun g hg h μ _ =>
    (integrable_const (10 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ h)
  have uw : ∀ x, 81 / 100 ≤ u x * w x ∧ u x * w x ≤ 121 / 100 := fun x => by
    obtain ⟨a1, a2⟩ := u2 x; obtain ⟨b1, b2⟩ := w2 x
    constructor <;> nlinarith
  have iuw := iB (fun x => u x * w x) (cu.mul cw) (fun x => by rw [abs_of_nonneg (by linarith [(uw x).1])]; linarith [(uw x).2]) (gaussianReal 0 1)
  set S := ∫ y, u y * w y ∂gaussianReal 0 1 with hS
  have S1 : 81 / 100 ≤ S := by
    calc (81 / 100 : ℝ) = ∫ _, (81 / 100 : ℝ) ∂gaussianReal 0 1 := by simp
      _ ≤ S := integral_mono (integrable_const _) iuw fun x => (uw x).1
  have hS0 : 0 < S := by linarith
  have hexp : Real.exp (-(n ^ 2 / 2)) ≤ e := Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sq_nonneg n) (sq_nonneg ρ)])
  have S2 : |S - 1| ≤ 21 / 10 * η := by
    have iu : Integrable (fun x => u x) (gaussianReal 0 1) := iB _ cu (fun x => by rw [abs_of_nonneg (by linarith [(u2 x).1])]; linarith [(u2 x).2]) _
    have j1 : Integrable (fun x => u x * (w x - 1)) (gaussianReal 0 1) := (iuw.sub iu).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)
    have e2 : ∫ x, u x ∂gaussianReal 0 1 = 1 + a * Real.exp (-(n ^ 2 / 2)) + b * Real.exp (-(1 / 2)) := by
      have i1 := integrable_cos_mul (gaussianReal 0 1) n
      have i2 := integrable_cos_mul (gaussianReal 0 1) 1
      have i3 : Integrable (fun y => 1 + a * Real.cos (n * y)) (gaussianReal 0 1) := (integrable_const _).add (i1.const_mul a)
      have k1 := integral_cos_standardReal n
      have k2 := integral_cos_standardReal 1
      simp only [one_mul, one_pow] at i2 k2
      simp only [hu, delayFactor]
      rw [integral_add i3 (i2.const_mul b), integral_add (integrable_const _) (i1.const_mul a), integral_const_mul, integral_const_mul, k1, k2]
      simp
    have e3 : S - 1 = ∫ x, u x * (w x - 1) ∂gaussianReal 0 1 + (a * Real.exp (-(n ^ 2 / 2)) + b * Real.exp (-(1 / 2))) := by
      have : S = ∫ x, u x * (w x - 1) ∂gaussianReal 0 1 + ∫ x, u x ∂gaussianReal 0 1 := by
        rw [← integral_add j1 iu]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
      rw [this, e2]; ring
    have e4 : |∫ x, u x * (w x - 1) ∂gaussianReal 0 1| ≤ 11 / 10 * η := by
      refine abs_integral_le_of_forall fun x => ?_
      rw [abs_mul, abs_of_nonneg (by linarith [(u2 x).1])]
      exact mul_le_mul (u2 x).2 (w1 x) (abs_nonneg _) (by norm_num)
    have e5 : |a * Real.exp (-(n ^ 2 / 2)) + b * Real.exp (-(1 / 2))| ≤ η := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (by positivity)]; gcongr
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (abs_nonneg b) (Real.exp_le_one_iff.2 (by norm_num))
    rw [e3]
    exact (abs_add_le _ _).trans (by linarith)
  have hF : ∀ x, delayProduct ρ a b n x = u x * w x / S := fun x => rfl
  have F1 : ∀ x, |delayProduct ρ a b n x - u x| ≤ 5 * η := fun x => by
    have t1 : |w x - S| ≤ 31 / 10 * η := by
      rw [show w x - S = (w x - 1) - (S - 1) by ring]
      exact (abs_sub _ _).trans (by linarith [w1 x])
    rw [hF, show u x * w x / S - u x = u x * (w x - S) / S by field_simp, abs_div, abs_of_pos hS0, div_le_iff₀ hS0, abs_mul,
      abs_of_nonneg (by linarith [(u2 x).1])]
    calc _ ≤ 11 / 10 * (31 / 10 * η) := mul_le_mul (u2 x).2 t1 (abs_nonneg _) (by norm_num)
      _ ≤ 5 * η * (81 / 100) := by nlinarith
      _ ≤ _ := by gcongr
  have F2 : ∀ x, 1 / 2 ≤ delayProduct ρ a b n x ∧ delayProduct ρ a b n x ≤ 2 := fun x => by
    have S3 : S ≤ 121 / 100 := by
      calc S ≤ ∫ _, (121 / 100 : ℝ) ∂gaussianReal 0 1 := integral_mono iuw (integrable_const _) fun x => (uw x).2
        _ = _ := by simp
    rw [hF, le_div_iff₀ hS0, div_le_iff₀ hS0]
    constructor <;> linarith [(uw x).1, (uw x).2]
  have cF : Continuous (delayProduct ρ a b n) := by
    rw [show delayProduct ρ a b n = fun x => u x * w x / S from funext hF]; fun_prop
  refine ⟨u2, w2, S1, cF, fun x => ⟨(F2 x).1, (F2 x).2, F1 x, ?_⟩⟩
  have iF : Integrable (delayProduct ρ a b n) (gaussianReal (ρ * x) (1 - ρ ^ 2).toNNReal) :=
    iB _ cF (fun x => by rw [abs_of_nonneg (by linarith [(F2 x).1])]; linarith [(F2 x).2]) _
  have iu : Integrable (fun x => u x) (gaussianReal (ρ * x) (1 - ρ ^ 2).toNNReal) :=
    iB _ cu (fun x => by rw [abs_of_nonneg (by linarith [(u2 x).1])]; linarith [(u2 x).2]) _
  have e6 : lineAverage ρ (delayProduct ρ a b n) x - 1 =
      ∫ y, (delayProduct ρ a b n y - u y) ∂gaussianReal (ρ * x) (1 - ρ ^ 2).toNNReal + (w x - 1) := by
    rw [integral_sub iF iu, hw]; unfold lineAverage; ring
  rw [e6]
  refine (abs_add_le _ _).trans ?_
  have e7 : |∫ y, (delayProduct ρ a b n y - u y) ∂gaussianReal (ρ * x) (1 - ρ ^ 2).toNNReal| ≤ 5 * η :=
    abs_integral_le_of_forall F1
  linarith [w1 x]

/-- the potential of `F_b γ` -/
def delayPotential (ρ a b n x : ℝ) : ℝ := x ^ 2 / 2 + Real.log (√(2 * Real.pi)) - Real.log (delayProduct ρ a b n x)

theorem delayProduct_neg (h1 : ρ ^ 2 ≤ 1) (a b n x : ℝ) : delayProduct ρ a b n (-x) = delayProduct ρ a b n x := by
  unfold delayProduct
  rw [lineAverage_eq_trig h1, delayFactor_eq_trig, trig_neg, trig_neg]

theorem exp_neg_delayPotential {x : ℝ} (h0 : 0 < delayProduct ρ a b n x) :
    Real.exp (-delayPotential ρ a b n x) = gaussianPDFReal 0 1 x * delayProduct ρ a b n x := by
  have h1 : 0 < √(2 * Real.pi) := by positivity
  have e : -delayPotential ρ a b n x = -(x ^ 2 / 2) + (-Real.log (√(2 * Real.pi)) + Real.log (delayProduct ρ a b n x)) := by
    unfold delayPotential; ring
  rw [e, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log h0, Real.exp_log h1, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
  ring

theorem analyticOnNhd_delayPotential (h1 : ρ ^ 2 ≤ 1) (ha : 0 < a) (ha' : a ≤ 1 / 20) (hb : |b| ≤ 1 / 20) (n : ℝ) :
    AnalyticOnNhd ℝ (delayProduct ρ a b n) univ ∧ AnalyticOnNhd ℝ (delayPotential ρ a b n) univ := by
  have hB := (delayProduct_bounds h1 ha ha' hb n).2.2.2.2
  have h : AnalyticOnNhd ℝ (delayProduct ρ a b n) univ := fun x _ => by
    unfold delayProduct
    rw [lineAverage_eq_trig h1, delayFactor_eq_trig]
    exact ((analyticAt_trig x).mul (analyticAt_trig x)).div_const
  refine ⟨h, fun x hx => ?_⟩
  exact (((analyticAt_id.pow 2).div_const).add analyticAt_const).sub ((h x hx).log (by linarith [(hB x).1]))

/-- the curvature, l. 4794-4803 -/
theorem abs_delayPotential_curvature (h0 : 0 < ρ) (h1 : ρ < 1) (ha : 0 < a) (hb : |b| ≤ 1 / 20) (hn : 1 ≤ n) {A : ℝ} (hA : A ≤ 1 / 20)
    (ha2 : a * n ^ 2 ≤ A) (hb2 : |b| ≤ A) (x : ℝ) : |iteratedDeriv 2 (delayPotential ρ a b n) x - 1| ≤ 6 * A := by
  have hρ : ρ ^ 2 ≤ 1 := by nlinarith
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have hn3 : n ≤ n ^ 2 := by nlinarith
  have haA : a ≤ A := le_trans (le_mul_of_one_le_right ha.le hn2) ha2
  have hanA : a * n ≤ A := le_trans (by gcongr) ha2
  obtain ⟨u2, w2, S1, -, hB⟩ := delayProduct_bounds hρ ha (haA.trans hA) hb n
  set e := Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hel : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hρ) (sq_nonneg n)])
  set e1 := Real.exp (-((1 - ρ ^ 2) / 2)) with he1
  have he10 : 0 < e1 := Real.exp_pos _
  have he1l : e1 ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set S := ∫ y, delayFactor a b n y * lineAverage ρ (delayFactor a b n) y ∂gaussianReal 0 1 with hS
  have hS0 : 0 < S := by linarith
  rw [delayFactor_eq_trig] at u2
  rw [lineAverage_eq_trig hρ] at w2
  have hU : delayPotential ρ a b n = fun x => (x ^ 2 / 2 + Real.log (√(2 * Real.pi)) + Real.log S) -
      Real.log (trig a n b 1 x) - Real.log (trig (a * e) (ρ * n) (b * e1) ρ x) := by
    funext x
    have k1 : 0 < trig a n b 1 x := by linarith [(u2 x).1]
    have k2 : 0 < trig (a * e) (ρ * n) (b * e1) ρ x := by linarith [(w2 x).1]
    have : delayProduct ρ a b n x = trig a n b 1 x * trig (a * e) (ρ * n) (b * e1) ρ x / S := by
      unfold delayProduct; rw [← hS, lineAverage_eq_trig hρ, delayFactor_eq_trig]
    rw [delayPotential, this, Real.log_div (by positivity) hS0.ne', Real.log_mul k1.ne' k2.ne']; ring
  have hu0 : ∀ x, trig a n b 1 x ≠ 0 := fun x => by linarith [(u2 x).1]
  have hw0 : ∀ x, trig (a * e) (ρ * n) (b * e1) ρ x ≠ 0 := fun x => by linarith [(w2 x).1]
  have d1 (x : ℝ) : HasDerivAt (delayPotential ρ a b n) (x - (-(a * n * Real.sin (n * x)) - b * 1 * Real.sin (1 * x)) / trig a n b 1 x -
      (-(a * e * (ρ * n) * Real.sin (ρ * n * x)) - b * e1 * ρ * Real.sin (ρ * x)) / trig (a * e) (ρ * n) (b * e1) ρ x) x := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by simpa using ((hasDerivAt_id x).pow 2).div_const 2
    rw [hU]
    exact (((h2.add_const _).add_const _).sub ((hasDerivAt_trig x).log (hu0 x))).sub ((hasDerivAt_trig x).log (hw0 x))
  have H := (((hasDerivAt_id x).sub ((hasDerivAt_trig' (A := a) (N := n) (B := b) (M := 1) x).div (hasDerivAt_trig x) (hu0 x))).sub
      ((hasDerivAt_trig' (A := a * e) (N := ρ * n) (B := b * e1) (M := ρ) x).div (hasDerivAt_trig x) (hw0 x))).deriv
  have c1 := trig_log_curvature hA (fun x => (u2 x).1) (by rw [abs_of_pos (by positivity), mul_one]; linarith)
    (by rw [abs_of_pos (by positivity), one_pow, mul_one]; linarith) x
  have m1 : |b * e1 * ρ| ≤ |b| := by
    rw [abs_mul, abs_mul, abs_of_pos he10, abs_of_pos h0, mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg b) (mul_le_one₀ he1l h0.le h1.le)
  have m2 : |b * e1 * ρ ^ 2| ≤ |b| := by
    rw [abs_mul, abs_mul, abs_of_pos he10, abs_of_nonneg (sq_nonneg ρ), mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg b) (mul_le_one₀ he1l (sq_nonneg ρ) hρ)
  have m3 : |a * e * (ρ * n)| ≤ A := by
    rw [abs_of_pos (by positivity)]
    calc _ = a * n * (e * ρ) := by ring
      _ ≤ a * n * 1 := by gcongr; exact mul_le_one₀ hel h0.le h1.le
      _ ≤ A := by linarith
  have m4 : |a * e * (ρ * n) ^ 2| ≤ A := by
    rw [abs_of_pos (by positivity)]
    calc _ = a * n ^ 2 * (e * ρ ^ 2) := by ring
      _ ≤ a * n ^ 2 * 1 := by gcongr; exact mul_le_one₀ hel (sq_nonneg ρ) hρ
      _ ≤ A := by linarith
  have c2 := trig_log_curvature hA (fun x => (w2 x).1) (by linarith) (by linarith) x
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun x => (d1 x).deriv]
  refine (congrArg (fun t : ℝ => |t - 1|) H).trans_le ?_
  have t1 := abs_le.1 c1
  have t2 := abs_le.1 c2
  rw [abs_le]
  constructor
  · linarith [t1.2, t2.2]
  · linarith [t1.1, t2.1]
end main

end SGF
