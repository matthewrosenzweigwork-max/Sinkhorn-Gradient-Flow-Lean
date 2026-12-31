module
public import SinkhornGradientFlow.Interval.StepError
import Mathlib.Tactic

/-! # The exact formula and the global bound for the error of one heat step

For (sc:kernel), manuscript lines 11031-11094. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF
namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) {ψ η : ℝ → ℝ} {M : ℝ} (hψ : IsTestFn ψ η M)
include h

/-- for short steps the averages of functions of polynomial growth exist -/
theorem exists_integrable_step : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Ioc 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, ∀ q : ℝ → ℝ, Continuous q →
    (∃ K : ℝ, 0 ≤ K ∧ ∀ y, |q y| ≤ K * (1 + |y|) ^ 6) →
      Integrable (fun ξ => q (z + √s * ξ) * gaussAvg (heatWeight W) t (z + √s * ξ)) (gaussianReal 0 1) := by
  obtain ⟨A, c, δ, hA, hc, hδ, hδ1, H⟩ := h.exists_dom
  refine ⟨δ, hδ, hδ1, fun s hs t ht z q hq hK => ?_⟩
  obtain ⟨K, hK0, hK⟩ := hK
  have hu := h.continuous_u ht
  refine (integrable_stepG.const_mul (K * (1 + |z|) ^ 6 * (A * Real.exp (c * s * (1 + |z|) ^ 2) * gaussAvg (heatWeight W) t z))).mono'
    (by fun_prop) (.of_forall fun ξ => ?_)
  refine (H s hs t ht z).1 (K * (1 + |z|) ^ 6) (fun ξ => q (z + √s * ξ)) (by positivity) (fun ξ => (hK _).trans ?_) ξ
  rw [mul_assoc, ← mul_pow]
  have h1 := one_add_abs_add_le z ξ (abs_sqrt_mul_le (hs.2.trans hδ1) ξ)
  have h2 := abs_add_le z (√s * ξ)
  gcongr
  linarith

include hψ

/-- **the exact error of one step** -/
theorem exists_step_identity : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Ioc 0 δ, ∀ t : ℝ, 0 ≤ t → t + s ≤ 1 → ∀ z : ℝ,
    testF W ψ η (t + s) z - gaussAvg (fun y => Real.exp (s * weightV W t y) * testF W ψ η t y) s z =
      s * stepErr W ψ η s t z := by
  obtain ⟨δ, hδ, hδ1, I⟩ := h.exists_integrable_step
  obtain ⟨K, hK0, hK⟩ := exists_weightB_le h.convex.pos h.C_nonneg
  obtain ⟨K₂, h2, H2⟩ := h.exists_testD_le hψ
  have hm : 0 ≤ 1 / m := by have := h.convex.pos; positivity
  have hM := hψ.nonneg
  refine ⟨δ, hδ, hδ1, fun s hs t ht hts z => ?_⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht, by linarith [hs.1]⟩
  have hr : 0 < √s := Real.sqrt_pos.2 hs.1
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs.1.le
  have cu := h.continuous_u ht'
  have cb := h.continuous_weightB' ht'
  have cV := h.continuous_weightV' ht'
  have cP := h.continuous_heatMean_test hψ ht'
  have cD := h.continuous_testD hψ ht'
  have one_le (y : ℝ) : (1 : ℝ) ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hPM (y : ℝ) : |heatMean W t y ψ| ≤ M := by
    have b1 := h.heatMean_mono ht'.2 y hψ.poly (PolyGrowth.const M) fun y => (abs_le.1 (hψ.le y)).2
    have b2 := h.heatMean_mono ht'.2 y (PolyGrowth.const (-M)) hψ.poly fun y => (abs_le.1 (hψ.le y)).1
    rw [h.heatMean_const ht'.2] at b1 b2
    exact abs_le.2 ⟨b2, b1⟩
  have pw1 (y : ℝ) : 1 + |y| ≤ (1 + |y|) ^ 6 := le_self_pow₀ (one_le y) (by norm_num)
  have i4 : Integrable (fun ξ => gaussAvg (heatWeight W) t (z + √s * ξ)) (gaussianReal 0 1) := by
    simpa using I s hs t ht' z (fun _ => 1) (by fun_prop) ⟨1, by norm_num, fun y => by
      simpa using one_le_pow₀ (one_le y)⟩
  have i2 := I s hs t ht' z (fun y => heatMean W t y ψ) cP ⟨M, hM, fun y =>
    (hPM y).trans (le_mul_of_one_le_right hM (one_le_pow₀ (one_le y)))⟩
  have i3 := I s hs t ht' z (weightB W t) cb ⟨K, hK0, fun y => (hK W h t ht' y).trans (by gcongr; exact pw1 y)⟩
  have i1 := I s hs t ht' z (fun y => weightB W t y * heatMean W t y ψ) (cb.mul cP) ⟨K * M, by positivity, fun y => by
    rw [abs_mul]
    calc _ ≤ K * (1 + |y|) * M := mul_le_mul (hK W h t ht' y) (hPM y) (abs_nonneg _) (by positivity)
      _ = K * M * (1 + |y|) := by ring
      _ ≤ _ := by gcongr; exact pw1 y⟩
  have i5 := I s hs t ht' z (testD W ψ η t) cD ⟨K₂, h2, fun y => (H2 t ht' y).trans (by gcongr; exact pw1 y)⟩
  have i6 := I s hs t ht' z (fun y => Real.exp (s * weightV W t y) * testD W ψ η t y) (by fun_prop)
    ⟨Real.exp (1 / m) * K₂, by positivity, fun y => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
      have : s * weightV W t y ≤ 1 / m := by
        rcases le_total (weightV W t y) 0 with h0 | h0
        · exact (mul_nonpos_of_nonneg_of_nonpos hs.1.le h0).trans hm
        · exact (mul_le_of_le_one_left h0 (hs.2.trans hδ1)).trans (h.weightV_le ht' y)
      gcongr
      exact (H2 t ht' y).trans (by gcongr; exact pw1 y)⟩
  set b0 := weightB W t z with hb0
  set P0 := heatMean W t z ψ with hP0
  let u : ℝ → ℝ := fun ξ => gaussAvg (heatWeight W) t (z + √s * ξ)
  let b : ℝ → ℝ := fun ξ => weightB W t (z + √s * ξ)
  let P : ℝ → ℝ := fun ξ => heatMean W t (z + √s * ξ) ψ
  let D : ℝ → ℝ := fun ξ => testD W ψ η t (z + √s * ξ)
  let E : ℝ → ℝ := fun ξ => Real.exp (s * weightV W t (z + √s * ξ))
  set I4 := ∫ ξ, u ξ ∂gaussianReal 0 1 with hI4
  set I2 := ∫ ξ, P ξ * u ξ ∂gaussianReal 0 1 with hI2
  set I3 := ∫ ξ, b ξ * u ξ ∂gaussianReal 0 1 with hI3
  set I1 := ∫ ξ, b ξ * P ξ * u ξ ∂gaussianReal 0 1 with hI1
  set I5 := ∫ ξ, D ξ * u ξ ∂gaussianReal 0 1 with hI5
  set I6 := ∫ ξ, E ξ * D ξ * u ξ ∂gaussianReal 0 1 with hI6
  -- the semigroup
  have g0 := h.kappa_pos
  have g1 := h.kappa_lt
  have s4 : gaussAvg (heatWeight W) (t + s) z = I4 := (h.heatGrowth_weight.gaussAvg_gaussAvg g0 g1 ht hs.1.le hts z).symm
  have s3 : gaussAvg (fun y => (y - deriv W y) * heatWeight W y) (t + s) z = I3 := by
    rw [← (h.heatGrowth h.polyGrowth_b0).gaussAvg_gaussAvg g0 g1 ht hs.1.le hts z]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [b, u]
    rw [h.weightB_eq ht'.2, mul_comm (heatMean W t _ _), h.mul_heatMean ht'.2]
  have s2 : gaussAvg (fun y => ψ y * heatWeight W y) (t + s) z = I2 := by
    rw [← (h.heatGrowth hψ.poly).gaussAvg_gaussAvg g0 g1 ht hs.1.le hts z]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [P, u]
    rw [mul_comm (heatMean W t _ _), h.mul_heatMean ht'.2]
  have s5 : gaussAvg (fun y => (η y + ψ y * (y - deriv W y)) * heatWeight W y) (t + s) z = I5 + I1 := by
    rw [← (h.heatGrowth (h.poly_test hψ)).gaussAvg_gaussAvg g0 g1 ht hs.1.le hts z, hI5, hI1, ← integral_add i5 i1]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [D, b, P, u]
    rw [← h.mul_heatMean ht'.2, testD]; ring
  have hI40 : I4 ≠ 0 := by rw [← s4]; exact (h.u_pos hts z).ne'
  have e0 : testF W ψ η (t + s) z = I5 + I1 - I3 / I4 * I2 := by
    rw [h.testF_eq hψ hts, s5, s2, h.weightB_eq hts, heatMean, s3, s4]
  have e6 : gaussAvg (fun y => Real.exp (s * weightV W t y) * testF W ψ η t y) s z = I6 := by
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [E, D, u, testF]; ring
  -- the averages
  have a0 : stepAvg W s t z (fun _ => 1) = I4 := by simp only [stepAvg, one_mul]; rfl
  have a1 : stepAvg W s t z (fun ξ => stepB W s t z ξ * stepP W ψ s t z ξ) = s⁻¹ * (I1 - b0 * I2 - P0 * I3 + b0 * P0 * I4) := by
    have j1 : Integrable (fun ξ => b ξ * P ξ * u ξ - b0 * (P ξ * u ξ)) (gaussianReal 0 1) := i1.sub (i2.const_mul b0)
    have j2 : Integrable (fun ξ => b ξ * P ξ * u ξ - b0 * (P ξ * u ξ) - P0 * (b ξ * u ξ)) (gaussianReal 0 1) := j1.sub (i3.const_mul P0)
    have j3 : ∫ ξ, (b ξ * P ξ * u ξ - b0 * (P ξ * u ξ) - P0 * (b ξ * u ξ) + b0 * P0 * u ξ) ∂gaussianReal 0 1 =
        I1 - b0 * I2 - P0 * I3 + b0 * P0 * I4 := by
      rw [integral_add j2 (i4.const_mul _), integral_sub j1 (i3.const_mul P0), integral_sub i1 (i2.const_mul b0),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [← j3, ← integral_const_mul, stepAvg]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [stepB, stepP, b, P, u]
    rw [← hb0, ← hP0, div_mul_div_comm, ← sq, hsq]
    ring
  have a2 : stepAvg W s t z (stepB W s t z) = (I3 - b0 * I4) / √s := by
    rw [hI3, hI4, ← integral_const_mul, ← integral_sub i3 (i4.const_mul b0), ← integral_div, stepAvg]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [stepB, b, u]; ring
  have a3 : stepAvg W s t z (stepP W ψ s t z) = (I2 - P0 * I4) / √s := by
    rw [hI2, hI4, ← integral_const_mul, ← integral_sub i2 (i4.const_mul P0), ← integral_div, stepAvg]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [stepP, P, u]; ring
  have a4 : stepAvg W s t z (stepV W ψ η s t z) = (I6 - I5) / s := by
    rw [hI6, hI5, ← integral_sub i6 i5, ← integral_div, stepAvg]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [stepV, E, D, u]; ring
  rw [e0, e6, stepErr, a0, a1, a2, a3, a4, div_mul_div_comm, ← sq, hsq]
  have := hs.1.ne'
  field_simp
  ring

/-- **the global bound for the error** -/
theorem exists_stepErr_le : ∃ A c δ : ℝ, 0 ≤ A ∧ 0 ≤ c ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Ioc 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ,
    |stepErr W ψ η s t z| ≤ A * (1 + |z|) ^ 12 * Real.exp (c * s * (1 + |z|) ^ 2) * gaussAvg (heatWeight W) t z := by
  obtain ⟨A, c, δ, hA, hc, hδ, hδ1, H⟩ := h.exists_dom
  obtain ⟨a, ha, Ha⟩ := h.exists_step_le hψ
  set G := ∫ ξ, stepG ξ ∂gaussianReal 0 1 with hG
  have hG0 : 0 ≤ G := integral_nonneg fun ξ => (Real.exp_pos _).le
  have ig : Integrable (fun ξ : ℝ => Real.exp (-(1 / 8 * ξ ^ 2))) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ξ]))
  set g := ∫ ξ, Real.exp (-(1 / 8 * ξ ^ 2)) ∂gaussianReal 0 1 with hg
  have hg0 : 0 < g := integral_exp_pos ig
  refine ⟨2 * (a ^ 2 * A * G) + (a * A * G) ^ 2 / g, 3 * c, δ, by positivity, by positivity, hδ, hδ1, fun s hs t ht z => ?_⟩
  have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hδ1⟩
  obtain ⟨H1, H2⟩ := H s hs t ht z
  set u0 := gaussAvg (heatWeight W) t z with hu0d
  have hu0 : 0 < u0 := h.u_pos ht.2 z
  set X := Real.exp (c * s * (1 + |z|) ^ 2) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by have := hs.1; positivity)
  have hz1 : (1 : ℝ) ≤ 1 + |z| := by linarith [abs_nonneg z]
  have avg (b : ℝ) (P : ℝ → ℝ) (hb : 0 ≤ b) (hP : ∀ ξ, |P ξ| ≤ b * (1 + |ξ|) ^ 6) :
      |stepAvg W s t z P| ≤ b * (A * X * u0) * G := by
    rw [stepAvg, hG, ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (integrable_stepG.const_mul _) (.of_forall fun ξ => H1 b P hb hP ξ)
  have lift {q ξ : ℝ} (hq : |q| ≤ a * (1 + |z|) ^ 3 * (1 + |ξ|) ^ 3) : |q| ≤ a * (1 + |z|) ^ 6 * (1 + |ξ|) ^ 6 := by
    have hx1 : (1 : ℝ) ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
    refine hq.trans ?_
    gcongr <;> norm_num
  have n1 := avg (a ^ 2 * (1 + |z|) ^ 6) (fun ξ => stepB W s t z ξ * stepP W ψ s t z ξ) (by positivity) fun ξ => by
    obtain ⟨b1, b2, -⟩ := Ha s hs1 t ht z ξ
    rw [abs_mul]
    exact (mul_le_mul b1 b2 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have n2 := avg (a * (1 + |z|) ^ 6) (stepB W s t z) (by positivity) fun ξ => lift (Ha s hs1 t ht z ξ).1
  have n3 := avg (a * (1 + |z|) ^ 6) (stepP W ψ s t z) (by positivity) fun ξ => lift (Ha s hs1 t ht z ξ).2.1
  have n4 := avg (a * (1 + |z|) ^ 6) (stepV W ψ η s t z) (by positivity) fun ξ => lift (Ha s hs1 t ht z ξ).2.2
  have n0 : u0 * X⁻¹ * g ≤ stepAvg W s t z (fun _ => 1) := by
    rw [stepAvg, hg, ← integral_const_mul]
    have cu := h.continuous_u ht
    refine integral_mono (ig.const_mul _) ?_ fun ξ => ?_
    · refine (integrable_stepG.const_mul (1 * (A * X * u0))).mono' (by fun_prop) (.of_forall fun ξ => ?_)
      exact H1 1 (fun _ => 1) zero_le_one (fun ξ => by
        rw [abs_one, one_mul]; exact one_le_pow₀ (by linarith [abs_nonneg ξ])) ξ
    · simp only [one_mul]
      have := H2 ξ
      rwa [Real.exp_neg (c * s * _)] at this
  have hn0 : 0 < u0 * X⁻¹ * g := by positivity
  have p6 : (1 + |z|) ^ 6 ≤ (1 + |z|) ^ 12 := pow_le_pow_right₀ hz1 (by norm_num)
  have pX : X ≤ X ^ 3 := le_self_pow₀ hX1 (by norm_num)
  have eX : Real.exp (3 * c * s * (1 + |z|) ^ 2) = X ^ 3 := by rw [hX, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have haa : a ≤ a ^ 2 := le_self_pow₀ ha (by norm_num)
  have t1 : a ^ 2 * (1 + |z|) ^ 6 * (A * X * u0) * G ≤ a ^ 2 * A * G * ((1 + |z|) ^ 12 * X ^ 3 * u0) := by
    calc _ ≤ a ^ 2 * (1 + |z|) ^ 12 * (A * X ^ 3 * u0) * G := by gcongr
      _ = _ := by ring
  have t4 : a * (1 + |z|) ^ 6 * (A * X * u0) * G ≤ a ^ 2 * A * G * ((1 + |z|) ^ 12 * X ^ 3 * u0) := by
    refine le_trans ?_ t1
    gcongr
  have t2 : |stepAvg W s t z (stepB W s t z) * stepAvg W s t z (stepP W ψ s t z) / stepAvg W s t z (fun _ => 1)| ≤
      (a * A * G) ^ 2 / g * ((1 + |z|) ^ 12 * X ^ 3 * u0) := by
    rw [abs_div, abs_mul, abs_of_pos (hn0.trans_le n0)]
    calc _ ≤ (a * (1 + |z|) ^ 6 * (A * X * u0) * G) * (a * (1 + |z|) ^ 6 * (A * X * u0) * G) / (u0 * X⁻¹ * g) := by
          gcongr
      _ = _ := by field_simp
  rw [stepErr, eX]
  calc _ ≤ |stepAvg W s t z (fun ξ => stepB W s t z ξ * stepP W ψ s t z ξ)| +
        |stepAvg W s t z (stepB W s t z) * stepAvg W s t z (stepP W ψ s t z) / stepAvg W s t z (fun _ => 1)| +
        |stepAvg W s t z (stepV W ψ η s t z)| := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ a ^ 2 * A * G * ((1 + |z|) ^ 12 * X ^ 3 * u0) + (a * A * G) ^ 2 / g * ((1 + |z|) ^ 12 * X ^ 3 * u0) +
        a ^ 2 * A * G * ((1 + |z|) ^ 12 * X ^ 3 * u0) := add_le_add (add_le_add (n1.trans t1) t2) (n4.trans t4)
    _ = _ := by ring

end IsHeatWeight
end SGF
