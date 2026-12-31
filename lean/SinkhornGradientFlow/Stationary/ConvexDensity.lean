module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Densities `e^{-J}` with `J'' ≥ λ > 0` on the line

The moment bounds and the third-moment estimate in the proof of Lemma A.1 (`sc:pot`) of the manuscript
(lines 10942–11022). The Stein kernel appears as the function `tailMoment`, and the Hölder inequalities of the text
are replaced by Young's inequality with a free parameter `s`. -/

@[expose] public section
open MeasureTheory Filter Topology Set
noncomputable section
namespace SGF

/-- a function with derivative `-k w`, `k` increasing and `w ≥ 0`, that vanishes at both ends is nonnegative -/
theorem nonneg_of_deriv_sign {F k w : ℝ → ℝ} (hF : ∀ y, HasDerivAt F (-(k y * w y)) y) (hk : Monotone k)
    (hw : ∀ y, 0 ≤ w y) (ht : Tendsto F atTop (𝓝 0)) (hb : Tendsto F atBot (𝓝 0)) (y : ℝ) : 0 ≤ F y := by
  have hc : Continuous F := continuous_iff_continuousAt.2 fun y => (hF y).continuousAt
  rcases le_total 0 (k y) with h | h
  · have h1 : AntitoneOn F (Ici y) := antitoneOn_of_deriv_nonpos (convex_Ici y) hc.continuousOn
      (fun z _ => (hF z).differentiableAt.differentiableWithinAt) fun z hz => by
        rw [interior_Ici] at hz
        rw [(hF z).deriv, neg_nonpos]
        exact mul_nonneg (h.trans (hk (le_of_lt hz))) (hw z)
    exact le_of_tendsto ht ((eventually_ge_atTop y).mono fun z hz => h1 self_mem_Ici hz hz)
  · have h1 : MonotoneOn F (Iic y) := monotoneOn_of_deriv_nonneg (convex_Iic y) hc.continuousOn
      (fun z _ => (hF z).differentiableAt.differentiableWithinAt) fun z hz => by
        rw [interior_Iic] at hz
        rw [(hF z).deriv, neg_nonneg]
        exact mul_nonpos_of_nonpos_of_nonneg ((hk (le_of_lt hz)).trans h) (hw z)
    exact le_of_tendsto hb ((eventually_le_atBot y).mono fun z hz => h1 hz self_mem_Iic hz)

/-- the standing assumptions on `J` -/
structure IsConvexLine (J : ℝ → ℝ) (lam M : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 J
  pos : 0 < lam
  le : ∀ y, lam ≤ deriv (deriv J) y
  growth : ∀ y, |deriv J y| ≤ M * (1 + |y|)

/-- polynomial growth -/
def PolyGrowth (φ : ℝ → ℝ) : Prop := Continuous φ ∧ ∃ (K : ℝ) (n : ℕ), ∀ y, |φ y| ≤ K * (1 + |y|) ^ n

namespace PolyGrowth
variable {φ ψ : ℝ → ℝ}

theorem mul (h : PolyGrowth φ) (h' : PolyGrowth ψ) : PolyGrowth fun y => φ y * ψ y := by
  obtain ⟨c, K, n, hK⟩ := h
  obtain ⟨c', K', n', hK'⟩ := h'
  refine ⟨c.mul c', K * K', n + n', fun y => ?_⟩
  rw [abs_mul, pow_add]
  calc |φ y| * |ψ y| ≤ (K * (1 + |y|) ^ n) * (K' * (1 + |y|) ^ n') :=
        mul_le_mul (hK y) (hK' y) (abs_nonneg _) ((abs_nonneg _).trans (hK y))
    _ = _ := by ring

theorem const (c : ℝ) : PolyGrowth fun _ => c := ⟨continuous_const, |c|, 0, fun y => by simp⟩

theorem id_sub (a : ℝ) : PolyGrowth fun y => y - a := ⟨by fun_prop, 1 + |a|, 1, fun y => by
  rw [pow_one]
  have := abs_sub y a
  nlinarith [abs_nonneg y, abs_nonneg a, mul_nonneg (abs_nonneg y) (abs_nonneg a)]⟩

theorem pow (h : PolyGrowth φ) (k : ℕ) : PolyGrowth fun y => φ y ^ k := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem add (h : PolyGrowth φ) (h' : PolyGrowth ψ) : PolyGrowth fun y => φ y + ψ y := by
  obtain ⟨c, K, n, hK⟩ := h
  obtain ⟨c', K', n', hK'⟩ := h'
  have h0 : ∀ y : ℝ, 1 ≤ 1 + |y| := fun y => by linarith [abs_nonneg y]
  refine ⟨c.add c', |K| + |K'|, n + n', fun y => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  refine add_le_add ((hK y).trans ?_) ((hK' y).trans ?_)
  · exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (h0 y) (by lia)) (by positivity) (abs_nonneg _)
  · exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (h0 y) (by lia)) (by positivity) (abs_nonneg _)

theorem const_mul (h : PolyGrowth φ) (c : ℝ) : PolyGrowth fun y => c * φ y := (const c).mul h

theorem abs (h : PolyGrowth φ) : PolyGrowth fun y => |φ y| := by
  obtain ⟨c, K, n, hK⟩ := h
  exact ⟨c.abs, K, n, fun y => by rw [abs_abs]; exact hK y⟩

end PolyGrowth

theorem integrable_poly_exp {b : ℝ} (hb : 0 < b) (n : ℕ) (c : ℝ) :
    Integrable fun y : ℝ => (1 + |y|) ^ n * Real.exp (-b * (y - c) ^ 2) := by
  have h1 : Integrable fun t : ℝ => ((1 + |c|) ^ n * n.factorial * Real.exp (1 + 1 / (2 * b))) *
      Real.exp (-(b / 2) * t ^ 2) := (integrable_exp_neg_mul_sq (half_pos hb)).const_mul _
  refine (h1.comp_sub_right c).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  set t := y - c with ht
  have h2 : 1 + |y| ≤ (1 + |c|) * (1 + |t|) := by
    have : |y| ≤ |t| + |c| := by rw [ht]; have := abs_add_le (y - c) c; rwa [sub_add_cancel] at this
    nlinarith [mul_nonneg (abs_nonneg c) (abs_nonneg t)]
  have h3 : (1 + |t|) ^ n ≤ n.factorial * Real.exp (1 + |t|) := by
    have := Real.pow_div_factorial_le_exp (1 + |t|) (by positivity) n
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h4 : |t| ≤ 1 / (2 * b) + b / 2 * t ^ 2 := by
    rw [← sq_abs t]
    have h5 : 1 / (2 * b) + b / 2 * |t| ^ 2 - |t| = b / 2 * (|t| - 1 / b) ^ 2 := by field_simp; ring
    have : 0 ≤ b / 2 * (|t| - 1 / b) ^ 2 := by positivity
    linarith
  calc (1 + |y|) ^ n * Real.exp (-b * t ^ 2)
      ≤ ((1 + |c|) * (1 + |t|)) ^ n * Real.exp (-b * t ^ 2) := by gcongr
    _ = (1 + |c|) ^ n * (1 + |t|) ^ n * Real.exp (-b * t ^ 2) := by rw [mul_pow]
    _ ≤ (1 + |c|) ^ n * (n.factorial * Real.exp (1 + (1 / (2 * b) + b / 2 * t ^ 2))) * Real.exp (-b * t ^ 2) := by
        gcongr
        exact h3.trans (by gcongr)
    _ = _ := by
        rw [show 1 + (1 / (2 * b) + b / 2 * t ^ 2) = (1 + 1 / (2 * b)) + b / 2 * t ^ 2 by ring, Real.exp_add,
          show Real.exp (-(b / 2) * t ^ 2) = Real.exp (b / 2 * t ^ 2) * Real.exp (-b * t ^ 2) by
            rw [← Real.exp_add]; congr 1; ring]
        ring

namespace IsConvexLine
variable {J : ℝ → ℝ} {lam M : ℝ} (h : IsConvexLine J lam M)
include h

theorem hasDerivAt (y : ℝ) : HasDerivAt J (deriv J y) y := (h.contDiff.differentiable (by norm_num) y).hasDerivAt

theorem contDiff_deriv : ContDiff ℝ 1 (deriv J) :=
  (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) J from h.contDiff)).2.2

theorem differentiable_deriv : Differentiable ℝ (deriv J) := h.contDiff_deriv.differentiable (by norm_num)

/-- `J'(t) - λ t` is increasing -/
theorem monotone_sub (a : ℝ) : Monotone fun y => deriv J y - lam * (y - a) := by
  have h1 (y : ℝ) : HasDerivAt (fun y => deriv J y - lam * (y - a)) (deriv (deriv J) y - lam) y := by
    simpa using (h.differentiable_deriv y).hasDerivAt.fun_sub (((hasDerivAt_id y).sub_const a).const_mul lam)
  refine monotone_of_deriv_nonneg (fun y => (h1 y).differentiableAt) fun y => ?_
  rw [(h1 y).deriv]
  linarith [h.le y]

/-- the minimum of `J` -/
theorem exists_critical : ∃ c, deriv J c = 0 := by
  have hm := h.monotone_sub 0
  have hc := h.contDiff_deriv.continuous
  have hl := h.pos
  simp only [sub_zero] at hm
  set K := |deriv J 0| / lam with hK
  have hK0 : 0 ≤ K := by positivity
  have hKl : lam * K = |deriv J 0| := by rw [hK]; field_simp
  have h1 := hm hK0
  have h2 := hm (neg_nonpos.2 hK0)
  simp only [mul_zero, sub_zero] at h1 h2
  have h3 : 0 ≤ deriv J K := by linarith [neg_abs_le (deriv J 0)]
  have h4 : deriv J (-K) ≤ 0 := by linarith [le_abs_self (deriv J 0)]
  obtain ⟨c, -, hc'⟩ := intermediate_value_Icc (by linarith : -K ≤ K) hc.continuousOn ⟨h4, h3⟩
  exact ⟨c, hc'⟩

theorem quadratic_le {c : ℝ} (hc : deriv J c = 0) (y : ℝ) : J c + lam / 2 * (y - c) ^ 2 ≤ J y := by
  set k : ℝ → ℝ := fun y => J y - lam / 2 * (y - c) ^ 2 with hk
  have h1 (y : ℝ) : HasDerivAt k (deriv J y - lam * (y - c)) y := by
    have := (h.hasDerivAt y).fun_sub ((((hasDerivAt_id y).sub_const c).fun_pow 2).const_mul (lam / 2))
    refine this.congr_deriv ?_
    simp; ring
  have hm := h.monotone_sub c
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun y => (h1 y).continuousAt
  have h0 : deriv J c - lam * (c - c) = 0 := by rw [hc]; ring
  have h2 : k c ≤ k y := by
    rcases le_total c y with hy | hy
    · refine monotoneOn_of_deriv_nonneg (convex_Ici c) hkc.continuousOn
        (fun z _ => (h1 z).differentiableAt.differentiableWithinAt) (fun z hz => ?_) self_mem_Ici hy hy
      rw [interior_Ici] at hz
      rw [(h1 z).deriv, ← h0]
      exact hm (le_of_lt hz)
    · refine antitoneOn_of_deriv_nonpos (convex_Iic c) hkc.continuousOn
        (fun z _ => (h1 z).differentiableAt.differentiableWithinAt) (fun z hz => ?_) hy self_mem_Iic hy
      rw [interior_Iic] at hz
      rw [(h1 z).deriv, ← h0]
      exact hm (le_of_lt hz)
  simp only [hk, sub_self] at h2
  linarith

theorem polyGrowth_deriv : PolyGrowth (deriv J) :=
  ⟨h.contDiff_deriv.continuous, M, 1, fun y => by rw [pow_one]; exact h.growth y⟩

theorem integrable {φ : ℝ → ℝ} (hφ : PolyGrowth φ) : Integrable fun y => φ y * Real.exp (-J y) := by
  obtain ⟨c, hc⟩ := h.exists_critical
  obtain ⟨hcont, K, n, hK⟩ := hφ
  have hJc := h.contDiff.continuous
  refine ((integrable_poly_exp (half_pos h.pos) n c).const_mul (K * Real.exp (-J c))).mono'
    (hcont.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-J y) ≤ Real.exp (-J c) * Real.exp (-(lam / 2) * (y - c) ^ 2) := by
    rw [← Real.exp_add]
    gcongr
    linarith [h.quadratic_le hc y]
  calc |φ y| * Real.exp (-J y) ≤ (K * (1 + |y|) ^ n) * (Real.exp (-J c) * Real.exp (-(lam / 2) * (y - c) ^ 2)) :=
        mul_le_mul (hK y) h1 (Real.exp_pos _).le ((abs_nonneg _).trans (hK y))
    _ = _ := by ring

theorem integrable_exp : Integrable fun y => Real.exp (-J y) := by
  simpa using h.integrable (PolyGrowth.const 1)

theorem mass_pos : 0 < ∫ y, Real.exp (-J y) := integral_exp_pos h.integrable_exp

/-- integration by parts -/
theorem integral_by_parts {φ φ' : ℝ → ℝ} (hd : ∀ y, HasDerivAt φ (φ' y) y) (h1 : PolyGrowth φ) (h2 : PolyGrowth φ') :
    ∫ y, φ' y * Real.exp (-J y) = ∫ y, φ y * deriv J y * Real.exp (-J y) := by
  have i1 := h.integrable h2
  have i2 := h.integrable (h1.mul h.polyGrowth_deriv)
  have h3 := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun y => φ y * Real.exp (-J y))
    (f' := fun y => φ' y * Real.exp (-J y) - φ y * deriv J y * Real.exp (-J y)) (fun y => by
      refine ((hd y).fun_mul (h.hasDerivAt y).fun_neg.exp).congr_deriv ?_
      ring) (i1.sub i2) (h.integrable h1)
  rw [integral_sub i1 i2] at h3
  linarith

/-- the mean -/
theorem integral_sub_mean {a : ℝ} (ha : ∫ y, y * Real.exp (-J y) = a * ∫ y, Real.exp (-J y)) :
    ∫ y, (y - a) * Real.exp (-J y) = 0 := by
  have h1 : Integrable fun y => y * Real.exp (-J y) := by simpa using h.integrable (PolyGrowth.id_sub 0)
  have h2 : (fun y => (y - a) * Real.exp (-J y)) = fun y => y * Real.exp (-J y) - a * Real.exp (-J y) := by
    funext y; ring
  rw [h2, integral_sub h1 (h.integrable_exp.const_mul a), integral_const_mul, ha, sub_self]

theorem moments {a : ℝ} (ha : ∫ y, y * Real.exp (-J y) = a * ∫ y, Real.exp (-J y)) :
    lam * ∫ y, (y - a) ^ 2 * Real.exp (-J y) ≤ ∫ y, Real.exp (-J y) ∧
    lam ^ 2 * ∫ y, (y - a) ^ 4 * Real.exp (-J y) ≤ 32 * ∫ y, Real.exp (-J y) := by
  obtain ⟨c, hc⟩ := h.exists_critical
  have hl := h.pos
  have hZ := h.mass_pos
  have hm := h.monotone_sub c
  have hE (y : ℝ) := Real.exp_pos (-J y)
  have h0 : deriv J c - lam * (c - c) = 0 := by rw [hc]; ring
  -- `(y - c) J'(y) ≥ λ (y - c)²`
  have hkey (y : ℝ) : lam * (y - c) ^ 2 ≤ (y - c) * deriv J y := by
    rcases le_total c y with hy | hy
    · have := hm hy
      simp only [h0] at this
      nlinarith [sub_nonneg.2 hy]
    · have := hm hy
      simp only [h0] at this
      nlinarith [sub_nonneg.2 hy]
  have p (n : ℕ) (b : ℝ) : Integrable fun y => (y - b) ^ n * Real.exp (-J y) := h.integrable ((PolyGrowth.id_sub b).pow n)
  have i2 : lam * ∫ y, (y - c) ^ 2 * Real.exp (-J y) ≤ ∫ y, Real.exp (-J y) := by
    have e := h.integral_by_parts (φ := fun y => y - c) (φ' := fun _ => 1)
      (fun y => by simpa using (hasDerivAt_id y).sub_const c) (PolyGrowth.id_sub c) (PolyGrowth.const 1)
    simp only [one_mul] at e
    rw [e, ← integral_const_mul]
    refine integral_mono ((p 2 c).const_mul lam) (h.integrable ((PolyGrowth.id_sub c).mul h.polyGrowth_deriv)) fun y => ?_
    have := mul_le_mul_of_nonneg_right (hkey y) (hE y).le
    simp only
    linarith
  have i4 : lam * ∫ y, (y - c) ^ 4 * Real.exp (-J y) ≤ 3 * ∫ y, (y - c) ^ 2 * Real.exp (-J y) := by
    have e := h.integral_by_parts (φ := fun y => (y - c) ^ 3) (φ' := fun y => 3 * (y - c) ^ 2)
      (fun y => by simpa using ((hasDerivAt_id y).sub_const c).fun_pow 3) ((PolyGrowth.id_sub c).pow 3)
      (((PolyGrowth.id_sub c).pow 2).const_mul 3)
    simp only [mul_assoc (3 : ℝ)] at e
    rw [integral_const_mul] at e
    rw [e, ← integral_const_mul]
    refine integral_mono ((p 4 c).const_mul lam) (h.integrable (((PolyGrowth.id_sub c).pow 3).mul h.polyGrowth_deriv))
      fun y => ?_
    have := mul_le_mul_of_nonneg_right (hkey y) (mul_nonneg (sq_nonneg (y - c)) (hE y).le)
    simp only
    nlinarith
  set Z := ∫ y, Real.exp (-J y)
  have hmean := h.integral_sub_mean ha
  -- `∫ (y-c)² = ∫ (y-a)² + (a-c)² Z`
  have e2 : ∫ y, (y - c) ^ 2 * Real.exp (-J y) = (∫ y, (y - a) ^ 2 * Real.exp (-J y)) + (a - c) ^ 2 * Z := by
    have q1 : Integrable fun y => 2 * (a - c) * ((y - a) * Real.exp (-J y)) :=
      (h.integrable (PolyGrowth.id_sub a)).const_mul _
    have q2 : Integrable fun y => (a - c) ^ 2 * Real.exp (-J y) := h.integrable_exp.const_mul _
    have : (fun y => (y - c) ^ 2 * Real.exp (-J y)) = fun y => (y - a) ^ 2 * Real.exp (-J y) +
        2 * (a - c) * ((y - a) * Real.exp (-J y)) + (a - c) ^ 2 * Real.exp (-J y) := by funext y; ring
    have q3 : Integrable fun y => (y - a) ^ 2 * Real.exp (-J y) + 2 * (a - c) * ((y - a) * Real.exp (-J y)) := (p 2 a).add q1
    rw [this, integral_add q3 q2, integral_add (p 2 a) q1, integral_const_mul, integral_const_mul, hmean]
    ring
  have hv : 0 ≤ ∫ y, (y - a) ^ 2 * Real.exp (-J y) :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hE y).le
  have hac : lam * (a - c) ^ 2 ≤ 1 := by
    have : lam * (a - c) ^ 2 * Z ≤ 1 * Z := by nlinarith
    exact le_of_mul_le_mul_right this hZ
  refine ⟨by nlinarith [mul_nonneg hl.le (mul_nonneg (sq_nonneg (a - c)) hZ.le)], ?_⟩
  have h4 : ∫ y, (y - a) ^ 4 * Real.exp (-J y) ≤
      8 * (∫ y, (y - c) ^ 4 * Real.exp (-J y)) + 8 * (a - c) ^ 4 * Z := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((p 4 c).const_mul 8) (h.integrable_exp.const_mul _)]
    refine integral_mono (p 4 a) (((p 4 c).const_mul 8).add (h.integrable_exp.const_mul _)) fun y => ?_
    have : (y - a) ^ 4 ≤ 8 * (y - c) ^ 4 + 8 * (a - c) ^ 4 := by
      have e : y - a = (y - c) - (a - c) := by ring
      rw [e]
      nlinarith [sq_nonneg ((y - c) ^ 2 - (a - c) ^ 2), sq_nonneg ((y - c) + (a - c)),
        sq_nonneg (((y - c) + (a - c)) ^ 2), sq_nonneg ((y - c) - (a - c)), sq_nonneg (((y - c) - (a - c)) ^ 2),
        mul_nonneg (sq_nonneg ((y - c) + (a - c))) (sq_nonneg ((y - c) - (a - c)))]
    have := mul_le_mul_of_nonneg_right this (hE y).le
    simp only
    linarith
  have h5 : lam ^ 2 * (a - c) ^ 4 ≤ 1 := by
    have := pow_le_one₀ (n := 2) (by positivity) hac
    calc lam ^ 2 * (a - c) ^ 4 = (lam * (a - c) ^ 2) ^ 2 := by ring
      _ ≤ 1 := this
  have h6 : lam ^ 2 * ∫ y, (y - c) ^ 4 * Real.exp (-J y) ≤ 3 * Z := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h5 hZ.le, mul_le_mul_of_nonneg_left h4 (sq_nonneg lam)]

end IsConvexLine

/-- `∫_y^∞ (t - a) e^{-J(t)} dt`: the Stein kernel times the density -/
def tailMoment (J : ℝ → ℝ) (a y : ℝ) : ℝ := ∫ t in Ioi y, (t - a) * Real.exp (-J t)

namespace IsConvexLine
variable {J : ℝ → ℝ} {lam M : ℝ} (h : IsConvexLine J lam M)
include h

theorem hasDerivAt_tailMoment (a y : ℝ) :
    HasDerivAt (tailMoment J a) (-((y - a) * Real.exp (-J y))) y := by
  have hi := h.integrable (PolyGrowth.id_sub a)
  have hc : Continuous fun t => (t - a) * Real.exp (-J t) := by have := h.contDiff.continuous; fun_prop
  have h1 : tailMoment J a = fun y => (∫ t, (t - a) * Real.exp (-J t)) - ∫ t in Iic y, (t - a) * Real.exp (-J t) := by
    funext y
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := y) hi.integrableOn hi.integrableOn, tailMoment]
    ring
  have h2 : (fun y => ∫ t in Iic y, (t - a) * Real.exp (-J t)) = fun y =>
      (∫ t in Iic 0, (t - a) * Real.exp (-J t)) + ∫ t in (0 : ℝ)..y, (t - a) * Real.exp (-J t) := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]; ring
  rw [h1]
  refine HasDerivAt.const_sub _ ?_
  rw [h2]
  exact (hc.integral_hasStrictDerivAt 0 y).hasDerivAt.const_add _

theorem tendsto_tailMoment {a : ℝ} (ha : ∫ y, (y - a) * Real.exp (-J y) = 0) :
    Tendsto (tailMoment J a) atTop (𝓝 0) ∧ Tendsto (tailMoment J a) atBot (𝓝 0) := by
  have hi := h.integrable (PolyGrowth.id_sub a)
  constructor
  · have := tendsto_setIntegral_of_antitone (μ := volume) (s := fun y : ℝ => Ioi y)
      (f := fun t => (t - a) * Real.exp (-J t)) (fun y => measurableSet_Ioi) (fun x y hxy => Ioi_subset_Ioi hxy)
      ⟨0, hi.integrableOn⟩
    rw [show ⋂ y : ℝ, Ioi y = ∅ from eq_empty_of_forall_notMem fun z hz => lt_irrefl z (mem_iInter.1 hz z),
      setIntegral_empty] at this
    exact this
  · have h1 : tailMoment J a = fun y => -∫ t in Iic y, (t - a) * Real.exp (-J t) := by
      funext y
      have := intervalIntegral.integral_Iic_add_Ioi (b := y) hi.integrableOn hi.integrableOn
      rw [ha] at this
      rw [tailMoment]; linarith
    rw [h1]
    have := tendsto_setIntegral_of_antitone (μ := volume) (ι := ℝᵒᵈ) (s := fun y : ℝᵒᵈ => Iic (OrderDual.ofDual y))
      (f := fun t => (t - a) * Real.exp (-J t)) (fun y => measurableSet_Iic) (fun x y hxy => Iic_subset_Iic.2 hxy)
      ⟨0, hi.integrableOn⟩
    rw [show ⋂ y : ℝᵒᵈ, Iic (OrderDual.ofDual y) = (∅ : Set ℝ) from
      eq_empty_of_forall_notMem fun z hz => absurd (mem_iInter.1 hz (OrderDual.toDual (z - 1))) (by simp),
      setIntegral_empty] at this
    have h2 : Tendsto (fun y : ℝ => ∫ t in Iic y, (t - a) * Real.exp (-J t)) atBot (𝓝 0) := this
    simpa only [neg_zero] using h2.neg

theorem tendsto_exp : Tendsto (fun y => Real.exp (-J y)) atTop (𝓝 0) ∧ Tendsto (fun y => Real.exp (-J y)) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := h.exists_critical
  have h1 (y : ℝ) : Real.exp (-J y) ≤ Real.exp (-J c - lam / 2 * (y - c) ^ 2) := by
    gcongr
    linarith [h.quadratic_le hc y]
  have hl := half_pos h.pos
  constructor
  · refine squeeze_zero (fun y => (Real.exp_pos _).le) h1 (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
      (((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ (-c) tendsto_id)).const_mul_atTop hl))
  · refine squeeze_zero (fun y => (Real.exp_pos _).le) h1 (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
      (((show Tendsto (fun x : ℝ => x ^ 2) atBot atTop from
        ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp (tendsto_neg_atBot_atTop (G := ℝ))).congr fun x => neg_sq x).comp
        (tendsto_atBot_add_const_right _ (-c) tendsto_id)).const_mul_atTop hl))

/-- `0 ≤ λ h ρ ≤ ρ` -/
theorem tailMoment_bounds {a : ℝ} (ha : ∫ y, (y - a) * Real.exp (-J y) = 0) (y : ℝ) :
    0 ≤ tailMoment J a y ∧ lam * tailMoment J a y ≤ Real.exp (-J y) := by
  obtain ⟨t1, t2⟩ := h.tendsto_tailMoment ha
  obtain ⟨e1, e2⟩ := h.tendsto_exp
  refine ⟨nonneg_of_deriv_sign (h.hasDerivAt_tailMoment a) (fun x y hxy => by linarith)
    (fun y => (Real.exp_pos _).le) t1 t2 y, ?_⟩
  have := nonneg_of_deriv_sign (F := fun y => Real.exp (-J y) - lam * tailMoment J a y)
    (k := fun y => deriv J y - lam * (y - a)) (w := fun y => Real.exp (-J y)) (fun y => by
      refine ((h.hasDerivAt y).fun_neg.exp.fun_sub ((h.hasDerivAt_tailMoment a y).const_mul lam)).congr_deriv ?_
      ring) (h.monotone_sub a) (fun y => (Real.exp_pos _).le) (by simpa using e1.sub (t1.const_mul lam))
      (by simpa using e2.sub (t2.const_mul lam)) y
  linarith

/-- the third central moment and the deficit `d = 1 - λ Var` -/
theorem third_moment {a : ℝ} (ha : ∫ y, y * Real.exp (-J y) = a * ∫ y, Real.exp (-J y)) {s : ℝ} (hs : 0 < s) :
    lam * |∫ y, (y - a) ^ 3 * Real.exp (-J y)| ≤ (1 / (2 * s ^ 3)) * (∫ y, (y - a) ^ 4 * Real.exp (-J y)) +
      3 * s / 2 * ((∫ y, Real.exp (-J y)) - lam * ∫ y, (y - a) ^ 2 * Real.exp (-J y)) := by
  have hm := h.integral_sub_mean ha
  have hl := h.pos
  have hb := h.tailMoment_bounds hm
  set H := tailMoment J a with hH
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun y => (h.hasDerivAt_tailMoment a y).continuousAt
  have hHi {φ : ℝ → ℝ} (hφ : PolyGrowth φ) : Integrable fun y => φ y * H y := by
    refine ((h.integrable hφ.abs).const_mul lam⁻¹).mono' (hφ.1.mul hHc).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb y).1]
    have : H y ≤ lam⁻¹ * Real.exp (-J y) := by rw [le_inv_mul_iff₀ hl]; exact (hb y).2
    calc |φ y| * H y ≤ |φ y| * (lam⁻¹ * Real.exp (-J y)) := by gcongr
      _ = _ := by ring
  have p (n : ℕ) : PolyGrowth fun y => (y - a) ^ n := (PolyGrowth.id_sub a).pow n
  have p1 := PolyGrowth.id_sub a
  -- `∫ H = ∫ (y - a)² e^{-J}` and `∫ (y - a)³ e^{-J} = 2 ∫ (y - a) H`
  have hH1 : Integrable H := by simpa using hHi (PolyGrowth.const 1)
  have e1 : ∫ y, H y = ∫ y, (y - a) ^ 2 * Real.exp (-J y) := by
    have h3 := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun y => (y - a) * H y)
      (f' := fun y => H y - (y - a) ^ 2 * Real.exp (-J y)) (fun y => by
        refine (((hasDerivAt_id y).sub_const a).fun_mul (h.hasDerivAt_tailMoment a y)).congr_deriv ?_
        simp only [id]; ring) (hH1.sub (h.integrable (p 2))) (hHi p1)
    rw [integral_sub hH1 (h.integrable (p 2))] at h3
    linarith
  have e2 : ∫ y, (y - a) ^ 3 * Real.exp (-J y) = 2 * ∫ y, (y - a) * H y := by
    have q : Integrable fun y => 2 * ((y - a) * H y) := (hHi p1).const_mul 2
    have h3 := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun y => (y - a) ^ 2 * H y)
      (f' := fun y => 2 * ((y - a) * H y) - (y - a) ^ 3 * Real.exp (-J y)) (fun y => by
        refine ((((hasDerivAt_id y).sub_const a).fun_pow 2).fun_mul (h.hasDerivAt_tailMoment a y)).congr_deriv ?_
        simp only [id]; push_cast; ring) (q.sub (h.integrable (p 3))) (hHi (p 2))
    rw [integral_sub q (h.integrable (p 3)), integral_const_mul] at h3
    linarith
  set δ : ℝ → ℝ := fun y => Real.exp (-J y) - lam * H y with hδ
  have hδ0 (y) : 0 ≤ δ y := by simp only [hδ]; linarith [(hb y).2]
  have hδi {φ : ℝ → ℝ} (hφ : PolyGrowth φ) : Integrable fun y => φ y * δ y := by
    have := (h.integrable hφ).sub ((hHi hφ).const_mul lam)
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [hδ, Pi.sub_apply]; ring
  have e3 : ∫ y, (y - a) * δ y = -(lam * ∫ y, (y - a) * H y) := by
    have : (fun y => (y - a) * δ y) = fun y => (y - a) * Real.exp (-J y) - lam * ((y - a) * H y) := by
      funext y; simp only [hδ]; ring
    rw [this, integral_sub (h.integrable p1) ((hHi p1).const_mul lam), hm, integral_const_mul]
    ring
  have e4 : ∫ y, δ y = (∫ y, Real.exp (-J y)) - lam * ∫ y, (y - a) ^ 2 * Real.exp (-J y) := by
    simp only [hδ]
    rw [integral_sub h.integrable_exp (hH1.const_mul lam), integral_const_mul, e1]
  have hδ1 : Integrable δ := by simpa using hδi (PolyGrowth.const 1)
  have hy (z : ℝ) : |z| ≤ 1 / (4 * s ^ 3) * z ^ 4 + 3 * s / 4 := by
    have h1 : 4 * |z| * s ^ 3 ≤ |z| ^ 4 + 3 * s ^ 4 := by
      nlinarith [sq_nonneg (|z| ^ 2 - s ^ 2), sq_nonneg (|z| - s), mul_nonneg (sq_nonneg (|z| - s)) (sq_nonneg s),
        mul_nonneg (sq_nonneg (|z| - s)) (mul_nonneg (abs_nonneg z) hs.le), sq_nonneg (|z| * (|z| - s)), abs_nonneg z]
    have h2 : |z| ^ 4 = z ^ 4 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rw [h2] at h1
    have h3 : 1 / (4 * s ^ 3) * z ^ 4 + 3 * s / 4 = (z ^ 4 + 3 * s ^ 4) / (4 * s ^ 3) := by field_simp
    rw [h3, le_div_iff₀ (by positivity)]
    linarith
  have h7 : |∫ y, (y - a) * δ y| ≤ 1 / (4 * s ^ 3) * (∫ y, (y - a) ^ 4 * Real.exp (-J y)) + 3 * s / 4 * ∫ y, δ y := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((h.integrable (p 4)).const_mul _) (hδ1.const_mul _)]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hδi p1).abs
      (((h.integrable (p 4)).const_mul _).add (hδ1.const_mul _)) fun y => ?_)
    simp only [abs_mul, abs_of_nonneg (hδ0 y)]
    have h8 : δ y ≤ Real.exp (-J y) := by simp only [hδ]; nlinarith [(hb y).1]
    have h9 : 1 / (4 * s ^ 3) * ((y - a) ^ 4 * δ y) ≤ 1 / (4 * s ^ 3) * ((y - a) ^ 4 * Real.exp (-J y)) := by
      gcongr
    nlinarith [mul_le_mul_of_nonneg_right (hy (y - a)) (hδ0 y)]
  have h10 : lam * |∫ y, (y - a) ^ 3 * Real.exp (-J y)| = 2 * |∫ y, (y - a) * δ y| := by
    rw [e3, e2, abs_neg, abs_mul, abs_mul, abs_of_pos hl, abs_two]; ring
  rw [h10, ← e4]
  have : 1 / (2 * s ^ 3) = 2 * (1 / (4 * s ^ 3)) := by ring
  rw [this]
  nlinarith

end IsConvexLine
end SGF
