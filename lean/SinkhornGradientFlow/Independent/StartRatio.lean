module

public import SinkhornGradientFlow.Independent.StartInt

/-! # The growth of the scalar trajectory while it is small (lines 17435 to 17439) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

lemma corrF_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ corrF x ∧ corrF x ≤ x := by
  have m := corrF_mem x
  have e := corrF_eq x
  have p : 0 < 1 - corrF x ^ 2 := by nlinarith only [m.1, m.2]
  rw [div_eq_iff p.ne'] at e
  have n : 0 ≤ corrF x := by
    rw [e]
    exact mul_nonneg hx p.le
  refine ⟨n, ?_⟩
  have := mul_le_mul_of_nonneg_left (show 1 - corrF x ^ 2 ≤ 1 by nlinarith only [sq_nonneg (corrF x)]) hx
  linarith

/-- the logarithmic derivative of the trajectory is `B²` minus a nonnegative term of size `w²` -/
lemma scalar_logderiv {B t : ℝ} (hB : 0 < B) (ht : 0 < t) {w : ℝ → ℝ} (hw : IsScalar B t w) (τ : ℝ) :
    ∃ e, HasDerivAt (fun s => Real.log (w s) - B ^ 2 * s) (-e) τ ∧ 0 ≤ e ∧ e ≤ (B ^ 4 * t ^ 2 + 1) * w τ ^ 2 := by
  have wp : 0 < w τ := (hw.mem τ).1
  set x := t * w τ * B with hx
  set y := t * w τ ^ 2 with hy
  have x0 : 0 ≤ x := by positivity
  have y0 : 0 ≤ y := by positivity
  have fx := corrF_bounds x0
  have fy := corrF_bounds y0
  have m := corrF_mem x
  have p : 0 < 1 - corrF x ^ 2 := by nlinarith only [m.1, m.2]
  have id : corrF x = x * (1 - corrF x ^ 2) := by
    have e := corrF_eq x
    rwa [div_eq_iff p.ne'] at e
  refine ⟨B ^ 2 * corrF x ^ 2 + corrF y / t, ?_, add_nonneg (by positivity) (div_nonneg fy.1 ht.le), ?_⟩
  · have d := ((hw.deriv τ).log wp.ne').sub ((hasDerivAt_id τ).const_mul (B ^ 2))
    refine d.congr_deriv ?_
    rw [← hx, ← hy]
    have k : B * corrF x = w τ * (t * (B ^ 2 * (1 - corrF x ^ 2))) := by
      conv_lhs => rw [id]
      rw [hx]
      ring
    rw [k]
    have wn := wp.ne'
    have tn := ht.ne'
    field_simp
    ring
  · have a : corrF x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ fx.1 fx.2 2
    have b : corrF y / t ≤ w τ ^ 2 := by
      rw [div_le_iff₀ ht]
      exact fy.2.trans_eq (by rw [hy, mul_comm])
    have c : B ^ 2 * corrF x ^ 2 ≤ B ^ 4 * t ^ 2 * w τ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left a (sq_nonneg B)).trans_eq ?_
      rw [hx]
      ring
    linarith

lemma antitone_scalar_log {B t : ℝ} (hB : 0 < B) (ht : 0 < t) {w : ℝ → ℝ} (hw : IsScalar B t w) :
    Antitone fun s => Real.log (w s) - B ^ 2 * s := by
  choose e d e0 _ using scalar_logderiv hB ht hw
  exact antitone_of_hasDerivAt_nonpos d fun τ => neg_nonpos.2 (e0 τ)

/-- **l. 17435–17439**: the growth of the scalar trajectory while it is small -/
theorem scalar_ratio {B t : ℝ} (hB : 0 < B) (ht : 0 < t) {w : ℝ → ℝ} (hw : IsScalar B t w) : ∃ C, ∀ r τ, r ≤ τ →
    |w τ / w r - Real.exp (B ^ 2 * (τ - r))| ≤ C * w τ ^ 2 * Real.exp (B ^ 2 * (τ - r)) := by
  obtain ⟨K, K0, up⟩ := isScalar_le_exp hB ht hw
  set C₀ := B ^ 4 * t ^ 2 + 1 with hC₀
  have C00 : 0 < C₀ := by positivity
  set D := C₀ * K ^ 2 / (2 * B ^ 2) with hD
  have D0 : 0 < D := by positivity
  have anti := antitone_scalar_log hB ht hw
  have low : ∀ τ ≤ 0, B / 2 * Real.exp (B ^ 2 * τ) ≤ w τ := fun τ hτ => by
    have h := anti hτ
    simp only [mul_zero, sub_zero, hw.start] at h
    have h' : Real.log (B / 2) + B ^ 2 * τ ≤ Real.log (w τ) := by linarith
    have := Real.exp_le_exp.2 h'
    rwa [Real.exp_add, Real.exp_log (half_pos hB), Real.exp_log (hw.mem τ).1] at this
  have mono : MonotoneOn (fun s => Real.log (w s) - B ^ 2 * s + D * Real.exp (2 * B ^ 2 * s)) (Iic 0) := by
    choose e d e0 eb using scalar_logderiv hB ht hw
    have dd : ∀ s, HasDerivAt (fun s => Real.log (w s) - B ^ 2 * s + D * Real.exp (2 * B ^ 2 * s))
        (-e s + C₀ * K ^ 2 * Real.exp (2 * B ^ 2 * s)) s := fun s => by
      have h := (d s).add ((((hasDerivAt_id s).const_mul (2 * B ^ 2)).exp).const_mul D)
      refine h.congr_deriv ?_
      have bn : B ≠ 0 := hB.ne'
      rw [hD, id]
      field_simp
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0) (fun s _ => (dd s).continuousAt.continuousWithinAt)
      (fun s _ => (dd s).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Iic] at hs
    have a : w s ^ 2 ≤ (K * Real.exp (B ^ 2 * s)) ^ 2 := pow_le_pow_left₀ (hw.mem s).1.le (up s (le_of_lt hs)) 2
    have b : (K * Real.exp (B ^ 2 * s)) ^ 2 = K ^ 2 * Real.exp (2 * B ^ 2 * s) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have c := (eb s).trans (mul_le_mul_of_nonneg_left (a.trans_eq b) C00.le)
    linarith only [c]
  refine ⟨4 / B ^ 2 + D * 4 / B ^ 2, fun r τ h => ?_⟩
  have wr : 0 < w r := (hw.mem r).1
  have wτ : 0 < w τ := (hw.mem τ).1
  set R := w τ / w r * Real.exp (-(B ^ 2 * (τ - r))) with hR
  have R0 : 0 < R := by positivity
  have logR : Real.log R = (Real.log (w τ) - B ^ 2 * τ) - (Real.log (w r) - B ^ 2 * r) := by
    rw [hR, Real.log_mul (div_pos wτ wr).ne' (Real.exp_pos _).ne', Real.log_div wτ.ne' wr.ne', Real.log_exp]
    ring
  have R1 : R ≤ 1 := by
    rw [← Real.log_nonpos_iff R0.le, logR]
    exact sub_nonpos.2 (anti h)
  have eq : w τ / w r - Real.exp (B ^ 2 * (τ - r)) = (R - 1) * Real.exp (B ^ 2 * (τ - r)) := by
    have i : Real.exp (-(B ^ 2 * (τ - r))) * Real.exp (B ^ 2 * (τ - r)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hR, sub_mul, one_mul, mul_assoc, i, mul_one]
  rw [eq, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 R1)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have B2 : 0 < B ^ 2 := by positivity
  rcases le_or_gt τ 0 with τ0 | τ0
  · have m := mono (show r ∈ Iic 0 from h.trans τ0) τ0 h
    dsimp only at m
    have a : 1 - R ≤ D * Real.exp (2 * B ^ 2 * τ) := by
      have l := Real.one_sub_inv_le_log_of_pos R0
      have l2 : 1 - R ≤ -Real.log R := by
        have := Real.log_le_sub_one_of_pos R0
        linarith
      have q : 0 ≤ D * Real.exp (2 * B ^ 2 * r) := by positivity
      rw [logR] at l2
      linarith only [l2, m, q]
    have b : Real.exp (2 * B ^ 2 * τ) ≤ 4 / B ^ 2 * w τ ^ 2 := by
      have c := pow_le_pow_left₀ (by positivity) (low τ τ0) 2
      rw [mul_pow, ← Real.exp_nat_mul] at c
      have e : ((2 : ℕ) : ℝ) * (B ^ 2 * τ) = 2 * B ^ 2 * τ := by
        push_cast
        ring
      rw [e] at c
      rw [div_mul_eq_mul_div, le_div_iff₀ B2]
      linarith only [c]
    refine a.trans ((mul_le_mul_of_nonneg_left b D0.le).trans ?_)
    have q : 0 ≤ 4 / B ^ 2 * w τ ^ 2 := by positivity
    have e : (4 / B ^ 2 + D * 4 / B ^ 2) * w τ ^ 2 = 4 / B ^ 2 * w τ ^ 2 + D * (4 / B ^ 2 * w τ ^ 2) := by ring
    linarith only [q, e]
  · have big : B / 2 ≤ w τ := by
      obtain ⟨-, mn, v, v0, dv, uniq, -, sm, -⟩ := scalar_trajectory hB ht
      have e : w = v := uniq w hw.start hw.deriv
      rw [e] at hw ⊢
      rw [← v0]
      exact sm.monotone τ0.le
    have a : 1 ≤ 4 / B ^ 2 * w τ ^ 2 := by
      have c := pow_le_pow_left₀ (half_pos hB).le big 2
      rw [div_mul_eq_mul_div, le_div_iff₀ B2]
      linarith only [c]
    have q : 0 ≤ D * 4 / B ^ 2 * w τ ^ 2 := by positivity
    have e : (4 / B ^ 2 + D * 4 / B ^ 2) * w τ ^ 2 = 4 / B ^ 2 * w τ ^ 2 + D * 4 / B ^ 2 * w τ ^ 2 := by ring
    linarith only [R0, a, q, e]

end SGF.StartText
