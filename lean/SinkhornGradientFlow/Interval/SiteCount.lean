module
public import SinkhornGradientFlow.Interval.ExpBounds
public import SinkhornGradientFlow.Interval.SiteFactors
import all SinkhornGradientFlow.Determinants.DividedDifference
import SinkhornGradientFlow.Flow.StationaryDensity
import Mathlib.Tactic

/-! # The number of sites in an interval

(sc:count), manuscript lines 10844-10879. In place of Jensen's formula the proof uses the mean value theorem for divided
differences and Cauchy-type bounds for the derivatives of `P = F'G - FG'`. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- a function with `N` zeros in `[-r,r]` is at most `(2r)^N sup |g^{(N)}| / N!` there -/
theorem abs_le_of_zeros {g : ℝ → ℝ} {N : ℕ} (hg : ContDiff ℝ N g) {r B : ℝ} {Z : Finset ℝ} (hZ : Z.card = N)
    (hZr : ∀ x ∈ Z, x ∈ Icc (-r) r) (hZ0 : ∀ x ∈ Z, g x = 0) {z : ℝ} (hz : z ∈ Icc (-r) r)
    (hB : ∀ x ∈ Icc (-r) r, |iteratedDeriv N g x| ≤ N.factorial * B) : |g z| ≤ (2 * r) ^ N * B := by
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hB z hz)) (by positivity)
  have hr : 0 ≤ r := by linarith [hz.1, hz.2]
  by_cases hgz : g z = 0
  · rw [hgz, abs_zero]; positivity
  have hzZ : z ∉ Z := fun h => hgz (hZ0 z h)
  obtain ⟨ξ, hξ, he⟩ := exists_divDiff_eq (s := insert z Z) (v := fun x => x) (n := N) (by rw [Finset.card_insert_of_notMem hzZ, hZ])
    (fun _ _ _ _ h => h) (t := Icc (-r) r) (fun i hi => (Finset.mem_insert.1 hi).elim (fun h => h ▸ hz) (hZr i))
    (F := fun k => iteratedDeriv k g) (fun k hk x _ => by
      have h1 := (hg.differentiable_iteratedDeriv k (by exact_mod_cast hk)) x
      have h2 := h1.hasDerivAt
      rwa [← iteratedDeriv_succ] at h2)
  have h1 : divDiff (insert z Z) (fun x => x) (iteratedDeriv 0 g) = g z / ∏ j ∈ Z, (z - j) := by
    rw [divDiff, Finset.sum_insert hzZ, Finset.erase_insert hzZ, Finset.sum_eq_zero (s := Z), add_zero, iteratedDeriv_zero]
    intro i hi
    rw [iteratedDeriv_zero, hZ0 i hi, zero_div]
  have hprod : ∏ j ∈ Z, (z - j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj h => hzZ (sub_eq_zero.1 h ▸ hj)
  rw [h1, div_eq_iff hprod] at he
  have h2 : |∏ j ∈ Z, (z - j)| ≤ (2 * r) ^ N := by
    rw [Finset.abs_prod, ← hZ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
    have := hZr j hj
    rw [abs_le]; constructor <;> linarith [this.1, this.2, hz.1, hz.2]
  have h3 : |iteratedDeriv N g ξ / N.factorial| ≤ B := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity), mul_comm]; exact hB ξ hξ
  rw [he, abs_mul, mul_comm]
  gcongr

/-- the number of zeros of `P = F'G - FG'` for two measures with Gaussian moments -/
theorem exists_card_zeros_le {μ ν : Measure ℝ} {b : ℝ} (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * y ^ 2)) μ)
    (hν : Integrable (fun y => Real.exp (b * y ^ 2)) ν) {P : ℝ → ℝ}
    (hP : P = fun x => expInt μ (fun _ => 1) 1 x * expInt ν (fun _ => 1) 0 x - expInt μ (fun _ => 1) 0 x * expInt ν (fun _ => 1) 1 x)
    {z : ℝ} (hz : P z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ Z : Finset ℝ, (∀ x ∈ Z, x ∈ Icc (-R) R ∧ P x = 0) → (Z.card : ℝ) ≤ C * (1 + R ^ 2) := by
  obtain ⟨h1, C₁, hC₁, H1⟩ := exists_expSize_le hb hμ
  obtain ⟨h2, C₂, hC₂, H2⟩ := exists_expSize_le hb hν
  have hPz : 0 < |P z| := abs_pos.2 hz
  set E := Real.exp 2 with hE
  have hE0 : 0 < E := Real.exp_pos _
  set A := (C₁ + C₂) * (2 * E + 1) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set D := 2 * C₁ * C₂ / |P z| with hD
  have hD0 : 0 < D := by positivity
  -- bound of the derivatives
  have hder (N : ℕ) {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : x ∈ Icc (-r) r) : |iteratedDeriv N P x| ≤
      N.factorial * (2 * (N + 1) * ((2 * E * r)⁻¹) ^ N * (C₁ * C₂ * Real.exp (A * r ^ 2))) := by
    set ρ := 2 * E * r with hρ
    have hρ0 : 0 < ρ := by positivity
    have hxr : |x| ≤ r := abs_le.2 hx
    have hprod (n k : ℕ) : iteratedDeriv N (fun x => expInt μ (fun _ => 1) n x * expInt ν (fun _ => 1) k x) x =
        ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * expInt μ (fun _ => 1) (n + i) x * expInt ν (fun _ => 1) (k + (N - i)) x := by
      rw [iteratedDeriv_fun_mul (h1.contDiff_expInt n N).contDiffAt (h2.contDiff_expInt k N).contDiffAt]
      simp only [h1.iteratedDeriv_expInt, h2.iteratedDeriv_expInt]
    have hsz1 := h1.expSize_nonneg (ρ + r)
    have hsz2 := h2.expSize_nonneg (ρ + r)
    set S := expSize μ (ρ + r) * expSize ν (ρ + r) with hS
    have hterm {i : ℕ} (hi : i ∈ Finset.range (N + 1)) {u v : ℝ} (hu : |u| ≤ i.factorial * (ρ⁻¹) ^ i * expSize μ (ρ + r))
        (hv : |v| ≤ (N - i).factorial * (ρ⁻¹) ^ (N - i) * expSize ν (ρ + r)) : |(N.choose i : ℝ) * u * v| ≤ N.factorial * (ρ⁻¹) ^ N * S := by
      have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have e1 : (N.choose i : ℝ) * i.factorial * (N - i).factorial = N.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hiN
      have e2 : (ρ⁻¹) ^ i * (ρ⁻¹) ^ (N - i) = (ρ⁻¹) ^ N := by rw [← pow_add, Nat.add_sub_cancel' hiN]
      rw [abs_mul, abs_mul, Nat.abs_cast]
      calc _ ≤ (N.choose i : ℝ) * (i.factorial * (ρ⁻¹) ^ i * expSize μ (ρ + r)) * ((N - i).factorial * (ρ⁻¹) ^ (N - i) * expSize ν (ρ + r)) := by gcongr
        _ = ((N.choose i : ℝ) * i.factorial * (N - i).factorial) * ((ρ⁻¹) ^ i * (ρ⁻¹) ^ (N - i)) * S := by rw [hS]; ring
        _ = _ := by rw [e1, e2]
    have hsum {a b : ℕ → ℝ} (ha : ∀ i ∈ Finset.range (N + 1), |a i - b i| ≤ 2 * (N.factorial * (ρ⁻¹) ^ N * S)) :
        |∑ i ∈ Finset.range (N + 1), a i - ∑ i ∈ Finset.range (N + 1), b i| ≤ (N + 1) * (2 * (N.factorial * (ρ⁻¹) ^ N * S)) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ha).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hd1 : ContDiffAt ℝ N (fun x => expInt μ (fun _ => 1) 1 x * expInt ν (fun _ => 1) 0 x) x :=
      ((h1.contDiff_expInt 1 N).mul (h2.contDiff_expInt 0 N)).contDiffAt
    have hd2 : ContDiffAt ℝ N (fun x => expInt μ (fun _ => 1) 0 x * expInt ν (fun _ => 1) 1 x) x :=
      ((h1.contDiff_expInt 0 N).mul (h2.contDiff_expInt 1 N)).contDiffAt
    have h3 : |iteratedDeriv N P x| ≤ (N + 1) * (2 * (N.factorial * (ρ⁻¹) ^ N * S)) := by
      rw [hP, iteratedDeriv_fun_sub hd1 hd2, hprod, hprod]
      refine hsum fun i hi => (abs_sub _ _).trans ?_
      rw [two_mul]
      refine add_le_add ?_ ?_
      · rw [add_comm 1 i, zero_add]
        exact hterm hi (h1.abs_expInt_le i hxr hρ0).2 (h2.abs_expInt_le _ hxr hρ0).1
      · rw [zero_add, add_comm 1 (N - i)]
        exact hterm hi (h1.abs_expInt_le i hxr hρ0).1 (h2.abs_expInt_le _ hxr hρ0).2
    have h4 : S ≤ C₁ * C₂ * Real.exp (A * r ^ 2) := by
      calc S ≤ (C₁ * Real.exp (C₁ * (ρ + r) ^ 2)) * (C₂ * Real.exp (C₂ * (ρ + r) ^ 2)) := by
            rw [hS]; exact mul_le_mul (H1 _) (H2 _) hsz2 (by positivity)
        _ = C₁ * C₂ * (Real.exp (C₁ * (ρ + r) ^ 2) * Real.exp (C₂ * (ρ + r) ^ 2)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; rw [hA, hρ]; ring
    refine h3.trans ?_
    calc _ ≤ (N + 1) * (2 * (N.factorial * (ρ⁻¹) ^ N * (C₁ * C₂ * Real.exp (A * r ^ 2)))) := by gcongr
      _ = _ := by ring
  set C := |Real.log D| + A * (3 * (z ^ 2 + 1) + 3) with hC
  refine ⟨C, by positivity, fun R Z hZ => ?_⟩
  set r := |R| + |z| + 1 with hr
  have hr0 : 0 < r := by positivity
  have hPc : ContDiff ℝ Z.card P := by
    rw [hP]
    exact ((h1.contDiff_expInt 1 _).mul (h2.contDiff_expInt 0 _)).sub ((h1.contDiff_expInt 0 _).mul (h2.contDiff_expInt 1 _))
  have h3 := abs_le_of_zeros hPc rfl (r := r) (fun x hx => by
      have h4 := (hZ x hx).1
      have h5 := le_abs_self R
      constructor <;> linarith [h4.1, h4.2, abs_nonneg z]) (fun x hx => (hZ x hx).2)
    (abs_le.1 (by linarith [abs_nonneg R])) fun x hx => hder Z.card hr0 hx
  -- arithmetic
  have h4 : (2 * r) ^ Z.card * (2 * (Z.card + 1) * ((2 * E * r)⁻¹) ^ Z.card * (C₁ * C₂ * Real.exp (A * r ^ 2))) ≤
      Real.exp (-(Z.card : ℝ)) * (2 * C₁ * C₂ * Real.exp (A * r ^ 2)) := by
    have e1 : (2 * r) ^ Z.card * ((2 * E * r)⁻¹) ^ Z.card = Real.exp (-(2 * (Z.card : ℝ))) := by
      rw [← mul_pow, show 2 * r * (2 * E * r)⁻¹ = E⁻¹ by field_simp, hE, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
    have e2 : ((Z.card : ℝ) + 1) * Real.exp (-(2 * (Z.card : ℝ))) ≤ Real.exp (-(Z.card : ℝ)) := by
      rw [show -(2 * (Z.card : ℝ)) = -(Z.card : ℝ) + -(Z.card : ℝ) by ring, Real.exp_add, ← mul_assoc]
      refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact Real.add_one_le_exp _
    calc _ = ((Z.card : ℝ) + 1) * ((2 * r) ^ Z.card * ((2 * E * r)⁻¹) ^ Z.card) * (2 * C₁ * C₂ * Real.exp (A * r ^ 2)) := by ring
      _ ≤ _ := by rw [e1]; gcongr
  have h5 : Real.exp (Z.card : ℝ) ≤ D * Real.exp (A * r ^ 2) := by
    have h6 := h3.trans h4
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)] at h6
    rw [hD, div_mul_eq_mul_div, le_div_iff₀ hPz, mul_comm]
    exact h6
  have h6 : (Z.card : ℝ) ≤ Real.log D + A * r ^ 2 := by
    have := Real.log_le_log (Real.exp_pos _) h5
    rwa [Real.log_exp, Real.log_mul hD0.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have h7 : r ^ 2 ≤ 3 * R ^ 2 + 3 * (z ^ 2 + 1) := by
    rw [hr, ← sq_abs R, ← sq_abs z]
    nlinarith [sq_nonneg (|R| - |z|), sq_nonneg (|R| - 1), sq_nonneg (|z| - 1)]
  have h8 : A * r ^ 2 ≤ A * (3 * R ^ 2 + 3 * (z ^ 2 + 1)) := by gcongr
  have h9 : 0 ≤ |Real.log D| * R ^ 2 := by positivity
  have h10 : 0 ≤ A * ((z ^ 2 + 1) * R ^ 2) := by positivity
  rw [hC]
  nlinarith [le_abs_self (Real.log D)]

end SGF
