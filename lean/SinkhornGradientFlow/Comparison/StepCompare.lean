module
public import SinkhornGradientFlow.Comparison.StepMeasure
import SinkhornGradientFlow.Determinants.Exponential
import Mathlib.Tactic

/-! # Inserting a pair, for a weight of bounded variation

Appendix A.2 of the manuscript, for `sc:bridgecompare`: a weight `e^{c + p - q}` with `p`, `q` increasing and bounded
changes the logarithm of the determinant ratio, under insertion of a pair, by at most `|c| + sup p + sup q`. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace SGF
variable {n : ℕ}

section
variable {k₁ k₂ : ℝ → ℝ → ℝ} (m₁ : Measurable fun p : ℝ × ℝ => k₁ p.1 p.2) (m₂ : Measurable fun p : ℝ × ℝ => k₂ p.1 p.2)
  (h₁ : StrictTotPos k₁) (h₂ : StrictTotPos k₂)
include m₁ m₂ h₁ h₂

theorem oneMass_compare {X Y : Fin n → ℝ} {X' Y' : Fin (n + 1) → ℝ} (hX : ∀ i : Fin n, X' i.castSucc ≤ X i)
    (hY : ∀ i : Fin n, Y' i.castSucc ≤ Y i) (hX2 : ∀ i : Fin n, X i ≤ X' i.succ) (hY2 : ∀ i : Fin n, Y i ≤ Y' i.succ)
    {p q : ℝ → ℝ} (hp : Monotone p) (hq : Monotone q) {a b : ℝ} (hp0 : ∀ z, 0 ≤ p z) (hpa : ∀ z, p z ≤ a)
    (hq0 : ∀ z, 0 ≤ q z) (hqb : ∀ z, q z ≤ b)
    (hf : oneMass k₁ k₂ X Y (fun _ => 1) ≠ ⊤) (hf0 : oneMass k₁ k₂ X Y (fun _ => 1) ≠ 0)
    (hf' : oneMass k₁ k₂ X' Y' (fun _ => 1) ≠ ⊤) (hf0' : oneMass k₁ k₂ X' Y' (fun _ => 1) ≠ 0) :
    oneMass k₁ k₂ X' Y' (prodWeight fun z => ENNReal.ofReal (Real.exp (p z - q z))) * oneMass k₁ k₂ X Y (fun _ => 1) ≤
        ENNReal.ofReal (Real.exp a) * (oneMass k₁ k₂ X' Y' (fun _ => 1) *
          oneMass k₁ k₂ X Y (prodWeight fun z => ENNReal.ofReal (Real.exp (p z - q z)))) ∧
      oneMass k₁ k₂ X Y (prodWeight fun z => ENNReal.ofReal (Real.exp (p z - q z))) * oneMass k₁ k₂ X' Y' (fun _ => 1) ≤
        ENNReal.ofReal (Real.exp b) * (oneMass k₁ k₂ X Y (fun _ => 1) *
          oneMass k₁ k₂ X' Y' (prodWeight fun z => ENNReal.ofReal (Real.exp (p z - q z)))) := by
  set φ : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (p z)) with hφ
  set χ : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (q z)) with hχ
  set ψ : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-q z)) with hψ
  have mφ : Monotone φ := fun x y h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hp h))
  have mχ : Monotone χ := fun x y h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hq h))
  have hφ1 (z) : 1 ≤ φ z := by
    rw [hφ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (hp0 z))
  have hχ1 (z) : 1 ≤ χ z := by
    rw [hχ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (hq0 z))
  have hφa (z) : φ z ≤ ENNReal.ofReal (Real.exp a) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hpa z))
  have hχb (z) : χ z ≤ ENNReal.ofReal (Real.exp b) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hqb z))
  have hχψ (z) : χ z * ψ z = 1 := by
    rw [hχ, hψ, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  have hφψ : (fun z => ENNReal.ofReal (Real.exp (p z - q z))) = fun z => φ z * ψ z := by
    funext z; rw [hφ, hψ, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_eq_add_neg]
  -- the kernel with the decreasing part of the weight
  let k₃ : ℝ → ℝ → ℝ := fun z y => Real.exp (-q z) * k₂ z y
  have h₃ : StrictTotPos k₃ := by
    have := h₂.scale (f := fun z => Real.exp (-q z)) (g := fun _ => 1) (fun _ => Real.exp_pos _) (fun _ => one_pos)
      strictMono_id strictMono_id
    have h2 : StrictTotPos fun z y => Real.exp (-q z) * k₂ z y := by simpa using this
    exact h2
  have m₃ : Measurable fun p : ℝ × ℝ => k₃ p.1 p.2 :=
    ((Real.measurable_exp.comp hq.measurable.neg).comp measurable_fst).mul m₂
  have hdet {l : ℕ} (Z A : Fin l → ℝ) : ordDet k₃ Z A = prodWeight ψ Z * ordDet k₂ Z A := by
    by_cases h : StrictMono Z ∧ StrictMono A
    · rw [ordDet_of_strictMono _ h.1 h.2, ordDet_of_strictMono _ h.1 h.2, prodWeight,
        ← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le), ← Matrix.det_mul_column]
      congr 2
    · rw [ordDet_eq_zero _ h, ordDet_eq_zero _ h, mul_zero]
  have hmass {l : ℕ} (A B : Fin l → ℝ) (v : ℝ → ℝ≥0∞) :
      oneMass k₁ k₃ A B (prodWeight v) = oneMass k₁ k₂ A B (prodWeight fun z => v z * ψ z) := by
    refine lintegral_congr fun Z => ?_
    simp only [oneDensity, hdet, prodWeight, Finset.prod_mul_distrib]; ring
  have hone {l : ℕ} (A B : Fin l → ℝ) : oneMass k₁ k₃ A B (fun _ => 1) = oneMass k₁ k₂ A B (prodWeight ψ) := by
    refine lintegral_congr fun Z => ?_
    simp only [oneDensity, hdet]; ring
  have hχm {l : ℕ} (A B : Fin l → ℝ) : oneMass k₁ k₃ A B (prodWeight χ) = oneMass k₁ k₂ A B (fun _ => 1) := by
    rw [hmass]; simp [hχψ, prodWeight, oneMass]
  have a1 := oneMass_insert_le m₁ m₃ h₁ h₃ hX hY mφ.measurable mφ hφa
  have a2 := oneMass_le_insert m₁ m₃ h₁ h₃ hX2 hY2 mφ.measurable mφ hφ1
  have b1 := oneMass_insert_le m₁ m₃ h₁ h₃ hX hY mχ.measurable mχ hχb
  have b2 := oneMass_le_insert m₁ m₃ h₁ h₃ hX2 hY2 mχ.measurable mχ hχ1
  rw [hmass, hmass, hone, hone] at a1 a2
  rw [hχm, hχm, hone, hone] at b1 b2
  -- the masses with the decreasing part are positive and finite
  have hψ1 (z) : ψ z ≤ 1 := by
    rw [hψ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (neg_nonpos.2 (hq0 z)))
  have hψb (z) : ENNReal.ofReal (Real.exp (-b)) ≤ ψ z := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hqb z)))
  have hfin {l : ℕ} (A B : Fin l → ℝ) (h : oneMass k₁ k₂ A B (fun _ => 1) ≠ ⊤) : oneMass k₁ k₂ A B (prodWeight ψ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top h (lintegral_mono fun Z => mul_le_mul_left ?_ _)
    exact Finset.prod_le_one' fun i _ => hψ1 _
  have hpos {l : ℕ} (A B : Fin l → ℝ) (h : oneMass k₁ k₂ A B (fun _ => 1) ≠ 0) : oneMass k₁ k₂ A B (prodWeight ψ) ≠ 0 := by
    have h2 : ENNReal.ofReal (Real.exp (-b)) ^ l * oneMass k₁ k₂ A B (fun _ => 1) ≤ oneMass k₁ k₂ A B (prodWeight ψ) := by
      rw [oneMass, oneMass, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      refine lintegral_mono fun Z => ?_
      rw [one_mul]
      refine mul_le_mul_left ?_ _
      calc ENNReal.ofReal (Real.exp (-b)) ^ l = ∏ _i : Fin l, ENNReal.ofReal (Real.exp (-b)) := by simp
        _ ≤ _ := Finset.prod_le_prod fun i _ => hψb _
    refine (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ ?_) h)) h2).ne'
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [hφψ]
  set Φ := oneMass k₁ k₂ X Y (prodWeight fun z => φ z * ψ z)
  set Φ' := oneMass k₁ k₂ X' Y' (prodWeight fun z => φ z * ψ z)
  set S := oneMass k₁ k₂ X Y (prodWeight ψ)
  set S' := oneMass k₁ k₂ X' Y' (prodWeight ψ)
  set O := oneMass k₁ k₂ X Y (fun _ => 1)
  set O' := oneMass k₁ k₂ X' Y' (fun _ => 1)
  have hS0 : S ≠ 0 := hpos _ _ hf0
  have hSt : S ≠ ⊤ := hfin _ _ hf
  have hS0' : S' ≠ 0 := hpos _ _ hf0'
  have hSt' : S' ≠ ⊤ := hfin _ _ hf'
  constructor
  · refine (ENNReal.mul_le_mul_iff_left hS0 hSt).1 ?_
    calc Φ' * O * S = (Φ' * S) * O := by ring
      _ ≤ (ENNReal.ofReal (Real.exp a) * (S' * Φ)) * O := by gcongr
      _ = ENNReal.ofReal (Real.exp a) * Φ * (O * S') := by ring
      _ ≤ ENNReal.ofReal (Real.exp a) * Φ * (S * O') := by gcongr
      _ = _ := by ring
  · refine (ENNReal.mul_le_mul_iff_left hS0' hSt').1 ?_
    calc Φ * O' * S' = (Φ * S') * O' := by ring
      _ ≤ (S * Φ') * O' := by gcongr
      _ = Φ' * (O' * S) := by ring
      _ ≤ Φ' * (ENNReal.ofReal (Real.exp b) * (S' * O)) := by gcongr
      _ = _ := by ring

end

section
variable {t : ℕ → ℝ} (ht : IsMesh t) {w : ℕ → ℝ → ℝ} {B : ℝ} (hw : ∀ j, IsMeshWeight (w j) B)
include ht hw

/-- the comparison for the laws at one mesh time -/
theorem abs_log_integral_sub_le (j : ℕ) {X Y : Fin n → ℝ} {X' Y' : Fin (n + 1) → ℝ} (sX : StrictMono X) (sY : StrictMono Y)
    (sX' : StrictMono X') (sY' : StrictMono Y') (hX : ∀ i : Fin n, X' i.castSucc ≤ X i)
    (hY : ∀ i : Fin n, Y' i.castSucc ≤ Y i) (hX2 : ∀ i : Fin n, X i ≤ X' i.succ) (hY2 : ∀ i : Fin n, Y i ≤ Y' i.succ)
    {p q : ℝ → ℝ} (hp : Monotone p) (hq : Monotone q) {V c : ℝ} (hp0 : ∀ z, 0 ≤ p z) (hpa : ∀ z, p z ≤ V)
    (hq0 : ∀ z, 0 ≤ q z) (hqb : ∀ z, q z ≤ V) (hcont : Continuous fun z => c + p z - q z) :
    |Real.log (∫ Z, ∏ i, Real.exp (c + p (Z i) - q (Z i)) ∂stepLaw t w j X' Y') -
      Real.log (∫ Z, ∏ i, Real.exp (c + p (Z i) - q (Z i)) ∂stepLaw t w j X Y)| ≤ |c| + V := by
  have hc' : Continuous fun z => p z - q z := by
    refine (hcont.sub (continuous_const (y := c))).congr fun z => ?_
    change c + p z - q z - c = p z - q z
    ring
  have hv : IsMeshWeight (fun z => Real.exp (p z - q z)) (Real.exp V) :=
    ⟨Real.continuous_exp.comp hc', fun z => Real.exp_pos _, fun z => Real.exp_le_exp.2 (by linarith [hpa z, hq0 z])⟩
  have h := oneMass_compare (measurable_heatPair (sub_pos.2 (ht.mem j).2)) (measurable_meshLeft ht hw j)
    (strictTotPos_heatPair (sub_pos.2 (ht.mem j).2)) (meshLeft_spec ht hw j).1 hX hY hX2 hY2 hp hq hp0 hpa hq0 hqb
  have hdc (l : ℕ) (Z : Fin l → ℝ) : ∏ i, Real.exp (c + p (Z i) - q (Z i)) = Real.exp c ^ l * ∏ i, Real.exp (p (Z i) - q (Z i)) := by
    simp only [add_sub_assoc, Real.exp_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hposI {l : ℕ} {A B : Fin l → ℝ} (hA : StrictMono A) (hB : StrictMono B) :
      0 < ∫ Z, ∏ i, Real.exp (p (Z i) - q (Z i)) ∂stepLaw t w j A B := by
    have := isProbabilityMeasure_stepLaw ht hw j hA hB
    refine (integral_pos_iff_support_of_nonneg (fun Z => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
      (integrable_prod_weight ht hw j hA hB (v := fun z => Real.exp (p z - q z)) hv)).2 ?_
    have : Function.support (fun Z : Fin l → ℝ => ∏ i, Real.exp (p (Z i) - q (Z i))) = univ :=
      Function.support_eq_univ fun Z => (Finset.prod_pos fun i _ => Real.exp_pos _).ne'
    rw [this]; simp
  have hlog {l : ℕ} {A B : Fin l → ℝ} (hA : StrictMono A) (hB : StrictMono B) :
      Real.log (∫ Z, ∏ i, Real.exp (c + p (Z i) - q (Z i)) ∂stepLaw t w j A B) =
        l * c + Real.log (∫ Z, ∏ i, Real.exp (p (Z i) - q (Z i)) ∂stepLaw t w j A B) := by
    simp only [hdc]
    rw [integral_const_mul, Real.log_mul (pow_pos (Real.exp_pos _) _).ne' (hposI hA hB).ne', Real.log_pow, Real.log_exp]
  rw [oneMass_step_one ht hw, oneMass_step_one ht hw] at h
  obtain ⟨e1, e2⟩ := h (ordDet_ne_top _ _ _) (ordDet_ne_zero (meshKernel_spec ht hw j).1 sX sY) (ordDet_ne_top _ _ _)
    (ordDet_ne_zero (meshKernel_spec ht hw j).1 sX' sY')
  rw [hlog sX' sY', hlog sX sY]
  have hI := hposI sX sY
  have hI' := hposI sX' sY'
  have i1 := integral_prod_weight ht hw j (X := X) (Y := Y) (v := fun z => Real.exp (p z - q z)) hv
  have i2 := integral_prod_weight ht hw j (X := X') (Y := Y') (v := fun z => Real.exp (p z - q z)) hv
  set I := ∫ Z, ∏ i, Real.exp (p (Z i) - q (Z i)) ∂stepLaw t w j X Y
  set I' := ∫ Z, ∏ i, Real.exp (p (Z i) - q (Z i)) ∂stepLaw t w j X' Y'
  set F := oneMass (heatPair (1 - t j)) (meshLeft t w j) X Y (prodWeight fun z => ENNReal.ofReal (Real.exp (p z - q z)))
  set F' := oneMass (heatPair (1 - t j)) (meshLeft t w j) X' Y' (prodWeight fun z => ENNReal.ofReal (Real.exp (p z - q z)))
  have hO := meshKernel_det_pos ht hw j sX sY
  have hO' := meshKernel_det_pos ht hw j sX' sY'
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv] at i1 i2
  have hF : 0 < F.toReal := by
    by_contra hh; have h0 : F.toReal = 0 := le_antisymm (not_lt.1 hh) ENNReal.toReal_nonneg
    rw [h0, mul_zero] at i1; exact hI.ne' i1
  have hF' : 0 < F'.toReal := by
    by_contra hh; have h0 : F'.toReal = 0 := le_antisymm (not_lt.1 hh) ENNReal.toReal_nonneg
    rw [h0, mul_zero] at i2; exact hI'.ne' i2
  have hFt : F ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hF).2.ne
  have hFt' : F' ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hF').2.ne
  have r1 := ENNReal.toReal_mono (by finiteness [ordDet_ne_top (meshKernel t w j) X' Y']) e1
  have r2 := ENNReal.toReal_mono (by finiteness [ordDet_ne_top (meshKernel t w j) X Y]) e2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at r1 r2
  set O := (ordDet (meshKernel t w j) X Y).toReal
  set O' := (ordDet (meshKernel t w j) X' Y').toReal
  have f1 : I' ≤ Real.exp V * I := by
    rw [i1, i2, inv_mul_eq_div, inv_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ hO' hO]
    linarith
  have f2 : I ≤ Real.exp V * I' := by
    rw [i1, i2, inv_mul_eq_div, inv_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ hO hO']
    linarith
  have g1 := Real.log_le_log hI' f1
  have g2 := Real.log_le_log hI f2
  rw [Real.log_mul (Real.exp_pos _).ne' hI.ne', Real.log_exp] at g1
  rw [Real.log_mul (Real.exp_pos _).ne' hI'.ne', Real.log_exp] at g2
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [neg_abs_le c, le_abs_self c]

end
end SGF
