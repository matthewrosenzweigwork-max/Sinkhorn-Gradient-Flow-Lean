module
public import SinkhornGradientFlow.Comparison.OneTime
public import SinkhornGradientFlow.Comparison.HeatSemigroup
import SinkhornGradientFlow.Determinants.StrictTotalPositivity
import Mathlib.Tactic

/-! # Tails of ordered free bridges

Appendix A.2 (`sc:bridge`) of the manuscript, lines 11395–11560. The extreme points are compared with those for the
equally spaced endpoints `L + i / n`, for which the determinants are Vandermonde products. This replaces the limit of
coalescing endpoints and the Hermite ensemble, and gives the constant `e^{2 n log n}` in place of `e^{C n}`. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace SGF
variable {n : ℕ}

/-- `L + i h` -/
@[expose] noncomputable def spaced (L h : ℝ) (m : ℕ) : Fin m → ℝ := fun i => L + (i : ℕ) * h

theorem spaced_strictMono (L : ℝ) {h : ℝ} (hh : 0 < h) (m : ℕ) : StrictMono (spaced L h m) := fun i j hij => by
  have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  simp only [spaced]; nlinarith

theorem spaced_succ (L h : ℝ) (m : ℕ) : spaced L h (m + 1) = Fin.snoc (spaced L h m) (L + m * h) := by
  funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [spaced]

/-- the determinant for equally spaced endpoints -/
theorem det_spaced (L h : ℝ) (m : ℕ) : (Matrix.of fun i j => heatPair 1 (spaced L h m i) (spaced L h m j)).det =
    (∏ i : Fin m, ((√(2 * Real.pi))⁻¹ * Real.exp (-((i : ℕ) * h) ^ 2))) *
      (Matrix.vandermonde fun i : Fin m => Real.exp (h ^ 2) ^ (i : ℕ)).det := by
  have e : (Matrix.of fun i j => heatPair 1 (spaced L h m i) (spaced L h m j)) =
      Matrix.of fun i j : Fin m => ((√(2 * Real.pi))⁻¹ * Real.exp (-((i : ℕ) * h) ^ 2 / 2)) *
        (Matrix.of fun i j : Fin m => Real.exp (-((j : ℕ) * h) ^ 2 / 2) *
          Matrix.vandermonde (fun i : Fin m => Real.exp (h ^ 2) ^ (i : ℕ)) i j) i j := by
    ext i j
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, heatPair, heatKernel, spaced, mul_one]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [e, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- the quotient of consecutive determinants is bounded below -/
theorem det_spaced_succ_ge (L : ℝ) {h : ℝ} (hh : 0 < h) (m : ℕ) (hm : m * h ≤ 1) :
    (Matrix.of fun i j => heatPair 1 (spaced L h m i) (spaced L h m j)).det * ((√(2 * Real.pi))⁻¹ * (Real.exp (-1) * (h ^ 2) ^ m)) ≤
      (Matrix.of fun i j => heatPair 1 (spaced L h (m + 1) i) (spaced L h (m + 1) j)).det := by
  set q := Real.exp (h ^ 2) with hq
  have hq1 : 1 < q := Real.one_lt_exp_iff.2 (by positivity)
  have hqh : h ^ 2 ≤ q - 1 := by linarith [Real.add_one_le_exp (h ^ 2)]
  rw [det_spaced, det_spaced, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have e0 : (fun i : Fin (m + 1) => q ^ (i : ℕ)) = Fin.cons 1 fun i : Fin m => q * q ^ (i : ℕ) := by
    funext i; refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [pow_succ']
  have mono : StrictMono fun i : Fin m => q ^ (i : ℕ) := fun i j hij => pow_lt_pow_right₀ hq1 hij
  have hv0 : 0 ≤ (Matrix.vandermonde fun i : Fin m => q ^ (i : ℕ)).det := (vandermonde_pos mono).le
  have h1 : (Matrix.vandermonde fun i : Fin m => q ^ (i : ℕ)).det * (h ^ 2) ^ m ≤
      (Matrix.vandermonde fun i : Fin (m + 1) => q ^ (i : ℕ)).det := by
    rw [e0, Matrix.det_vandermonde (Fin.cons 1 fun i : Fin m => q * q ^ (i : ℕ) : Fin (m + 1) → ℝ), Fin.prod_univ_succ]
    have e1 : ∏ j ∈ Finset.Ioi (0 : Fin (m + 1)), ((Fin.cons 1 fun i : Fin m => q * q ^ (i : ℕ) : Fin (m + 1) → ℝ) j - (Fin.cons 1 fun i : Fin m => q * q ^ (i : ℕ) : Fin (m + 1) → ℝ) 0) =
        ∏ i : Fin m, (q * q ^ (i : ℕ) - 1) := by simp [Fin.prod_Ioi_zero]
    have e2 : ∏ i : Fin m, ∏ j ∈ Finset.Ioi i.succ, ((Fin.cons 1 fun i : Fin m => q * q ^ (i : ℕ) : Fin (m + 1) → ℝ) j - (Fin.cons 1 fun i : Fin m => q * q ^ (i : ℕ) : Fin (m + 1) → ℝ) i.succ) =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (q * q ^ (j : ℕ) - q * q ^ (i : ℕ)) := by simp [Fin.prod_Ioi_succ]
    rw [e1, e2, Matrix.det_vandermonde, mul_comm]
    have h2 : (h ^ 2) ^ m ≤ ∏ i : Fin m, (q * q ^ (i : ℕ) - 1) := by
      calc (h ^ 2) ^ m = ∏ _i : Fin m, h ^ 2 := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
          have : 1 ≤ q ^ (i : ℕ) := one_le_pow₀ hq1.le
          nlinarith
    have h3 : ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (q ^ (j : ℕ) - q ^ (i : ℕ)) ≤
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (q * q ^ (j : ℕ) - q * q ^ (i : ℕ)) := by
      have hp (i j : Fin m) (hj : j ∈ Finset.Ioi i) : 0 < q ^ (j : ℕ) - q ^ (i : ℕ) := sub_pos.2 (mono (Finset.mem_Ioi.1 hj))
      refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j hj => (hp i j hj).le) fun i _ =>
        Finset.prod_le_prod₀ (fun j hj => (hp i j hj).le) fun j hj => ?_
      nlinarith [hp i j hj]
    exact mul_le_mul h2 h3 (by rw [← Matrix.det_vandermonde]; exact hv0) (Finset.prod_nonneg fun i _ => by
      have : 1 ≤ q ^ (i : ℕ) := one_le_pow₀ hq1.le
      nlinarith)
  have h4 : Real.exp (-1) ≤ Real.exp (-(m * h) ^ 2) := by
    refine Real.exp_le_exp.2 (neg_le_neg (pow_le_one₀ (by positivity) hm))
  set P := ∏ i : Fin m, ((√(2 * Real.pi))⁻¹ * Real.exp (-((i : ℕ) * h) ^ 2))
  have hP : 0 ≤ P := Finset.prod_nonneg fun i _ => by positivity
  set c := (√(2 * Real.pi))⁻¹
  have hc : 0 ≤ c := by positivity
  calc _ = (P * (c * Real.exp (-1))) * ((Matrix.vandermonde fun i : Fin m => q ^ (i : ℕ)).det * (h ^ 2) ^ m) := by ring
    _ ≤ (P * (c * Real.exp (-(m * h) ^ 2))) * (Matrix.vandermonde fun i : Fin (m + 1) => q ^ (i : ℕ)).det := by
        gcongr
    _ = _ := by ring

/-- `e^{(u - a)₊² / 2}` -/
@[expose] noncomputable def tailFun (a u : ℝ) : ℝ := Real.exp (max (u - a) 0 ^ 2 / 2)

theorem tailFun_mono (a : ℝ) : Monotone (tailFun a) := fun u v h => by
  unfold tailFun
  have h1 : max (u - a) 0 ≤ max (v - a) 0 := max_le_max (by linarith) le_rfl
  have : 0 ≤ max (u - a) 0 := le_max_right _ _
  gcongr

theorem continuous_tailFun (a : ℝ) : Continuous (tailFun a) := by unfold tailFun; fun_prop

theorem lintegral_tailFun_le {σ a x : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) (hx : x ≤ a) :
    ∫⁻ ζ, ENNReal.ofReal (tailFun a ζ) * ENNReal.ofReal (heatPair σ ζ x) ≤ 2 := by
  have h1 (ζ : ℝ) : tailFun a ζ * heatPair σ ζ x ≤ √2 * heatPair (2 * σ) ζ x := by
    have h2 : max (ζ - a) 0 ^ 2 ≤ (ζ - x) ^ 2 := by
      rcases le_total (ζ - a) 0 with h | h
      · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left h]; exact pow_le_pow_left₀ h (by linarith) 2
    have h3 : √(2 * Real.pi * (2 * σ)) = √2 * √(2 * Real.pi * σ) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
    have h4 : tailFun a ζ * Real.exp (-(ζ - x) ^ 2 / (2 * σ)) ≤ Real.exp (-(ζ - x) ^ 2 / (2 * (2 * σ))) := by
      rw [tailFun, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h5 : (ζ - x) ^ 2 / 2 ≤ (ζ - x) ^ 2 / (4 * σ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have h6 : -(ζ - x) ^ 2 / (2 * σ) = -(2 * ((ζ - x) ^ 2 / (4 * σ))) := by field_simp; ring
      have h7 : -(ζ - x) ^ 2 / (2 * (2 * σ)) = -((ζ - x) ^ 2 / (4 * σ)) := by field_simp; ring
      rw [h6, h7]
      linarith
    simp only [heatPair, heatKernel]
    rw [h3, mul_inv]
    have : √2 * ((√2)⁻¹ * (√(2 * Real.pi * σ))⁻¹ * Real.exp (-(ζ - x) ^ 2 / (2 * (2 * σ)))) =
        (√(2 * Real.pi * σ))⁻¹ * Real.exp (-(ζ - x) ^ 2 / (2 * (2 * σ))) := by field_simp
    rw [this]
    calc _ = (√(2 * Real.pi * σ))⁻¹ * (tailFun a ζ * Real.exp (-(ζ - x) ^ 2 / (2 * σ))) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∫⁻ ζ, ENNReal.ofReal (√2 * heatPair (2 * σ) ζ x) := lintegral_mono fun ζ => by
        rw [← ENNReal.ofReal_mul (show 0 ≤ tailFun a ζ from (Real.exp_pos _).le)]; exact ENNReal.ofReal_le_ofReal (h1 ζ)
    _ = ENNReal.ofReal √2 := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_heatPair (by positivity) x).const_mul _)
          (.of_forall fun ζ => mul_nonneg (by positivity) (heatPair_pos (by positivity) _ _).le), integral_const_mul,
          integral_heatPair (by positivity), mul_one]
    _ ≤ 2 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)

theorem measurable_heatPair {t : ℝ} (ht : 0 < t) : Measurable fun p : ℝ × ℝ => heatPair t p.1 p.2 :=
  (gaussianBounded_heatPair ht).1.measurable

section
variable {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
include h0 h1

theorem oneMass_heat_one (X Y : Fin n → ℝ) :
    oneMass (heatPair (1 - t)) (heatPair t) X Y (fun _ => 1) = ordDet (heatPair 1) X Y := by
  have h1' : 0 < 1 - t := sub_pos.2 h1
  simp only [oneMass, one_mul, oneDensity]
  rw [lintegral_ordDet_mul_ordDet (strictTotPos_heatPair h1') (strictTotPos_heatPair h0) (gaussianBounded_heatPair h1')
    (gaussianBounded_heatPair h0), kernelComp_heatPair h1' h0, sub_add_cancel]

/-- the top point for the equally spaced endpoints -/
theorem oneMass_spaced_le (L : ℝ) {h : ℝ} (hh : 0 < h) (m : ℕ) (hm : m * h ≤ 1) :
    oneMass (heatPair (1 - t)) (heatPair t) (spaced L h (m + 1)) (spaced L h (m + 1))
        (fun Z => ENNReal.ofReal (tailFun (L + 1) (Z (Fin.last m)))) ≤
      ENNReal.ofReal (2 * (√(2 * Real.pi))⁻¹) * ordDet (heatPair 1) (spaced L h m) (spaced L h m) := by
  have h1' : 0 < 1 - t := sub_pos.2 h1
  have m₁ := measurable_heatPair h1'
  have m₂ := measurable_heatPair h0
  have hg : Measurable fun u => ENNReal.ofReal (tailFun (L + 1) u) := (continuous_tailFun _).measurable.ennreal_ofReal
  have hgl : Measurable fun Z : Fin (m + 1) → ℝ => ENNReal.ofReal (tailFun (L + 1) (Z (Fin.last m))) :=
    hg.comp (measurable_pi_apply _)
  rw [oneMass_snoc m₁ m₂ _ _ hgl, spaced_succ]
  set X := spaced L h m
  set x := L + m * h with hx
  have hxL : x ≤ L + 1 := by rw [hx]; linarith
  set σ := (1 - t) * t / ((1 - t) + t) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 / 4 := by rw [hσ, sub_add_cancel, div_one]; nlinarith [sq_nonneg (2 * t - 1)]
  have hk : ∀ ζ, heatPair (1 - t) x ζ * heatPair t ζ x = (√(2 * Real.pi))⁻¹ * heatPair σ ζ x := fun ζ => by
    rw [heatPair_mul h1' h0, sub_add_cancel]
    congr 1
    · simp [heatPair, heatKernel]
    · rw [hσ, sub_add_cancel]; congr 1; rw [div_one]; ring
  have hb (Z : Fin m → ℝ) (ζ : ℝ) : ENNReal.ofReal (tailFun (L + 1) ((Fin.snoc Z ζ : Fin (m + 1) → ℝ) (Fin.last m))) *
      oneDensity (heatPair (1 - t)) (heatPair t) (Fin.snoc X x) (Fin.snoc X x) (Fin.snoc Z ζ) ≤
      (ENNReal.ofReal (√(2 * Real.pi))⁻¹ * oneDensity (heatPair (1 - t)) (heatPair t) X X Z) *
        (ENNReal.ofReal (tailFun (L + 1) ζ) * ENNReal.ofReal (heatPair σ ζ x)) := by
    have e1 := (strictTotPos_heatPair h1').ordDet_snoc_le X Z x ζ
    have e2 := (strictTotPos_heatPair h0).ordDet_snoc_le Z X ζ x
    rw [Fin.snoc_last, oneDensity]
    calc _ ≤ ENNReal.ofReal (tailFun (L + 1) ζ) * ((ordDet (heatPair (1 - t)) X Z * ENNReal.ofReal (heatPair (1 - t) x ζ)) *
          (ordDet (heatPair t) Z X * ENNReal.ofReal (heatPair t ζ x))) := by gcongr
      _ = ENNReal.ofReal (tailFun (L + 1) ζ) * oneDensity (heatPair (1 - t)) (heatPair t) X X Z *
          (ENNReal.ofReal (heatPair (1 - t) x ζ) * ENNReal.ofReal (heatPair t ζ x)) := by rw [oneDensity]; ring
      _ = _ := by
          rw [← ENNReal.ofReal_mul (heatPair_pos h1' _ _).le, hk, ENNReal.ofReal_mul (by positivity)]; ring
  have hin : Measurable fun ζ => ENNReal.ofReal (tailFun (L + 1) ζ) * ENNReal.ofReal (heatPair σ ζ x) :=
    hg.mul ((gaussianBounded_heatPair hσ0).continuous_left x).measurable.ennreal_ofReal
  calc _ ≤ ∫⁻ Z : Fin m → ℝ, (ENNReal.ofReal (√(2 * Real.pi))⁻¹ * oneDensity (heatPair (1 - t)) (heatPair t) X X Z) * 2 := by
        refine lintegral_mono fun Z => ?_
        refine (lintegral_mono fun ζ => hb Z ζ).trans ?_
        rw [lintegral_const_mul _ hin]
        gcongr
        exact lintegral_tailFun_le hσ0 hσ1 hxL
    _ = _ := by
        have hd := measurable_oneDensity (n := m) m₁ m₂ X X
        rw [lintegral_mul_const _ (hd.const_mul _), lintegral_const_mul _ hd, ← oneMass_heat_one h0 h1 X X]
        simp only [oneMass, one_mul]
        rw [ENNReal.ofReal_mul (by norm_num)]
        norm_num
        ring

/-- the constant of the tail estimate -/
theorem oneMass_last_le {L : ℝ} {m N : ℕ} (hmN : m < N) {X Y : Fin (m + 1) → ℝ} (hX : StrictMono X) (hY : StrictMono Y)
    (hXL : ∀ i, X i ≤ L) (hYL : ∀ i, Y i ≤ L) :
    oneMass (heatPair (1 - t)) (heatPair t) X Y (fun Z => ENNReal.ofReal (tailFun (L + 1) (Z (Fin.last m)))) ≤
      ENNReal.ofReal (2 * Real.exp 1 * (N : ℝ) ^ (2 * N)) * ordDet (heatPair 1) X Y := by
  have h1' : 0 < 1 - t := sub_pos.2 h1
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le m).trans_lt hmN
  set h : ℝ := (N : ℝ)⁻¹ with hhd
  have hh : 0 < h := inv_pos.2 hN
  have hm : m * h ≤ 1 := by
    rw [hhd, ← div_eq_mul_inv, div_le_one hN]; exact_mod_cast hmN.le
  set X' := spaced L h (m + 1) with hX'
  have hsm := spaced_strictMono L hh (m + 1)
  have hsm0 := spaced_strictMono L hh m
  have hle {A : Fin (m + 1) → ℝ} (hA : ∀ i, A i ≤ L) : A ≤ X' := fun i => (hA i).trans (by
    simp only [hX', spaced]; have : 0 ≤ ((i : ℕ) : ℝ) * h := by positivity
    linarith)
  have hg : Measurable fun Z : Fin (m + 1) → ℝ => ENNReal.ofReal (tailFun (L + 1) (Z (Fin.last m))) :=
    (continuous_tailFun _).measurable.ennreal_ofReal.comp (measurable_pi_apply _)
  have h2 := oneMass_mono_endpoints (measurable_heatPair h1') (measurable_heatPair h0) (strictTotPos_heatPair h1')
    (strictTotPos_heatPair h0) (hle hXL) (hle hYL) hg fun Z W hZW => ENNReal.ofReal_le_ofReal (tailFun_mono _ (hZW _))
  rw [oneMass_heat_one h0 h1, oneMass_heat_one h0 h1] at h2
  have h3 := oneMass_spaced_le h0 h1 L hh m hm
  have hp1 := strictTotPos_heatPair one_pos (m + 1) _ _ hsm hsm
  have hp0 := strictTotPos_heatPair one_pos m _ _ hsm0 hsm0
  -- the two determinants for equally spaced endpoints
  have h4 : ENNReal.ofReal (2 * (√(2 * Real.pi))⁻¹) * ordDet (heatPair 1) (spaced L h m) (spaced L h m) ≤
      ENNReal.ofReal (2 * Real.exp 1 * (N : ℝ) ^ (2 * N)) * ordDet (heatPair 1) X' X' := by
    rw [ordDet_of_strictMono _ hsm0 hsm0, ordDet_of_strictMono _ hsm hsm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := det_spaced_succ_ge L hh m hm
    have h6 : 1 ≤ (N : ℝ) ^ (2 * N) * (h ^ 2) ^ m := by
      have h7 : (h ^ 2) ^ N ≤ (h ^ 2) ^ m := by
        refine pow_le_pow_of_le_one (by positivity) ?_ hmN.le
        have : h ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by lia))
        exact pow_le_one₀ hh.le this
      have h8 : (N : ℝ) ^ (2 * N) * (h ^ 2) ^ N = 1 := by
        rw [pow_mul, ← mul_pow, ← mul_pow, hhd, mul_inv_cancel₀ hN.ne', one_pow, one_pow]
      calc (1 : ℝ) = (N : ℝ) ^ (2 * N) * (h ^ 2) ^ N := h8.symm
        _ ≤ _ := by gcongr
    set d0 := (Matrix.of fun i j => heatPair 1 (spaced L h m i) (spaced L h m j)).det
    set c := (√(2 * Real.pi))⁻¹
    have hc : 0 ≤ c := by positivity
    calc 2 * c * d0 ≤ 2 * c * d0 * ((N : ℝ) ^ (2 * N) * (h ^ 2) ^ m) := le_mul_of_one_le_right (by positivity) h6
      _ = 2 * Real.exp 1 * (N : ℝ) ^ (2 * N) * (d0 * (c * (Real.exp (-1) * (h ^ 2) ^ m))) := by
          rw [Real.exp_neg]; field_simp
      _ ≤ _ := by gcongr
  have hne : ordDet (heatPair 1) X' X' ≠ 0 := by
    rw [ordDet_of_strictMono _ hsm hsm]; exact (ENNReal.ofReal_pos.2 hp1).ne'
  have hnt : ordDet (heatPair 1) X' X' ≠ ⊤ := by rw [ordDet_of_strictMono _ hsm hsm]; exact ENNReal.ofReal_ne_top
  have h9 := h2.trans (mul_le_mul_right (h3.trans h4) _)
  rw [← mul_assoc] at h9
  refine (ENNReal.mul_le_mul_iff_left hne hnt).1 (h9.trans (le_of_eq ?_))
  ring

end
end SGF
