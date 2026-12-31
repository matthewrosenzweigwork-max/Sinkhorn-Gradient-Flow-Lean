module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.Basis
public import SinkhornGradientFlow.Slow.DampedCalc
import SinkhornGradientFlow.Slow.Gram
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Slow.PowerMoments
import SinkhornGradientFlow.Slow.MomentLipschitz

/-! # Proposition C.11: the damped field as a polynomial in the position with coefficients (l. 18229–18236) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the projection of a value to the interval of radius `R` about `F` -/
def clipF (D : Data J e e') (R : ℝ) (j : Fin D.S.n × Fin D.S'.n) (x : ℝ) : ℝ := nodeF D.h D.S D.S' j + max (-R) (min R (x - nodeF D.h D.S D.S' j))

theorem clipF_near {R : ℝ} (hR : 0 ≤ R) (j : Fin D.S.n × Fin D.S'.n) (x : ℝ) : |D.clipF R j x - nodeF D.h D.S D.S' j| ≤ R := by
  rw [clipF, add_sub_cancel_left, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clipF_eq {R : ℝ} {j : Fin D.S.n × Fin D.S'.n} {x : ℝ} (h : |x - nodeF D.h D.S D.S' j| ≤ R) : D.clipF R j x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [clipF, min_eq_right h2, max_eq_right h1, add_sub_cancel]

theorem clipF_lipschitz (R : ℝ) (j : Fin D.S.n × Fin D.S'.n) (x y : ℝ) : |D.clipF R j x - D.clipF R j y| ≤ |x - y| := by
  rw [clipF, clipF, add_sub_add_left_eq_sub]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_sub_cancel_right]

theorem continuous_clipF (R : ℝ) : Continuous fun p : (Fin D.S.n × Fin D.S'.n) × ℝ => D.clipF R p.1 p.2 :=
  continuous_prod_of_discrete_left.2 fun j => by unfold clipF; fun_prop

variable (s : D.Selection)

/-- the damped field at a label as a function of its position, with given coefficients -/
def fieldPoly (c : Ix J e e' → ℝ) (θ : s.idxR → ℝ) (j : Fin D.S.n × Fin D.S'.n) (x : ℝ) : ℝ :=
  ∑ α ∈ orders J e e' 49 49, (2 * D.dF α - c α) / fact α * dLast α (D.at' j x) - ∑ γ : s.idxR, θ γ * dLast (γ : Ix J e e') (D.at' j x)

theorem Space.g_poly (Λ : D.Space) (H : Λ.Ω → ℝ) (w : Λ.Ω) : Λ.g s H w = fieldPoly s (Λ.dAt H) (Λ.theta s H) (Λ.lab w).1 (H w) := Λ.g_eq s H w

theorem continuous_fieldPoly (c : Ix J e e' → ℝ) (θ : s.idxR → ℝ) : Continuous fun p : (Fin D.S.n × Fin D.S'.n) × ℝ => fieldPoly s c θ p.1 p.2 :=
  continuous_prod_of_discrete_left.2 fun j => by
    have h : ∀ α : Ix J e e', Continuous fun x => dLast α (D.at' j x) := fun α => (continuous_id.pow (hPart α - 1)).const_mul (hPart α * D.siteVal (zPart α) j)
    exact (continuous_finsetSum _ fun α _ => (h α).const_mul _).sub (continuous_finsetSum _ fun γ _ => (h γ).const_mul _)

omit [NeZero J] in
theorem abs_sum_mul_le {A : Type*} (I : Finset A) {a b : A → ℝ} {U V : ℝ} (hU : 0 ≤ U) (ha : ∀ i ∈ I, |a i| ≤ U) (hb : ∀ i ∈ I, |b i| ≤ V) : |∑ i ∈ I, a i * b i| ≤ I.card * (U * V) := by
  rw [← nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_)
  rw [abs_mul]; exact mul_le_mul (ha i hi) (hb i hi) (abs_nonneg _) hU

omit [NeZero J] in
theorem abs_sum_mul_sub_le {A : Type*} (I : Finset A) {a a' b b' : A → ℝ} {U V u v : ℝ} (ha : ∀ i ∈ I, |a i| ≤ U) (hb : ∀ i ∈ I, |b' i| ≤ V)
    (hda : ∀ i ∈ I, |a i - a' i| ≤ u) (hdb : ∀ i ∈ I, |b i - b' i| ≤ v) : |∑ i ∈ I, a i * b i - ∑ i ∈ I, a' i * b' i| ≤ I.card * (U * v + u * V) := by
  rw [← nsmul_eq_mul, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => abs_mul_sub_mul_le (ha i hi) (hb i hi) (hda i hi) (hdb i hi))

/-- the columns near `F` at a single value -/
theorem exists_dLast_near (D : Data J e e') {R : ℝ} (hR : 0 ≤ R) : ∃ L : ℝ, 0 ≤ L ∧ ∀ α : Ix J e e', Finsupp.degree α ≤ 49 → ∀ (j : Fin D.S.n × Fin D.S'.n) (x y : ℝ),
    |x - nodeF D.h D.S D.S' j| ≤ R → |y - nodeF D.h D.S D.S' j| ≤ R → |dLast α (D.at' j x)| ≤ L ∧ |dLast α (D.at' j x) - dLast α (D.at' j y)| ≤ L * |x - y| := by
  obtain ⟨C₁, h1, hC₁⟩ := exists_site_bound D
  have h0 : 0 ≤ C₁ := zero_le_one.trans h1
  set B := ∑ ij, |nodeF D.h D.S D.S' ij| with hB
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have M1 : 1 ≤ 1 + (R + B) := by linarith
  obtain ⟨G, G1, hG⟩ : ∃ G : ℝ, 1 ≤ G ∧ ∀ (x : ℝ) (k : ℕ), |x| ≤ R + B → k ≤ 48 → |x| ^ k ≤ G :=
    ⟨(1 + (R + B)) ^ 48, one_le_pow₀ M1, fun x k hx hk => (pow_le_pow_left₀ (abs_nonneg _) (hx.trans (by linarith)) k).trans (pow_le_pow_right₀ M1 hk)⟩
  have G0 : 0 ≤ G := zero_le_one.trans G1
  refine ⟨C₁ * (96 * G), by positivity, fun α hα j x y hx hy => ?_⟩
  have near : ∀ x, |x - nodeF D.h D.S D.S' j| ≤ R → |x| ≤ R + B := fun x hx => by
    calc |x| = |(x - nodeF D.h D.S D.S' j) + nodeF D.h D.S D.S' j| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hx (Finset.single_le_sum (f := fun ij => |nodeF D.h D.S D.S' ij|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
  have a1 := hPart_le α
  have hk : hPart α - 1 ≤ 48 := by omega
  simp only [D.dLast_at']
  constructor
  · rw [abs_mul, abs_pow]
    exact mul_le_mul (hC₁ α hα j).2 ((hG x _ (near x hx) hk).trans (by linarith)) (pow_nonneg (abs_nonneg _) _) h0
  · rw [← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul (hC₁ α hα j).2 ?_ (abs_nonneg _) h0
    generalize hPart α - 1 = k at hk
    rcases k with _ | k
    · rw [pow_zero, pow_zero, sub_self, abs_zero]; positivity
    · refine (abs_pow_sub_pow_le x y k).trans ?_
      have g1 := hG x k (near x hx) (by omega)
      have g2 := hG y k (near y hy) (by omega)
      have k1 : (k : ℝ) + 1 ≤ 48 := by exact_mod_cast hk
      calc _ ≤ 48 * |x - y| * (G + G) := mul_le_mul (mul_le_mul_of_nonneg_right k1 (abs_nonneg _)) (add_le_add g1 g2) (by positivity) (by positivity)
        _ = _ := by ring

/-- the polynomial with bounded coefficients near `F` is bounded and Lipschitz, in the coefficients and in the position -/
theorem exists_fieldPoly_lipschitz (s : D.Selection) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (c c' : Ix J e e' → ℝ) (θ θ' : s.idxR → ℝ) (r : ℝ),
    (∀ α ∈ orders J e e' 49 49, |c α| ≤ B ∧ |c' α| ≤ B ∧ |c α - c' α| ≤ B * r) → (∀ γ, |θ γ| ≤ B ∧ |θ' γ| ≤ B ∧ |θ γ - θ' γ| ≤ B * r) → 0 ≤ r →
    ∀ (j : Fin D.S.n × Fin D.S'.n) (x y : ℝ), |x - nodeF D.h D.S D.S' j| ≤ R → |y - nodeF D.h D.S D.S' j| ≤ R → |x - y| ≤ r →
      |fieldPoly s c θ j x| ≤ C ∧ |fieldPoly s c θ j x - fieldPoly s c' θ' j y| ≤ C * r := by
  obtain ⟨L, L0, hL⟩ := exists_dLast_near D hR
  obtain ⟨F, F0, hF⟩ : ∃ F : ℝ, 0 ≤ F ∧ ∀ α ∈ orders J e e' 49 49, |2 * D.dF α| ≤ F :=
    ⟨∑ α ∈ orders J e e' 49 49, |2 * D.dF α|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun α hα => Finset.single_le_sum (f := fun α => |2 * D.dF α|) (fun _ _ => abs_nonneg _) hα⟩
  set n : ℝ := ((orders J e e' 49 49).card : ℝ) with hn
  set m : ℝ := (Fintype.card s.idxR : ℝ) with hm
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨2 * ((n + m) * ((F + B) * L)) + (n + m) * (B * L), by positivity, fun c c' θ θ' r hc hθ hr j x y hx hy hxy => ?_⟩
  have cf : ∀ α ∈ orders J e e' 49 49, |(2 * D.dF α - c α) / fact α| ≤ F + B := fun α hα =>
    (abs_div_fact_le α _).trans ((abs_sub _ _).trans (add_le_add (hF α hα) (hc α hα).1))
  have dc : ∀ α ∈ orders J e e' 49 49, |(2 * D.dF α - c α) / fact α - (2 * D.dF α - c' α) / fact α| ≤ B * r := fun α hα => by
    rw [← sub_div, sub_sub_sub_cancel_left]
    refine (abs_div_fact_le α _).trans ?_
    rw [abs_sub_comm]; exact (hc α hα).2.2
  have BF : B ≤ F + B := le_add_of_nonneg_left F0
  have p1 : 0 ≤ (F + B) * L := by positivity
  have p2 : 0 ≤ B * L := by positivity
  have dl : ∀ α : Ix J e e', Finsupp.degree α ≤ 49 → |dLast α (D.at' j x) - dLast α (D.at' j y)| ≤ L * r := fun α hα => (hL α hα j x y hx hy).2.trans (mul_le_mul_of_nonneg_left hxy L0)
  have l1 : ∀ α ∈ orders J e e' 49 49, |dLast α (D.at' j x)| ≤ L := fun α hα => (hL α (mem_orders.1 hα).2 j x y hx hy).1
  have l2 : ∀ γ ∈ (Finset.univ : Finset s.idxR), |dLast (γ : Ix J e e') (D.at' j x)| ≤ L := fun γ _ => (hL γ (degree_of_idxR s γ) j x y hx hy).1
  have l3 : ∀ α ∈ orders J e e' 49 49, |dLast α (D.at' j y)| ≤ L := fun α hα => (hL α (mem_orders.1 hα).2 j y x hy hx).1
  have l4 : ∀ γ ∈ (Finset.univ : Finset s.idxR), |dLast (γ : Ix J e e') (D.at' j y)| ≤ L := fun γ _ => (hL γ (degree_of_idxR s γ) j y x hy hx).1
  have FB : 0 ≤ F + B := add_nonneg F0 hB
  have b1 := abs_sum_mul_le (orders J e e' 49 49) FB cf l1
  have b2 := abs_sum_mul_le (Finset.univ : Finset s.idxR) (a := θ) FB (fun γ _ => (hθ γ).1.trans BF) l2
  have b3 := abs_sum_mul_sub_le (orders J e e' 49 49) cf l3 dc fun α hα => dl α (mem_orders.1 hα).2
  have b4 := abs_sum_mul_sub_le (Finset.univ : Finset s.idxR) (a := θ) (a' := θ') (fun γ _ => (hθ γ).1.trans BF) l4 (fun γ _ => (hθ γ).2.2) fun γ _ => dl γ (degree_of_idxR s γ)
  rw [Finset.card_univ] at b2 b4
  constructor
  · refine ((abs_sub _ _).trans (add_le_add b1 b2)).trans ?_
    calc _ = (n + m) * ((F + B) * L) := by ring
      _ ≤ _ := by linarith [mul_nonneg (add_nonneg n0 m0) p1, mul_nonneg (add_nonneg n0 m0) p2]
  · have e4 : ∀ a b a' b' : ℝ, a - b - (a' - b') = (a - a') - (b - b') := fun a b a' b' => by ring
    refine (congrArg abs (e4 _ _ _ _)).trans_le (((abs_sub _ _).trans (add_le_add b3 b4)).trans ?_)
    calc _ = ((n + m) * ((F + B) * L) + (n + m) * (B * L)) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (add_nonneg n0 m0) p1]) hr

attribute [irreducible] fieldPoly clipF

end SGF.SlowText.Data
