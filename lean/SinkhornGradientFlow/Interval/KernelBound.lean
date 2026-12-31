module
public import SinkhornGradientFlow.Interval.Cofactor
import Mathlib.Tactic

/-! # Comparison with Gaussian interpolation

(sc:eq:det-kernel), manuscript lines 11773-11844, for a general list of points and orders. -/

public section
open Set Matrix
noncomputable section
namespace SGF

/-! ### Tuples with one entry inserted or changed -/

theorem pts_perm_succAbove {m : ℕ} (u : Fin (m + 1) → ℝ × ℕ) (k : Fin (m + 1)) :
    (pts u).Perm ((u k).1 :: pts (u ∘ k.succAbove)) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, pts, pts, ← Fin.univ_val_map, ← Fin.univ_val_map, Fin.univ_succAbove m k]
  simp only [Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
  rfl

theorem update_succAbove {m : ℕ} (t : Fin (m + 1) → ℝ × ℕ) (k : Fin (m + 1)) (a : ℝ × ℕ) :
    Function.update t k a ∘ k.succAbove = t ∘ k.succAbove :=
  funext fun i => Function.update_of_ne (Fin.succAbove_ne k i) _ _

theorem pts_update {m : ℕ} (t : Fin (m + 1) → ℝ × ℕ) (k : Fin (m + 1)) (y : ℝ) :
    (pts (Function.update t k (y, 0))).Perm (y :: pts (t ∘ k.succAbove)) := by
  have := pts_perm_succAbove (Function.update t k (y, 0)) k
  rwa [update_succAbove, Function.update_self] at this

theorem IsRunTuple.cons {n : ℕ} {t : Fin n → ℝ × ℕ} (ht : IsRunTuple t) {y : ℝ} (hy : ∀ i, (t i).1 ≠ y) :
    IsRunTuple (Fin.cons (y, 0) t : Fin (n + 1) → ℝ × ℕ) := by
  refine ⟨Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hy i (by rw [hi]), ht.1⟩, fun i => ?_⟩
  refine Fin.cases ?_ (fun i r hr => ?_) i
  · intro r hr; simp at hr
  · rw [Fin.cons_succ] at hr
    obtain ⟨j, hj⟩ := ht.2 i r hr
    exact ⟨j.succ, by rw [Fin.cons_succ, Fin.cons_succ, hj]⟩

theorem IsRunTuple.update {m : ℕ} {t : Fin (m + 1) → ℝ × ℕ} {k : Fin (m + 1)} (ht' : IsRunTuple (t ∘ k.succAbove)) {y : ℝ}
    (hy : ∀ i, (t i).1 ≠ y) : IsRunTuple (Function.update t k (y, 0)) := by
  have hv (i : Fin (m + 1)) (hi : i ≠ k) : ∃ i', i = k.succAbove i' := by
    obtain ⟨i', h⟩ := Fin.exists_succAbove_eq hi; exact ⟨i', h.symm⟩
  refine ⟨fun i j hij => ?_, fun i r hr => ?_⟩
  · rcases eq_or_ne i k with rfl | hi <;> rcases eq_or_ne j i with rfl | hj
    · rfl
    · rw [Function.update_self, Function.update_of_ne hj] at hij
      exact absurd (by rw [← hij]) (hy j)
    · rfl
    · rcases eq_or_ne j k with rfl | hj'
      · rw [Function.update_self, Function.update_of_ne hi] at hij
        exact absurd (by rw [hij]) (hy i)
      · obtain ⟨i', rfl⟩ := hv i hi
        obtain ⟨j', rfl⟩ := hv j hj'
        rw [Function.update_of_ne hi, Function.update_of_ne hj'] at hij
        rw [ht'.1 hij]
  · rcases eq_or_ne i k with rfl | hi
    · rw [Function.update_self] at hr; simp at hr
    · obtain ⟨i', rfl⟩ := hv i hi
      rw [Function.update_of_ne hi] at hr ⊢
      obtain ⟨j, hj⟩ := ht'.2 i' r hr
      exact ⟨k.succAbove j, by rw [Function.update_of_ne (Fin.succAbove_ne k j)]; exact hj⟩

theorem det_tupMat_cons {n : ℕ} (K : ℝ → ℝ → ℝ) (s t : Fin n → ℝ × ℕ) (a b : ℝ × ℕ) :
    (tupMat K (Sum.elim s fun _ : Unit => a) (Sum.elim t fun _ : Unit => b)).det =
      (tupMat K (Fin.cons a s : Fin (n + 1) → ℝ × ℕ) (Fin.cons b t : Fin (n + 1) → ℝ × ℕ)).det := by
  let e : Fin (n + 1) ≃ Fin n ⊕ Unit := (finSuccEquiv n).trans (Equiv.optionEquivSumPUnit _)
  have he (u : Fin n → ℝ × ℕ) (c : ℝ × ℕ) (i : Fin (n + 1)) :
      (Sum.elim u fun _ : Unit => c) (e i) = (Fin.cons c u : Fin (n + 1) → ℝ × ℕ) i := by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [e]
  rw [← det_submatrix_equiv_self e]
  congr 1
  ext i j
  simp only [tupMat, submatrix_apply, of_apply, he]

/-! ### The estimate -/

theorem le_of_log_sub {r r' E : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : Real.log r - Real.log r' ≤ E) : r ≤ Real.exp E * r' := by
  calc r = Real.exp (Real.log r) := (Real.exp_log hr).symm
    _ ≤ Real.exp (E + Real.log r') := Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log hr']

theorem ratio_aux {a M M' a₀ M₀ M₀' κ E : ℝ} (ha : 0 < a) (hM : 0 < M) (hM' : 0 < M') (ha₀ : 0 < a₀) (hM₀ : 0 < M₀) (hM₀' : 0 < M₀')
    (hκ : 0 ≤ κ) (h1 : Real.log (a / a₀) - Real.log (M / M₀) ≤ E) (h2 : Real.log (a / a₀) - Real.log (M' / M₀') ≤ E)
    (h0 : a₀ / M₀ ≤ √(M₀' / M₀) * √κ) : a / M ≤ √(M' / M) * √κ * Real.exp E := by
  have k1 := le_of_log_sub (div_pos ha ha₀) (div_pos hM hM₀) h1
  have k2 := le_of_log_sub (div_pos ha ha₀) (div_pos hM' hM₀') h2
  have h3 : (a₀ / M₀) ^ 2 ≤ M₀' / M₀ * κ := by
    calc _ ≤ (√(M₀' / M₀) * √κ) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hκ]
  have h4 : a₀ ^ 2 ≤ M₀ * M₀' * κ := by
    rw [div_pow, div_le_iff₀ (by positivity)] at h3
    calc _ ≤ _ := h3
      _ = _ := by field_simp
  have h5 : (a / a₀) ^ 2 ≤ Real.exp E ^ 2 * (M / M₀ * (M' / M₀')) := by
    calc _ = (a / a₀) * (a / a₀) := sq _
      _ ≤ (Real.exp E * (M / M₀)) * (Real.exp E * (M' / M₀')) := mul_le_mul k1 k2 (by positivity) (by positivity)
      _ = _ := by ring
  have h6 : a ^ 2 ≤ Real.exp E ^ 2 * (M * M') * κ := by
    calc a ^ 2 = (a / a₀) ^ 2 * a₀ ^ 2 := by field_simp
      _ ≤ (Real.exp E ^ 2 * (M / M₀ * (M' / M₀'))) * (M₀ * M₀' * κ) := by gcongr
      _ = _ := by field_simp
  have h7 : (a / M) ^ 2 ≤ (√(M' / M) * √κ * Real.exp E) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hκ, div_pow, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h6
      _ = _ := by field_simp
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h7

/-- **(sc:eq:det-kernel)** away from the points of the list -/
theorem exists_interp_le (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ D : ℝ → ℝ → ℝ, IsBridgePotential C D →
    (∀ r ≤ 1, ∀ c ≤ 1, ∀ x y, HasMixedDerivs (bridgeKernel D) r c x y) →
    ∀ (L : ℝ) (m : ℕ) (t : Fin (m + 1) → ℝ × ℕ), 2 ≤ L → IsRunTuple t → (∀ i j, i < j → LexLT (t i) (t j)) → (∀ i, (t i).2 ≤ 1) →
      (∀ i, |(t i).1| ≤ L) →
      (tupMat (bridgeKernel D) t t).det ≠ 0 ∧
      (∀ k l : Fin (m + 1), Even (l + k : ℕ) → IsRunTuple (t ∘ k.succAbove) → IsRunTuple (t ∘ l.succAbove) →
        0 < (tupMat (bridgeKernel D) t t)⁻¹ k l) ∧
      (∀ x y, |x| ≤ L → |y| ≤ L → (∀ i, (t i).1 ≠ x) → (∀ i, (t i).1 ≠ y) →
        |interpH (bridgeKernel D) t x y| ≤ heatKernel 1 0 * Real.exp (C' * (L + √((m + 2 : ℕ) * Real.log (2 + (m + 2 : ℕ) + L))))) ∧
      ∀ k, IsRunTuple (t ∘ k.succAbove) → ∀ y, |y| ≤ L → (∀ i, (t i).1 ≠ y) →
        |interpL (bridgeKernel D) t y k| ≤ √((tupMat (bridgeKernel D) t t)⁻¹ k k) * √(heatKernel 1 0) *
            Real.exp (C' * (L + √((m + 2 : ℕ) * Real.log (2 + (m + 2 : ℕ) + L)))) ∧
          |interpP (bridgeKernel D) t y k| ≤ √((tupMat (bridgeKernel D) t t)⁻¹ k k) * √(heatKernel 1 0) *
            Real.exp (C' * (L + √((m + 2 : ℕ) * Real.log (2 + (m + 2 : ℕ) + L)))) := by
  obtain ⟨C', hC', H⟩ := exists_tupRatio_compare C
  refine ⟨C', hC', fun D hD hK L m t hL ht ls ot bt => ?_⟩
  obtain ⟨hpos, hcmp⟩ := H D hD hK
  set E := C' * (L + √((m + 2 : ℕ) * Real.log (2 + (m + 2 : ℕ) + L))) with hE
  have hκ : 0 ≤ heatKernel 1 0 := by unfold heatKernel; positivity
  obtain ⟨h1, h2, h3⟩ := hpos _ t t ht ht ot ot
  have hM := h3 ls ls
  have hM₀ : 0 < (tupMat (heatPair 1) t t).det := (posDef_heat ot h2).det_pos
  have lsub (k : Fin (m + 1)) : ∀ i j, i < j → LexLT ((t ∘ k.succAbove) i) ((t ∘ k.succAbove) j) :=
    fun i j hij => ls _ _ (Fin.succAbove_lt_succAbove_iff.2 hij)
  refine ⟨h1, fun k l hkl hk hl => ?_, fun x y hx hy hxs hys => ?_, fun k hk y hy hys => ?_⟩
  · rw [inv_apply_eq, hkl.neg_one_pow, one_mul]
    exact div_pos ((hpos _ _ _ hl hk (fun _ => ot _) (fun _ => ot _)).2.2 (lsub l) (lsub k)) hM
  · have rx := ht.cons hxs
    have ry := ht.cons hys
    have oc (z : ℝ) : ∀ i, ((Fin.cons (z, 0) t : Fin (m + 2) → ℝ × ℕ) i).2 ≤ 1 := fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact zero_le_one
      · exact ot i
    have bc {z : ℝ} (hz : |z| ≤ L) : ∀ i, |((Fin.cons (z, 0) t : Fin (m + 2) → ℝ × ℕ) i).1| ≤ L := fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hz
      · exact bt i
    have pc (z : ℝ) : pts (Fin.cons (z, 0) t : Fin (m + 2) → ℝ × ℕ) = z :: pts t := by simp [pts, List.ofFn_succ]
    have h4 := hcmp L (m + 2) _ _ t t (Fin.cons (x, 0) t) (Fin.cons (y, 0) t) hL (by lia) (by lia) ht ht rx ry ot ot (oc x) (oc y)
      bt bt (bc hx) (bc hy) (.inl ⟨x, y, by rw [pc], by rw [pc]⟩)
    obtain ⟨p1, p2, -⟩ := hpos _ _ _ rx ry (oc x) (oc y)
    rw [interpH_eq h1, det_tupMat_cons, abs_div, abs_of_pos hM]
    have h5 := abs_interpH_heat_le ot h2 x y
    rw [interpH_eq h2, det_tupMat_cons, abs_div, abs_of_pos hM₀, div_le_iff₀ hM₀] at h5
    have q1 := abs_pos.2 p1
    have q2 := abs_pos.2 p2
    have h6 := (le_abs_self _).trans h4
    rw [tupRatio, tupRatio, abs_of_pos hM, abs_of_pos hM₀] at h6
    have h7 := le_of_log_sub (div_pos q1 q2) (div_pos hM hM₀) h6
    rw [div_le_iff₀ q2] at h7
    rw [div_le_iff₀ hM]
    calc _ ≤ _ := h7
      _ ≤ Real.exp E * (_ / _) * (heatKernel 1 0 * _) := by gcongr
      _ = _ := by field_simp
  · have ru := hk.update hys
    have ou : ∀ i, (Function.update t k (y, 0) i).2 ≤ 1 := fun i => by
      rcases eq_or_ne i k with rfl | hi
      · rw [Function.update_self]; exact zero_le_one
      · rw [Function.update_of_ne hi]; exact ot i
    have bu : ∀ i, |(Function.update t k (y, 0) i).1| ≤ L := fun i => by
      rcases eq_or_ne i k with rfl | hi
      · rw [Function.update_self]; exact hy
      · rw [Function.update_of_ne hi]; exact bt i
    have hM' := (hpos _ _ _ hk hk (fun _ => ot _) (fun _ => ot _)).2.2 (lsub k) (lsub k)
    have h2' := (hpos _ _ _ hk hk (fun _ => ot _) (fun _ => ot _)).2.1
    have hM₀' : 0 < (tupMat (heatPair 1) (t ∘ k.succAbove) (t ∘ k.succAbove)).det := (posDef_heat (fun _ => ot _) h2').det_pos
    have hd (K : ℝ → ℝ → ℝ) : (tupMat K t t)⁻¹ k k = (tupMat K (t ∘ k.succAbove) (t ∘ k.succAbove)).det / (tupMat K t t).det := by
      rw [inv_apply_eq, (Even.add_self (k : ℕ)).neg_one_pow, one_mul]
    have pt := pts_perm_succAbove t k
    have pu := pts_update t k y
    have b' : ∀ i, |((t ∘ k.succAbove) i).1| ≤ L := fun _ => bt _
    have o' : ∀ i, ((t ∘ k.succAbove) i).2 ≤ 1 := fun _ => ot _
    constructor
    · have c1 := (le_abs_self _).trans (hcmp L (m + 2) _ _ t t t (Function.update t k (y, 0)) hL (by lia) (by lia) ht ht ht ru ot ot ot ou bt bt bt bu
        (.inr (.inr ⟨_, _, _, pt, pu, .refl _⟩)))
      have c2 := (le_abs_self _).trans (hcmp L (m + 2) _ _ _ _ t (Function.update t k (y, 0)) hL (by lia) (by lia) hk hk ht ru o' o' ot ou b' b' bt bu
        (.inl ⟨_, _, pt, pu⟩))
      obtain ⟨p1, p2, -⟩ := hpos _ _ _ ht ru ot ou
      have h5 := abs_interpL_heat_le ot h2 k y
      rw [hd, interpL_eq h2, abs_div, abs_of_pos hM₀] at h5
      rw [hd, interpL_eq h1, abs_div, abs_of_pos hM]
      rw [tupRatio, tupRatio, abs_of_pos hM, abs_of_pos hM₀] at c1
      rw [tupRatio, tupRatio, abs_of_pos hM', abs_of_pos hM₀'] at c2
      exact ratio_aux (abs_pos.2 p1) hM hM' (abs_pos.2 p2) hM₀ hM₀' hκ c1 c2 h5
    · have c1 := (le_abs_self _).trans (hcmp L (m + 2) _ _ t t (Function.update t k (y, 0)) t hL (by lia) (by lia) ht ht ru ht ot ot ou ot bt bt bu bt
        (.inr (.inl ⟨_, _, _, pt, pu, .refl _⟩)))
      have c2 := (le_abs_self _).trans (hcmp L (m + 2) _ _ _ _ (Function.update t k (y, 0)) t hL (by lia) (by lia) hk hk ru ht o' o' ou ot b' b' bu bt
        (.inl ⟨_, _, pu, pt⟩))
      obtain ⟨p1, p2, -⟩ := hpos _ _ _ ru ht ou ot
      have h5 := abs_interpL_heat_le ot h2 k y
      rw [← interpP_heat ot h2, hd, interpP_eq h2, abs_div, abs_of_pos hM₀] at h5
      rw [hd, interpP_eq h1, abs_div, abs_of_pos hM]
      rw [tupRatio, tupRatio, abs_of_pos hM, abs_of_pos hM₀] at c1
      rw [tupRatio, tupRatio, abs_of_pos hM', abs_of_pos hM₀'] at c2
      exact ratio_aux (abs_pos.2 p1) hM hM' (abs_pos.2 p2) hM₀ hM₀' hκ c1 c2 h5

end SGF
