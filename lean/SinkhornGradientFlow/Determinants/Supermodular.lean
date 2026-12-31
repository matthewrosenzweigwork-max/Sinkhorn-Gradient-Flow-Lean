module
public import SinkhornGradientFlow.Determinants.StrictTotalPositivity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Basic.ENNReal.Real
import SinkhornGradientFlow.Determinants.LatticeInduction
import Mathlib.Order.Sum.Order
import Mathlib.Tactic

/-!
# Lattice inequalities for determinants of strictly totally positive kernels

General supporting lemmas for the comparison of determinants in Appendix A.2 of the manuscript
(l. 11117 ff.). For a strictly totally positive kernel `k`, the determinant `det k (X, Y)` is
log-supermodular jointly in the two increasing lists. Adding one entry above all others to each list
multiplies it by a decreasing factor, and adding one entry below all others by an increasing one.
-/

open Matrix Function

public section

namespace SGF

variable {k : ℝ → ℝ → ℝ} {n : ℕ}

theorem exists_perm_one (i : Fin (n + 1)) : ∃ e : Equiv.Perm (Fin (n + 1)), e 0 = i :=
  ⟨Equiv.swap 0 i, Equiv.swap_apply_left _ _⟩

theorem exists_perm_two {i j : Fin (n + 2)} (h : i ≠ j) :
    ∃ e : Equiv.Perm (Fin (n + 2)), e 0 = i ∧ e (Fin.succ 0) = j := by
  have hc : Equiv.swap 0 i j ≠ 0 := fun h0 => h (by
    have := congrArg (Equiv.swap 0 i) h0
    simpa using this.symm)
  refine ⟨Equiv.swap 0 i * Equiv.swap (Fin.succ 0) (Equiv.swap 0 i j), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0).symm hc.symm,
      Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

theorem comp_eq_cons {X Z : Fin (n + 1) → ℝ} {i : Fin (n + 1)} {e : Equiv.Perm (Fin (n + 1))}
    (h0 : e 0 = i) (h : ∀ l, l ≠ i → Z l = X l) :
    Z ∘ e = (Fin.cons (Z i) (fun l => X (e l.succ)) : Fin (n + 1) → ℝ) := by
  funext l
  refine Fin.cases (by simp [h0]) (fun l => ?_) l
  simp only [Function.comp_apply, Fin.cons_succ]
  exact h _ fun h' => Fin.succ_ne_zero l (e.injective (h'.trans h0.symm))

theorem comp_eq_cons_cons {X Z : Fin (n + 2) → ℝ} {i j : Fin (n + 2)}
    {e : Equiv.Perm (Fin (n + 2))} (h0 : e 0 = i) (h1 : e (Fin.succ 0) = j)
    (h : ∀ l, l ≠ i → l ≠ j → Z l = X l) :
    Z ∘ e = (Fin.cons (Z i) (Fin.cons (Z j) (fun l => X (e l.succ.succ)) : Fin (n + 1) → ℝ) :
      Fin (n + 2) → ℝ) := by
  funext l
  refine Fin.cases (by simp [h0]) (fun l => ?_) l
  refine Fin.cases (by rw [← h1]; rfl) (fun l => ?_) l
  simp only [Function.comp_apply, Fin.cons_succ]
  exact h _ (fun h' => Fin.succ_ne_zero l.succ (e.injective (h'.trans h0.symm)))
    fun h' => Fin.succ_ne_zero l (Fin.succ_injective _ (e.injective (h'.trans h1.symm)))

theorem absDet_comp_left (X Y : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    absDet k (X ∘ e) Y = absDet k X Y := absDet_comp_equiv k X Y e (Equiv.refl _)

theorem absDet_comp_right (X Y : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    absDet k X (Y ∘ e) = absDet k X Y := absDet_comp_equiv k X Y (Equiv.refl _) e

theorem cons_ne {X : Fin (n + 1) → ℝ} (hX : Injective X) (i : Fin n) : Fin.tail X i ≠ X 0 :=
  fun h => Fin.succ_ne_zero i (hX h)

/-- Two changed entries of the first list. -/
theorem StrictTotPos.absDet_update_update (hk : StrictTotPos k) {X Y : Fin n → ℝ} {i j : Fin n}
    {s t : ℝ} (hij : i < j) (hs : X i < s) (ht : X j < t) (hY : StrictMono Y)
    (h1 : StrictMono (update X i s)) (h2 : StrictMono (update X j t))
    (h0 : StrictMono X) (h12 : StrictMono (update (update X i s) j t)) :
    absDet k (update X i s) Y * absDet k (update X j t) Y ≤
      absDet k X Y * absDet k (update (update X i s) j t) Y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := i.2; have := j.2; omega⟩
  obtain ⟨e, he0, he1⟩ := exists_perm_two hij.ne
  set C : Fin m → ℝ := fun l => X (e l.succ.succ) with hC
  have hCi (l : Fin m) : e l.succ.succ ≠ i := fun h' =>
    Fin.succ_ne_zero l.succ (e.injective (h'.trans he0.symm))
  have hCj (l : Fin m) : e l.succ.succ ≠ j := fun h' =>
    Fin.succ_ne_zero l (Fin.succ_injective _ (e.injective (h'.trans he1.symm)))
  have hCinj : Injective C := h0.injective.comp (e.injective.comp
    ((Fin.succ_injective _).comp (Fin.succ_injective _)))
  set D : Fin m → ℝ := Fin.tail (Fin.tail Y) with hD
  have hYe : Y = (Fin.cons (Y 0) (Fin.cons (Y (Fin.succ 0)) D : Fin (m + 1) → ℝ) :
      Fin (m + 2) → ℝ) := by
    funext l
    refine Fin.cases rfl (fun l => ?_) l
    refine Fin.cases rfl (fun l => rfl) l
  have hDinj : Injective D := hY.injective.comp ((Fin.succ_injective _).comp (Fin.succ_injective _))
  have hD0 (l : Fin m) : D l ≠ Y 0 := fun h => Fin.succ_ne_zero _ (hY.injective h)
  have hD1 (l : Fin m) : D l ≠ Y (Fin.succ 0) := fun h =>
    Fin.succ_ne_zero l (Fin.succ_injective _ (hY.injective h))
  have hY01 : Y 0 < Y (Fin.succ 0) := hY (Fin.succ_pos 0)
  obtain ⟨M, hM, τ, -, hτ⟩ := hk.exists_compression hCinj hDinj
  have ca (l : Fin m) : C l ≠ X i := fun h => hCi l (h0.injective h)
  have cb (l : Fin m) : C l ≠ X j := fun h => hCj l (h0.injective h)
  have cs (l : Fin m) : C l ≠ s := fun h => hCi l (h1.injective (by simpa [hCi l] using h))
  have ct (l : Fin m) : C l ≠ t := fun h => hCj l (h2.injective (by simpa [hCj l] using h))
  have hsj : s < X j := by simpa [hij.ne'] using h1 hij
  -- the four determinants
  have key (Z : Fin (m + 2) → ℝ) (hZ : ∀ l, l ≠ i → l ≠ j → Z l = X l) (hZij : Z i < Z j)
      (hi : ∀ l, C l ≠ Z i) (hj : ∀ l, C l ≠ Z j) :
      absDet k Z Y = M * (τ (Z i) (Y 0) * τ (Z j) (Y (Fin.succ 0)) -
        τ (Z i) (Y (Fin.succ 0)) * τ (Z j) (Y 0)) := by
    rw [← absDet_comp_left Z Y e, comp_eq_cons_cons he0 he1 hZ]
    conv_lhs => rw [hYe]
    exact (hτ _ _ _ _ hi hj hD0 hD1 hZij hY01).2
  rw [key X (fun _ _ _ => rfl) (h0 hij) ca cb,
    key (update X i s) (fun l hl _ => by simp [hl]) (h1 hij) (by simpa using cs)
      (by simpa [hij.ne'] using cb),
    key (update X j t) (fun l _ hl => by simp [hl]) (h2 hij) (by simpa [hij.ne] using ca)
      (by simpa using ct),
    key (update (update X i s) j t) (fun l hl hl' => by simp [hl, hl']) (h12 hij)
      (by simpa [hij.ne] using cs) (by simpa using ct)]
  simp only [update_self, update_of_ne hij.ne, update_of_ne hij.ne']
  have p1 := (hτ _ _ _ _ ca cs hD0 hD1 hs hY01).1
  have p2 := (hτ _ _ _ _ cb ct hD0 hD1 ht hY01).1
  have := mul_pos (mul_pos hM hM) (mul_pos p1 p2)
  linarith

/-- One changed entry in each list. -/
theorem StrictTotPos.absDet_update_mixed (hk : StrictTotPos k) {X Y : Fin n → ℝ} {i j : Fin n}
    {s t : ℝ} (hs : X i < s) (ht : Y j < t) (hX : StrictMono X) (hY : StrictMono Y)
    (hX' : StrictMono (update X i s)) (hY' : StrictMono (update Y j t)) :
    absDet k (update X i s) Y * absDet k X (update Y j t) ≤
      absDet k X Y * absDet k (update X i s) (update Y j t) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  obtain ⟨e, he⟩ := exists_perm_one i
  obtain ⟨e', he'⟩ := exists_perm_one j
  have hCi (l : Fin m) : e l.succ ≠ i := fun h' =>
    Fin.succ_ne_zero l (e.injective (h'.trans he.symm))
  have hDj (l : Fin m) : e' l.succ ≠ j := fun h' =>
    Fin.succ_ne_zero l (e'.injective (h'.trans he'.symm))
  obtain ⟨M, hM, τ, hτ1, hτ⟩ := hk.exists_compression (C := fun l => X (e l.succ))
    (D := fun l => Y (e' l.succ)) (hX.injective.comp (e.injective.comp (Fin.succ_injective _)))
    (hY.injective.comp (e'.injective.comp (Fin.succ_injective _)))
  have ca (l : Fin m) : X (e l.succ) ≠ X i := fun h => hCi l (hX.injective h)
  have cs (l : Fin m) : X (e l.succ) ≠ s := fun h =>
    hCi l (hX'.injective (by simpa [hCi l] using h))
  have da (l : Fin m) : Y (e' l.succ) ≠ Y j := fun h => hDj l (hY.injective h)
  have dt (l : Fin m) : Y (e' l.succ) ≠ t := fun h =>
    hDj l (hY'.injective (by simpa [hDj l] using h))
  have key (Z W : Fin (m + 1) → ℝ) (hZ : ∀ l, l ≠ i → Z l = X l) (hW : ∀ l, l ≠ j → W l = Y l)
      (hi : ∀ l : Fin m, X (e l.succ) ≠ Z i) (hj : ∀ l : Fin m, Y (e' l.succ) ≠ W j) :
      absDet k Z W = M * τ (Z i) (W j) := by
    rw [← absDet_comp_equiv k Z W e e', comp_eq_cons he hZ, comp_eq_cons he' hW]
    exact (hτ1 _ _ hi hj).2
  rw [key X Y (fun _ _ => rfl) (fun _ _ => rfl) ca da,
    key (update X i s) Y (fun l hl => by simp [hl]) (fun _ _ => rfl) (by simpa using cs) da,
    key X (update Y j t) (fun _ _ => rfl) (fun l hl => by simp [hl]) ca (by simpa using dt),
    key (update X i s) (update Y j t) (fun l hl => by simp [hl]) (fun l hl => by simp [hl])
      (by simpa using cs) (by simpa using dt)]
  simp only [update_self]
  have := mul_pos (mul_pos hM hM) (hτ _ _ _ _ ca cs da dt hs ht).1
  linarith

theorem strictMono_sum_iff {z : Fin n ⊕ Fin n → ℝ} :
    StrictMono z ↔ StrictMono (z ∘ Sum.inl) ∧ StrictMono (z ∘ Sum.inr) := by
  refine ⟨fun h => ⟨fun a b hab => h (Sum.inl_lt_inl_iff.2 hab),
    fun a b hab => h (Sum.inr_lt_inr_iff.2 hab)⟩, fun h => ?_⟩
  rintro (a | a) (b | b) hab
  · exact h.1 (Sum.inl_lt_inl_iff.1 hab)
  · exact absurd hab Sum.not_inl_lt_inr
  · exact absurd hab Sum.not_inr_lt_inl
  · exact h.2 (Sum.inr_lt_inr_iff.1 hab)

theorem update_inl_inl (z : Fin n ⊕ Fin n → ℝ) (i : Fin n) (s : ℝ) :
    update z (Sum.inl i) s ∘ Sum.inl = update (z ∘ Sum.inl) i s :=
  update_comp_eq_of_injective _ Sum.inl_injective _ _

theorem update_inr_inr (z : Fin n ⊕ Fin n → ℝ) (i : Fin n) (s : ℝ) :
    update z (Sum.inr i) s ∘ Sum.inr = update (z ∘ Sum.inr) i s :=
  update_comp_eq_of_injective _ Sum.inr_injective _ _

theorem update_inl_inr (z : Fin n ⊕ Fin n → ℝ) (i : Fin n) (s : ℝ) :
    update z (Sum.inl i) s ∘ Sum.inr = z ∘ Sum.inr := by
  funext l; simp

theorem update_inr_inl (z : Fin n ⊕ Fin n → ℝ) (i : Fin n) (s : ℝ) :
    update z (Sum.inr i) s ∘ Sum.inl = z ∘ Sum.inl := by
  funext l; simp

/-- **Joint log-supermodularity.** For a strictly totally positive kernel the determinant on two
increasing lists is log-supermodular jointly in the lists, for the entrywise order. -/
theorem StrictTotPos.det_mul_det_le (hk : StrictTotPos k) {X Y U V : Fin n → ℝ}
    (hX : StrictMono X) (hY : StrictMono Y) (hU : StrictMono U) (hV : StrictMono V) :
    (Matrix.of fun i j => k (X i) (Y j)).det * (Matrix.of fun i j => k (U i) (V j)).det ≤
      (Matrix.of fun i j => k ((X ⊓ U) i) ((Y ⊓ V) j)).det *
        (Matrix.of fun i j => k ((X ⊔ U) i) ((Y ⊔ V) j)).det := by
  rw [← hk.absDet_eq hX hY, ← hk.absDet_eq hU hV,
    ← hk.absDet_eq (strictMono_inf hX hU) (strictMono_inf hY hV),
    ← hk.absDet_eq (strictMono_sup hX hU) (strictMono_sup hY hV)]
  refine logSupermodular_of_update (p := Sum.elim X Y) (q := Sum.elim U V)
    (f := fun z => absDet k (z ∘ Sum.inl) (z ∘ Sum.inr)) (fun z hz => ?_) ?_
    (strictMono_sum_iff.2 ⟨hX, hY⟩) (strictMono_sum_iff.2 ⟨hU, hV⟩)
  · obtain ⟨h1, h2⟩ := strictMono_sum_iff.1 hz
    rw [hk.absDet_eq h1 h2]
    exact hk n _ _ h1 h2
  intro z i j s t hij hs ht h0 h1 h2 h12
  rw [strictMono_sum_iff] at h0 h1 h2 h12
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [update_inl_inl, update_inr_inr, update_inl_inr, update_inr_inl] at h0 h1 h2 h12 ⊢
  · have hij' : i ≠ j := fun h => hij (h ▸ rfl)
    rcases hij'.lt_or_gt with h | h
    · exact hk.absDet_update_update h hs ht h0.2 h1.1 h2.1 h0.1 h12.1
    · rw [mul_comm (absDet k (update _ i s) _), update_comm hij'] at *
      exact hk.absDet_update_update h ht hs h0.2 h2.1 h1.1 h0.1 h12.1
  · exact hk.absDet_update_mixed hs ht h0.1 h0.2 h1.1 h2.2
  · rw [mul_comm (absDet k _ (update _ i s))]
    exact hk.absDet_update_mixed ht hs h0.1 h0.2 h2.1 h1.2
  · have hij' : i ≠ j := fun h => hij (h ▸ rfl)
    simp only [← absDet_flip k]
    rcases hij'.lt_or_gt with h | h
    · exact hk.flip.absDet_update_update h hs ht h0.1 h1.2 h2.2 h0.2 h12.2
    · rw [mul_comm (absDet _ (update _ i s) _), update_comm hij'] at *
      exact hk.flip.absDet_update_update h ht hs h0.1 h2.2 h1.2 h0.2 h12.2

open Classical in
/-- The determinant, extended by zero from the increasing lists to all lists, is log-supermodular.
This is the form in which it enters the FKG inequality as a density. -/
theorem StrictTotPos.ofReal_det_mul_le (hk : StrictTotPos k) (X Y U V : Fin n → ℝ) :
    (if StrictMono X ∧ StrictMono Y then
        ENNReal.ofReal (Matrix.of fun i j => k (X i) (Y j)).det else 0) *
      (if StrictMono U ∧ StrictMono V then
        ENNReal.ofReal (Matrix.of fun i j => k (U i) (V j)).det else 0) ≤
    (if StrictMono (X ⊓ U) ∧ StrictMono (Y ⊓ V) then
        ENNReal.ofReal (Matrix.of fun i j => k ((X ⊓ U) i) ((Y ⊓ V) j)).det else 0) *
      (if StrictMono (X ⊔ U) ∧ StrictMono (Y ⊔ V) then
        ENNReal.ofReal (Matrix.of fun i j => k ((X ⊔ U) i) ((Y ⊔ V) j)).det else 0) := by
  by_cases h1 : StrictMono X ∧ StrictMono Y
  · by_cases h2 : StrictMono U ∧ StrictMono V
    · have h3 := strictMono_inf h1.1 h2.1
      have h4 := strictMono_inf h1.2 h2.2
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h3, h4⟩,
        ite_eq_left ⟨strictMono_sup h1.1 h2.1, strictMono_sup h1.2 h2.2⟩,
        ← ENNReal.ofReal_mul (hk n _ _ h1.1 h1.2).le, ← ENNReal.ofReal_mul (hk n _ _ h3 h4).le]
      exact ENNReal.ofReal_le_ofReal (hk.det_mul_det_le h1.1 h1.2 h2.1 h2.2)
    · rw [ite_eq_right h2, mul_zero]; exact zero_le
  · rw [ite_eq_right h1, zero_mul]; exact zero_le

end SGF
