module
public import SinkhornGradientFlow.Independent.TrigProducts

/-!
# The sites of Lemma 5.10 (`lem:interpolation`, manuscript line 7281)

`k+4` blocks of `r` coordinates; the sites are labelled by the polynomials of degree at most `k` over
`𝔽_r`, and two sites agree in at most `k` blocks. At these sites all values and derivatives of order
at most two can be prescribed independently.
-/

@[expose] public section
open MeasureTheory Filter Topology Set Real Polynomial
open scoped RealInnerProductSpace
noncomputable section
namespace SGF.Interp
open SGF.Trig SGF.Nine

/-- jet indices: value, first derivatives, second derivatives -/
abbrev JT (d : ℕ) := Unit ⊕ Fin d ⊕ {p : Fin d × Fin d // p.1 ≤ p.2}

variable {d k r : ℕ}

def pd (P : E d → ℝ) (a : Fin d) (x : E d) : ℝ := fderiv ℝ P x (EuclideanSpace.single a 1)

def jetOf (P : E d → ℝ) (x : E d) : JT d → ℝ
  | .inl _ => P x
  | .inr (.inl a) => pd P a x
  | .inr (.inr p) => pd (pd P p.1.2) p.1.1 x

/-! ### jets of products -/

lemma pd_prodT (C : Finset (Fin d)) (g : Fin d → Trig1) (a : Fin d) :
    pd (prodT C g) a = fun x => if a ∈ C then prodT C (dT a g) x else 0 :=
  funext fun x => fderiv_prodT C g x a

lemma jet_d2 (C : Finset (Fin d)) (g : Fin d → Trig1) (x : E d) (p : {p : Fin d × Fin d // p.1 ≤ p.2}) :
    jetOf (prodT C g) x (.inr (.inr p))
      = if p.1.2 ∈ C then (if p.1.1 ∈ C then prodT C (dT p.1.1 (dT p.1.2 g)) x else 0) else 0 := by
  show pd (pd (prodT C g) p.1.2) p.1.1 x = _
  rw [pd_prodT]
  by_cases hb : p.1.2 ∈ C
  · simp only [ite_eq_left hb, pd_prodT]
  · simp only [ite_eq_right hb, pd]
    simp

lemma jet_d1 (C : Finset (Fin d)) (g : Fin d → Trig1) (x : E d) (a : Fin d) :
    jetOf (prodT C g) x (.inr (.inl a)) = if a ∈ C then prodT C (dT a g) x else 0 := by
  show pd (prodT C g) a x = _
  rw [pd_prodT]

lemma prodT_zero {C : Finset (Fin d)} {g : Fin d → Trig1} {x : E d} {c : Fin d} (hc : c ∈ C)
    (h : ev (g c) (x c) = 0) : prodT C g x = 0 := Finset.prod_eq_zero hc h

lemma dT_self (a : Fin d) (g : Fin d → Trig1) : dT a g a = der (g a) := Function.update_self _ _ _

lemma dT_ne {a c : Fin d} (h : c ≠ a) (g : Fin d → Trig1) : dT a g c = g c :=
  Function.update_of_ne h _ _

/-- a factor vanishing to second order and another vanishing factor kill the whole jet -/
lemma jet_zero {C : Finset (Fin d)} {g : Fin d → Trig1} {x : E d} {c1 c2 : Fin d} (h1 : c1 ∈ C)
    (h2 : c2 ∈ C) (hne : c2 ≠ c1) (v0 : ev (g c1) (x c1) = 0) (v1 : ev (der (g c1)) (x c1) = 0)
    (w0 : ev (g c2) (x c2) = 0) (τ : JT d) : jetOf (prodT C g) x τ = 0 := by
  have once : ∀ a, prodT C (dT a g) x = 0 := by
    intro a
    by_cases ha : a = c1
    · exact prodT_zero h2 (by rw [dT_ne (ha ▸ hne)]; exact w0)
    · exact prodT_zero h1 (by rw [dT_ne (Ne.symm ha)]; exact v0)
  rcases τ with _ | a | p
  · exact prodT_zero h1 v0
  · rw [jet_d1, once, ite_self]
  · have twice : prodT C (dT p.1.1 (dT p.1.2 g)) x = 0 := by
      by_cases ha : p.1.1 = c1
      · by_cases hb : p.1.2 = c1
        · exact prodT_zero h2 (by rw [dT_ne (ha ▸ hne), dT_ne (hb ▸ hne)]; exact w0)
        · exact prodT_zero h1 (by
            rw [ha, dT_self, dT_ne (Ne.symm hb)]; exact v1)
      · by_cases hb : p.1.2 = c1
        · exact prodT_zero h1 (by
            rw [dT_ne (Ne.symm ha), hb, dT_self]; exact v1)
        · exact prodT_zero h1 (by
            rw [dT_ne (Ne.symm ha), dT_ne (Ne.symm hb)]; exact v0)
    rw [jet_d2, twice, ite_self, ite_self]

/-! ### blocks and sites -/

variable (hBr : (k + 4) * r ≤ d) [Fact r.Prime]

def coord (b : Fin (k + 4)) (a : ZMod r) : Fin d :=
  ⟨b * r + a.val, lt_of_lt_of_le (by
    have h1 := ZMod.val_lt a
    have h2 : (b : ℕ) + 1 ≤ k + 4 := b.isLt
    have h3 := Nat.mul_le_mul_right r h2
    rw [Nat.add_mul, one_mul] at h3
    omega) hBr⟩

lemma coord_inj {b b' : Fin (k + 4)} {a a' : ZMod r} (h : coord hBr b a = coord hBr b' a') :
    b = b' ∧ a = a' := by
  have h' : (b : ℕ) * r + a.val = b' * r + a'.val := congrArg Fin.val h
  have hr : 0 < r := (Fact.out : r.Prime).pos
  have hb : (b : ℕ) = b' := by
    have e : ∀ (b : ℕ) (a : ZMod r), (b * r + a.val) / r = b := by
      intro b a
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (ZMod.val_lt a), zero_add]
    have := congrArg (· / r) h'
    simp only [e] at this
    exact this
  refine ⟨Fin.ext hb, ZMod.val_injective r ?_⟩
  rw [hb] at h'
  omega

abbrev Site (k r : ℕ) := Fin (k + 1) → ZMod r

/-- value of the label polynomial at the point of block `b` -/
def sval (f : Site k r) (b : Fin (k + 4)) : ZMod r := ∑ j, f j * ((b : ℕ) : ZMod r) ^ (j : ℕ)

open Classical in
def site (f : Site k r) : E d :=
  WithLp.toLp 2 fun c => if ∃ b a, c = coord hBr b a ∧ a ≠ sval f b then π else 0

lemma site_coord (f : Site k r) (b : Fin (k + 4)) (a : ZMod r) :
    site hBr f (coord hBr b a) = if a = sval f b then 0 else π := by
  have h : (∃ b' a', coord hBr b a = coord hBr b' a' ∧ a' ≠ sval f b') ↔ a ≠ sval f b := by
    constructor
    · rintro ⟨b', a', e, hne⟩
      obtain ⟨rfl, rfl⟩ := coord_inj hBr e
      exact hne
    · exact fun hne => ⟨b, a, rfl, hne⟩
  simp only [site, h]
  by_cases e : a = sval f b <;> simp [e]

lemma site_cases (f : Site k r) (c : Fin d) : site hBr f c = 0 ∨ site hBr f c = π := by
  simp only [site]
  split_ifs <;> simp

lemma sin_site (f : Site k r) (c : Fin d) : sin (site hBr f c) = 0 := by
  rcases site_cases hBr f c with h | h <;> simp [h]

lemma cos_site_sq (f : Site k r) (c : Fin d) : cos (site hBr f c) * cos (site hBr f c) = 1 := by
  rcases site_cases hBr f c with h | h <;> simp [h]

lemma agree_card (hr : k + 4 ≤ r) {f g : Site k r} (h : f ≠ g) :
    (Finset.univ.filter fun b : Fin (k + 4) => sval f b = sval g b).card ≤ k := by
  by_contra hlt
  set S := Finset.univ.filter fun b : Fin (k + 4) => sval f b = sval g b with hS
  set p : (ZMod r)[X] := ∑ j : Fin (k + 1), C (f j - g j) * X ^ (j : ℕ) with hp
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (f := fun b : S => (((b : Fin (k + 4)) : ℕ) : ZMod r)) ?_ (fun b => ?_) ?_
    · intro a b e
      rw [ZMod.natCast_eq_natCast_iff] at e
      have h1 := (a : Fin (k + 4)).isLt
      have h2 := (b : Fin (k + 4)).isLt
      have := Nat.ModEq.eq_of_lt_of_lt e (by omega) (by omega)
      exact Subtype.ext (Fin.ext this)
    · have hb := (Finset.mem_filter.1 b.2).2
      simp only [hp, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sub_mul,
        Finset.sum_sub_distrib]
      exact sub_eq_zero.2 hb
    · have : p.natDegree ≤ k := by
        refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        exact (natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega)
      rw [Fintype.card_coe]; omega
  apply h
  funext j
  have := congrArg (fun q => q.coeff (j : ℕ)) hp0
  simp only [hp, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single j (fun l _ hl => by
    rw [ite_eq_right (fun e => hl (Fin.ext e.symm)), mul_zero]) (by simp)] at this
  simpa [sub_eq_zero] using this

/-! ### the four kinds of interpolating products -/

def Lg : Trig1 := (1 / 2, 1 / 2, 0)

def Sg : Trig1 := (0, 0, 1)

/-- the coordinates of the matching sites of `f` in the blocks of `I` -/
def coordsI (f : Site k r) (I : Finset (Fin (k + 4))) : Finset (Fin d) :=
  I.image fun b => coord hBr b (sval f b)

lemma card_coordsI (f : Site k r) (I : Finset (Fin (k + 4))) : (coordsI hBr f I).card = I.card :=
  Finset.card_image_of_injective _ fun _ _ h => (coord_inj hBr h).1

lemma Lg_match {f : Site k r} {I : Finset (Fin (k + 4))} {c : Fin d} (hc : c ∈ coordsI hBr f I) :
    ev Lg (site hBr f c) = 1 ∧ ev (der Lg) (site hBr f c) = 0
      ∧ ev (der (der Lg)) (site hBr f c) = -(1 / 2) := by
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc
  rw [site_coord, ite_eq_left rfl]
  simp [ev, der, Lg]; norm_num

/-- a block of `I` in which `g` does not match `f` -/
lemma Lg_unmatched (f g : Site k r) (b : Fin (k + 4)) (h : sval f b ≠ sval g b) :
    ev Lg (site hBr g (coord hBr b (sval f b))) = 0
      ∧ ev (der Lg) (site hBr g (coord hBr b (sval f b))) = 0 := by
  rw [site_coord, ite_eq_right h]
  simp [ev, der, Lg]

lemma exists_unmatched (hr : k + 4 ≤ r) {f g : Site k r} (h : f ≠ g) (I : Finset (Fin (k + 4)))
    (m : ℕ) (hI : k + m ≤ I.card) :
    ∃ J ⊆ I, J.card = m ∧ ∀ b ∈ J, sval f b ≠ sval g b := by
  have h1 : m ≤ (I.filter fun b => sval f b ≠ sval g b).card := by
    have h2 := Finset.card_filter_add_card_filter_not (s := I) (fun b => sval f b = sval g b)
    have h3 : (I.filter fun b => sval f b = sval g b).card ≤ k :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I))).trans
        (agree_card hr h)
    simp only [ne_eq]
    omega
  obtain ⟨J, hJ, hc⟩ := Finset.exists_subset_card_eq h1
  exact ⟨J, hJ.trans (Finset.filter_subset _ _), hc, fun b hb => (Finset.mem_filter.1 (hJ hb)).2⟩

/-- blocks avoiding the given coordinates -/
lemma exists_blocks (s : Finset (Fin d)) (hs : s.card ≤ 4) (m : ℕ) (hm : m + s.card ≤ k + 4) :
    ∃ I : Finset (Fin (k + 4)), I.card = m ∧ ∀ (f : Site k r), ∀ c ∈ s, c ∉ coordsI hBr f I := by
  classical
  set bad := Finset.univ.filter fun b : Fin (k + 4) => ∃ a, coord hBr b a ∈ s with hbad
  have h1 : bad.card ≤ s.card := by
    have : ∀ b ∈ bad, ∃ a, coord hBr b a ∈ s := fun b hb => (Finset.mem_filter.1 hb).2
    choose! a ha using this
    exact Finset.card_le_card_of_injOn (fun b => coord hBr b (a b)) (fun b hb => ha b hb)
      fun b _ b' _ e => (coord_inj hBr e).1
  have h2 : m ≤ (Finset.univ \ bad).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨I, hI, hc⟩ := Finset.exists_subset_card_eq h2
  refine ⟨I, hc, fun f c hcs hmem => ?_⟩
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hmem
  exact (Finset.mem_sdiff.1 (hI hb)).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, _, hcs⟩)

end SGF.Interp
