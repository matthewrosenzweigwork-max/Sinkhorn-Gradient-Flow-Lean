module

public import SinkhornGradientFlow.Slow.Defs

/-! # Proposition C.11: multi-indices of `(z, H)` and the choice of the polynomial basis (l. 17627–17656) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

section indices

theorem mem_ofOrder {ι : Type} [Fintype ι] {n : ℕ} {α : ι →₀ ℕ} : α ∈ ofOrder ι n ↔ Finsupp.degree α = n := by
  classical
  rw [ofOrder, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  exact ⟨fun h => h.1, fun h => ⟨h, Finset.subset_univ _⟩⟩

variable {J e e' : ℕ}

theorem mem_orders {a b : ℕ} {α : Ix J e e'} : α ∈ orders J e e' a b ↔ a ≤ Finsupp.degree α ∧ Finsupp.degree α ≤ b := by
  classical
  rw [orders, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [mem_ofOrder] at h
    rw [h]
    exact Finset.mem_Icc.1 hk
  · exact fun h => ⟨_, Finset.mem_Icc.2 h, mem_ofOrder.2 rfl⟩

/-- the multi-index with block part `β` and exponent `l` of `H` -/
@[expose] def mkIx (β : Bx J e e' →₀ ℕ) (l : ℕ) : Ix J e e' := Finsupp.equivFunOnFinite.symm (Sum.elim (fun s => β s) fun _ => l)

@[simp] theorem zPart_mkIx (β : Bx J e e' →₀ ℕ) (l : ℕ) : zPart (mkIx β l) = β := by
  ext s
  rfl

@[simp] theorem hPart_mkIx (β : Bx J e e' →₀ ℕ) (l : ℕ) : hPart (mkIx β l) = l := rfl

theorem zPart_apply (α : Ix J e e') (s : Bx J e e') : zPart α s = α (.inl s) := rfl

@[simp] theorem zPart_zero : zPart (0 : Ix J e e') = 0 := by
  ext s
  rfl

theorem ix_ext {α γ : Ix J e e'} (h1 : zPart α = zPart γ) (h2 : hPart α = hPart γ) : α = γ := by
  ext s
  rcases s with s | s
  · exact congrArg (fun f => f s) h1
  · exact h2

@[simp] theorem mkIx_parts (α : Ix J e e') : mkIx (zPart α) (hPart α) = α := ix_ext (by simp) (by simp)

theorem degree_eq (α : Ix J e e') : Finsupp.degree α = Finsupp.degree (zPart α) + hPart α := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp [zPart_apply, hPart]

theorem continuous_monomialAt {ι : Type} [Fintype ι] (α : ι →₀ ℕ) : Continuous (monomialAt α) := by
  unfold monomialAt
  exact continuous_finsetProd _ fun i _ => (PiLp.continuous_apply 2 _ i).pow _

@[simp] theorem monomialAt_zero {ι : Type} [Fintype ι] (x : EuclideanSpace ℝ ι) : monomialAt 0 x = 1 := by simp [monomialAt]

theorem monomialAt_eq (α : Ix J e e') (x : Jt J e e') :
    monomialAt α x = monomialAt (zPart α) (blocks x) * lastCoord x ^ hPart α := by
  have h : ∏ u : Unit, x (.inr u) ^ α (.inr u) = lastCoord x ^ hPart α := by rw [Fintype.prod_unique]; rfl
  rw [monomialAt, Fintype.prod_sum_type, h]
  rfl

end indices

variable {J e e' : ℕ} [NeZero J]

namespace Data

@[simp] theorem blocks_at' (D : Data J e e') (ij : Fin D.S.n × Fin D.S'.n) (H : ℝ) : blocks (D.at' ij H) = D.site ij := rfl

@[simp] theorem lastCoord_at' (D : Data J e e') (ij : Fin D.S.n × Fin D.S'.n) (H : ℝ) : lastCoord (D.at' ij H) = H := rfl

/-- the weights of the site pairs -/
@[expose] def wt (D : Data J e e') (ij : Fin D.S.n × Fin D.S'.n) : ℝ := D.S.a ij.1 * D.S'.a ij.2

theorem wt_pos (D : Data J e e') (ij) : 0 < D.wt ij := mul_pos (D.pair.code.pos _) (D.pair.code'.pos _)

theorem sum_wt (D : Data J e e') : ∑ ij, D.wt ij = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [wt, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [D.pair.code.sum_one, D.pair.code'.sum_one, one_mul]

theorem nonempty_sites (D : Data J e e') : Nonempty (Fin D.S.n × Fin D.S'.n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := D.sum_wt
  rw [Finset.univ_eq_empty, Finset.sum_empty] at this
  exact zero_ne_one this

theorem wt_le_one (D : Data J e e') (ij) : D.wt ij ≤ 1 := by
  rw [← D.sum_wt]
  exact Finset.single_le_sum (fun i _ => (D.wt_pos i).le) (Finset.mem_univ ij)

variable (D : Data J e e')

/-- the values of a block monomial at the site pairs -/
@[expose] def siteVal (β : Bx J e e' →₀ ℕ) (ij : Fin D.S.n × Fin D.S'.n) : ℝ := monomialAt β (D.site ij)

theorem selection_step (k : ℕ) : ∃ b : Set (Bx J e e' →₀ ℕ), 0 ∈ b ∧ (∀ β ∈ b, Finsupp.degree β ≤ k) ∧ LinearIndepOn ℝ D.siteVal b ∧
    ∀ α, Finsupp.degree α ≤ k → D.siteVal α ∈ Submodule.span ℝ (D.siteVal '' {β ∈ b | Finsupp.degree β ≤ Finsupp.degree α}) := by
  induction k with
  | zero =>
    have hv : D.siteVal 0 ≠ 0 := fun h => by
      obtain ⟨ij⟩ := D.nonempty_sites
      have := congrFun h ij
      rw [siteVal, monomialAt_zero] at this
      exact one_ne_zero this
    refine ⟨{0}, rfl, fun β hβ => by rw [Set.mem_singleton_iff.1 hβ, map_zero], LinearIndepOn.singleton hv, fun α hα => ?_⟩
    have : α = 0 := (Finsupp.degree_eq_zero_iff α).1 (Nat.le_zero.1 hα)
    subst this
    exact Submodule.subset_span ⟨0, ⟨rfl, le_rfl⟩, rfl⟩
  | succ k ih =>
    obtain ⟨b, h0, h1, h2, h3⟩ := ih
    obtain ⟨b', hb1, hb2, hb3, hb4⟩ := exists_linearIndepOn_extension h2 (show b ⊆ {β | Finsupp.degree β ≤ k + 1} from fun β hβ => (h1 β hβ).trans (Nat.le_succ k))
    refine ⟨b', hb2 h0, fun β hβ => hb1 hβ, hb4, fun α hα => ?_⟩
    rcases Nat.lt_or_ge (Finsupp.degree α) (k + 1) with h | h
    · exact Submodule.span_mono (Set.image_mono (show {β ∈ b | Finsupp.degree β ≤ Finsupp.degree α} ⊆ {β ∈ b' | Finsupp.degree β ≤ Finsupp.degree α} from
        fun β hβ => ⟨hb2 hβ.1, hβ.2⟩)) (h3 α (Nat.lt_succ_iff.1 h))
    · refine Submodule.span_mono (Set.image_mono (show b' ⊆ {β ∈ b' | Finsupp.degree β ≤ Finsupp.degree α} from
        fun β hβ => ⟨hβ, (show Finsupp.degree β ≤ k + 1 from hb1 hβ).trans h⟩)) (hb3 ⟨α, hα, rfl⟩)

/-- **l. 17629–17640**: a selection exists -/
theorem selection_exists : Nonempty D.Selection := by
  classical
  obtain ⟨b, h0, h1, h2, h3⟩ := D.selection_step 48
  have fin : b.Finite := by
    refine ((Finset.Icc 0 48).biUnion (ofOrder (Bx J e e'))).finite_toSet.subset fun β hβ => ?_
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨_, Finset.mem_Icc.2 ⟨Nat.zero_le _, h1 β hβ⟩, mem_ofOrder.2 rfl⟩
  have rep : ∀ α, ∃ c : (Bx J e e' →₀ ℕ) → ℝ, Finsupp.degree α ≤ 48 → ∀ ij, monomialAt α (D.site ij) =
      ∑ β ∈ fin.toFinset with Finsupp.degree β ≤ Finsupp.degree α, c β * monomialAt β (D.site ij) := fun α => by
    by_cases hα : Finsupp.degree α ≤ 48
    · have := h3 α hα
      rw [show {β ∈ b | Finsupp.degree β ≤ Finsupp.degree α} = ↑(fin.toFinset.filter fun β => Finsupp.degree β ≤ Finsupp.degree α) by ext; simp,
        Submodule.mem_span_image_finset_iff_exists_fun] at this
      obtain ⟨c, hc⟩ := this
      refine ⟨fun β => if hβ : β ∈ fin.toFinset.filter (fun β => Finsupp.degree β ≤ Finsupp.degree α) then c ⟨β, hβ⟩ else 0, fun _ ij => ?_⟩
      have := congrFun hc ij
      rw [Finset.sum_apply] at this
      refine this.symm.trans ?_
      rw [← Finset.sum_coe_sort (fin.toFinset.filter fun β => Finsupp.degree β ≤ Finsupp.degree α)]
      exact Finset.sum_congr rfl fun β _ => by beta_reduce; rw [dite_eq_left β.2]; rfl
    · exact ⟨0, fun h => absurd h hα⟩
  choose c hc using rep
  exact ⟨⟨fin.toFinset, c, fun β hβ => h1 β (fin.mem_toFinset.1 hβ), fin.mem_toFinset.2 h0, by
    have : LinearIndependent ℝ fun β : b => D.siteVal β := h2
    exact this.comp (fun β : fin.toFinset => (⟨β.1, fin.mem_toFinset.1 β.2⟩ : b)) fun x y h => Subtype.ext (congrArg (fun z : b => z.1) h), fun α _ hα => hc α hα⟩⟩

variable {D}

theorem Selection.chg_self (s : D.Selection) (α : Ix J e e') : s.chg α α = 1 := by rw [Selection.chg, ite_eq_left rfl]

theorem Selection.chg_of_mem (s : D.Selection) {α γ : Ix J e e'} (h : zPart α ∈ s.sel) (ne : α ≠ γ) : s.chg α γ = 0 := by
  rw [Selection.chg, ite_eq_right ne, ite_eq_right fun c => c.1 h]

theorem Selection.degree_le_of_chg (s : D.Selection) {α γ : Ix J e e'} (h : s.chg α γ ≠ 0) : Finsupp.degree γ ≤ Finsupp.degree α := by
  classical
  by_cases e : α = γ
  · rw [e]
  · rw [Selection.chg, ite_eq_right e] at h
    split_ifs at h with c
    · rw [degree_eq γ, degree_eq α, c.2.2.1]
      exact Nat.add_le_add_right c.2.2.2 _
    · exact absurd rfl h

open Classical in
/-- for a rejected `z^β` the row of the change of basis runs over the selected monomials with the same power of `H` -/
theorem Selection.sum_chg (s : D.Selection) {α : Ix J e e'} (h : zPart α ∉ s.sel) (I : Finset (Ix J e e')) (hα : α ∈ I) (g : Ix J e e' → ℝ) :
    ∑ γ ∈ I, s.chg α γ * g γ = g α + ∑ β ∈ s.sel with Finsupp.degree β ≤ Finsupp.degree (zPart α) ∧ mkIx β (hPart α) ∈ I,
      s.c (zPart α) β * g (mkIx β (hPart α)) := by
  classical
  rw [← Finset.add_sum_erase I _ hα, s.chg_self, one_mul]
  congr 1
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (I.erase α) fun γ => zPart γ ∈ s.sel ∧ hPart γ = hPart α ∧ Finsupp.degree (zPart γ) ≤ Finsupp.degree (zPart α)]
  rw [Finset.sum_eq_zero (s := (I.erase α).filter fun γ => ¬_) fun γ hγ => ?_, add_zero]
  · refine Finset.sum_nbij' (fun β => mkIx β (hPart α)) zPart ?_ ?_ ?_ ?_ ?_
    · intro β hβ
      rw [Finset.mem_filter] at hβ
      rw [Finset.mem_filter, Finset.mem_erase, zPart_mkIx, hPart_mkIx]
      exact ⟨⟨fun c => h (by rw [← c, zPart_mkIx]; exact hβ.1), hβ.2.2⟩, hβ.1, rfl, hβ.2.1⟩
    · intro γ hγ
      rw [Finset.mem_filter, Finset.mem_erase] at hγ
      rw [Finset.mem_filter, ← hγ.2.2.1, mkIx_parts]
      exact ⟨hγ.2.1, hγ.2.2.2, hγ.1.2⟩
    · exact fun β _ => zPart_mkIx _ _
    · intro γ hγ
      rw [Finset.mem_filter] at hγ
      rw [← hγ.2.2.1, mkIx_parts]
    · intro β hβ
      rw [Finset.mem_filter] at hβ
      rw [Selection.chg, ite_eq_right (fun c => h (by rw [c, zPart_mkIx]; exact hβ.1)), zPart_mkIx, hPart_mkIx, ite_eq_left ⟨h, hβ.1, rfl, hβ.2.1⟩]
  · rw [Finset.mem_filter, Finset.mem_erase] at hγ
    rw [Selection.chg, ite_eq_right (Ne.symm hγ.1.1), ite_eq_right fun c => hγ.2 ⟨c.2.1, c.2.2.1, c.2.2.2⟩, zero_mul]

theorem Selection.bas_of_mem (s : D.Selection) {α : Ix J e e'} (h : zPart α ∈ s.sel) (x) : s.bas α x = monomialAt α x := by
  rw [Selection.bas, ite_eq_left h]

theorem Selection.bas_of_notMem (s : D.Selection) {α : Ix J e e'} (h : zPart α ∉ s.sel) (x) : s.bas α x = monomialAt α x -
    ∑ β ∈ s.sel with Finsupp.degree β ≤ Finsupp.degree (zPart α), s.c (zPart α) β * monomialAt (mkIx β (hPart α)) x := by
  rw [Selection.bas, ite_eq_right h, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [monomialAt_eq (mkIx β _), zPart_mkIx, hPart_mkIx, mul_assoc]

/-- **l. 17629–17656**: the change of basis is triangular in the degree and invertible on each degree; constants cancel in
differences -/
theorem basis_change (s : D.Selection) :
    (∀ α ∈ orders J e e' 1 48, ∀ x y, monomialAt α x - monomialAt α y =
      ∑ γ ∈ orders J e e' 1 48, s.chg α γ * (s.bas γ x - s.bas γ y)) ∧
    (∀ α γ, s.chg α γ ≠ 0 → Finsupp.degree γ ≤ Finsupp.degree α) ∧
    ∀ j ∈ Finset.Icc 1 48, ∀ b : Ix J e e' → ℝ,
      (∀ α ∈ ofOrder (Bx J e e' ⊕ Unit) j, ∑ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, s.chg α γ * b γ = 0) →
        ∀ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, b γ = 0 := by
  classical
  refine ⟨fun α hα x y => ?_, fun α γ h => s.degree_le_of_chg h, fun j _ b hb γ hγ => ?_⟩
  · by_cases h : zPart α ∈ s.sel
    · rw [Finset.sum_eq_single α (fun γ _ ne => by rw [s.chg_of_mem h ne.symm, zero_mul]) fun c => absurd hα c, s.chg_self, one_mul,
        s.bas_of_mem h, s.bas_of_mem h]
    · rw [s.sum_chg h _ hα, s.bas_of_notMem h, s.bas_of_notMem h, ← Finset.filter_filter]
      have hmem : ∀ β ∈ s.sel.filter fun β => Finsupp.degree β ≤ Finsupp.degree (zPart α),
          s.c (zPart α) β * (s.bas (mkIx β (hPart α)) x - s.bas (mkIx β (hPart α)) y) =
            s.c (zPart α) β * monomialAt (mkIx β (hPart α)) x - s.c (zPart α) β * monomialAt (mkIx β (hPart α)) y := fun β hβ => by
        rw [Finset.mem_filter] at hβ
        rw [s.bas_of_mem (by rw [zPart_mkIx]; exact hβ.1), s.bas_of_mem (by rw [zPart_mkIx]; exact hβ.1), mul_sub]
      have e := Finset.sum_filter_of_ne (s := s.sel.filter fun β => Finsupp.degree β ≤ Finsupp.degree (zPart α))
        (f := fun β => s.c (zPart α) β * (s.bas (mkIx β (hPart α)) x - s.bas (mkIx β (hPart α)) y))
        (p := fun β => mkIx β (hPart α) ∈ orders J e e' 1 48) ?_
      · rw [e, Finset.sum_congr rfl hmem, Finset.sum_sub_distrib]
        ring
      · intro β hβ ne
        rw [mem_orders] at hα ⊢
        rw [Finset.mem_filter] at hβ
        have h1 := degree_eq (mkIx β (hPart α))
        have h2 := degree_eq α
        rw [zPart_mkIx, hPart_mkIx] at h1
        refine ⟨Nat.one_le_iff_ne_zero.2 fun c => ne ?_, by omega⟩
        have z0 : zPart (0 : Ix J e e') ∈ s.sel := by rw [zPart_zero]; exact s.zero_mem
        rw [(Finsupp.degree_eq_zero_iff _).1 c, s.bas_of_mem z0, s.bas_of_mem z0, monomialAt_zero, monomialAt_zero, sub_self, mul_zero]
  · by_cases h : zPart γ ∈ s.sel
    · have := hb γ hγ
      rwa [Finset.sum_eq_single γ (fun γ' _ ne => by rw [s.chg_of_mem h ne.symm, zero_mul]) fun c => absurd hγ c, s.chg_self, one_mul] at this
    · have := hb γ hγ
      rw [s.sum_chg h _ hγ, Finset.sum_eq_zero, add_zero] at this
      · exact this
      · intro β hβ
        rw [Finset.mem_filter] at hβ
        have h1 := hb _ hβ.2.2
        rw [Finset.sum_eq_single (mkIx β (hPart γ)) (fun γ' _ ne => by rw [s.chg_of_mem (by rw [zPart_mkIx]; exact hβ.1) ne.symm, zero_mul]) fun c => absurd hβ.2.2 c,
          s.chg_self, one_mul] at h1
        rw [h1, mul_zero]

end Data

end SGF.SlowText
