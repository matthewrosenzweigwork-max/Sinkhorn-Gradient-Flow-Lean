module

public import SinkhornGradientFlow.Slow.Poly
import SinkhornGradientFlow.Independent.CodeRank

/-! # Proposition C.11: the entries of `A` at the sites and the lower bound for the Gram matrix (l. 17643–17665, 17832–17846) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

/-- a continuous family of positive quadratic forms over a compact set is bounded below -/
theorem exists_form_lower {P κ : Type*} [TopologicalSpace P] [Fintype κ] {K : Set P} (hK : IsCompact K) {q : P → (κ → ℝ) → ℝ}
    (hq : Continuous (Function.uncurry q)) (hh : ∀ p r b, q p (r • b) = r ^ 2 * q p b) (hpos : ∀ p ∈ K, ∀ b, b ≠ 0 → 0 < q p b) :
    ∃ c > 0, ∀ p ∈ K, ∀ b, c * ∑ k, b k ^ 2 ≤ q p b := by
  classical
  have cs : IsCompact {b : κ → ℝ | ∑ k, b k ^ 2 = 1} := by
    refine (isCompact_univ_pi fun _ : κ => CompactIccSpace.isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun b (hb : ∑ k, b k ^ 2 = 1) k _ => ?_
    have h1 : b k ^ 2 ≤ 1 := hb ▸ Finset.single_le_sum (fun k _ => sq_nonneg (b k)) (Finset.mem_univ k)
    exact abs_le.1 ((sq_le_one_iff_abs_le_one (b k)).1 h1)
  obtain ⟨c, c0, hc⟩ := (hK.prod cs).exists_forall_le' (a := 0) hq.continuousOn fun x hx => hpos x.1 hx.1 x.2 fun h => by
    have h1 : ∑ k, x.2 k ^ 2 = 1 := hx.2
    simp [h] at h1
  refine ⟨c, c0, fun p hp b => ?_⟩
  set n := √(∑ k, b k ^ 2) with hn
  have hn2 : n ^ 2 = ∑ k, b k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
  rcases eq_or_ne n 0 with h | h
  · have hb : b = 0 := by
      rw [h, zero_pow two_ne_zero] at hn2
      funext k
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (b k)).1 hn2.symm k (Finset.mem_univ k)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have := hh p 0 0
    rw [smul_zero, zero_pow two_ne_zero, zero_mul] at this
    rw [hb, this]
    simp
  · have h1 : b = n • (n⁻¹ • b) := by rw [smul_smul, mul_inv_cancel₀ h, one_smul]
    have h2 : ∑ k, (n⁻¹ • b) k ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [← hn2, ← mul_pow, inv_mul_cancel₀ h, one_pow]
    have h3 := hc (p, n⁻¹ • b) ⟨hp, h2⟩
    rw [h1, hh, ← h1, ← hn2, mul_comm]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg n)

theorem sum_fiber {A B : Type*} [DecidableEq B] {I : Finset A} {g : A → B} (inj : Set.InjOn g I) (c : A → ℝ) {γ : A} (hγ : γ ∈ I) :
    ∑ γ' ∈ I with g γ' = g γ, c γ' = c γ :=
  Finset.sum_eq_single_of_mem γ (Finset.mem_filter.2 ⟨hγ, rfl⟩) fun _ h ne =>
    absurd (inj (Finset.mem_coe.2 (Finset.mem_filter.1 h).1) (Finset.mem_coe.2 hγ) (Finset.mem_filter.1 h).2) ne

/-- a family on a finite set, extended by zero -/
def ext0 {A : Type*} (I : Finset A) (b : I → ℝ) (γ : A) : ℝ := by classical exact if h : γ ∈ I then b ⟨γ, h⟩ else 0

theorem ext0_coe {A : Type*} (I : Finset A) (b : I → ℝ) (γ : I) : ext0 I b γ = b γ := by
  rw [ext0, dite_eq_left γ.2]

section block

variable {J e : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {η : ℝ} {S : SiteArray J e}

/-- monomials of degree at most 23 are independent at the sites of one array -/
theorem block_zero (H : S.IsCode v η) {A : Type*} (I : Finset A) (g : A → (Fin (J - 1) ⊕ Fin e) →₀ ℕ) (inj : Set.InjOn g I)
    (hI : ∀ γ ∈ I, Finsupp.degree (g γ) ≤ 23) (c : A → ℝ) (h : ∀ i, ∑ γ ∈ I, c γ * monomialAt (g γ) (S.x i) = 0) : ∀ γ ∈ I, c γ = 0 := by
  classical
  set P : MvPolynomial (Fin (J - 1) ⊕ Fin e) ℝ := ∑ γ ∈ I, MvPolynomial.monomial (g γ) (c γ) with hP
  have deg : P.totalDegree ≤ 23 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun γ hγ => (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have := hI γ hγ
    rwa [Finsupp.degree_eq_sum, ← Finsupp.sum_fintype (g γ) (fun _ k => k) fun _ => rfl] at this
  have ev : ∀ i, MvPolynomial.eval (S.x i) P = 0 := fun i => by
    rw [hP, map_sum, ← h i]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have e : MvPolynomial.monomial (g γ) (c γ) = MvPolynomial.C (c γ) * MvPolynomial.monomial (g γ) 1 := by rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [e, map_mul, MvPolynomial.eval_C, ← Mom.eval_monomial_one]
  have := H.group_injective 0 P 0 deg (by rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le _) fun i _ => by rw [ev, map_zero]
  intro γ hγ
  have h2 : P.coeff (g γ) = (0 : MvPolynomial (Fin (J - 1) ⊕ Fin e) ℝ).coeff (g γ) := by rw [this]
  rw [hP, MvPolynomial.coeff_sum] at h2
  simp only [MvPolynomial.coeff_monomial] at h2
  rw [← Finset.sum_filter] at h2
  simp only [eq_comm (a := g γ)] at h2
  rw [← sum_fiber inj c hγ, h2]
  rfl

end block

variable {J e e' : ℕ} [NeZero J]

/-- the first and the second block of a multi-index -/
def fst (β : Bx J e e' →₀ ℕ) : (Fin (J - 1) ⊕ Fin e) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => β (.inl s)
def snd (β : Bx J e e' →₀ ℕ) : (Fin (J - 1) ⊕ Fin e') →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => β (.inr s)

theorem fst_snd_ext {β γ : Bx J e e' →₀ ℕ} (h1 : fst β = fst γ) (h2 : snd β = snd γ) : β = γ := by
  ext s
  rcases s with s | s
  · exact congrArg (fun f => f s) h1
  · exact congrArg (fun f => f s) h2

theorem degree_fst_snd (β : Bx J e e' →₀ ℕ) : Finsupp.degree β = Finsupp.degree (fst β) + Finsupp.degree (snd β) := by
  simp only [Finsupp.degree_eq_sum]
  rw [Fintype.sum_sum_type]
  rfl

theorem monomialAt_joinE (β : Bx J e e' →₀ ℕ) (x : EuclideanSpace ℝ (Fin (J - 1) ⊕ Fin e)) (y : EuclideanSpace ℝ (Fin (J - 1) ⊕ Fin e')) :
    monomialAt β (joinE x y) = monomialAt (fst β) x * monomialAt (snd β) y := by
  rw [monomialAt, Fintype.prod_sum_type]
  rfl

namespace Data

variable {D : Data J e e'}

/-- monomials in both blocks of total degree at most 23 are independent at the site pairs -/
theorem low_zero (D : Data J e e') {A : Type*} (I : Finset A) (g : A → Bx J e e' →₀ ℕ) (inj : Set.InjOn g I)
    (hI : ∀ γ ∈ I, Finsupp.degree (g γ) ≤ 23) (c : A → ℝ) (h : ∀ ij, ∑ γ ∈ I, c γ * monomialAt (g γ) (D.site ij) = 0) : ∀ γ ∈ I, c γ = 0 := by
  classical
  intro γ₀ hγ₀
  have h1 : ∀ j, ∑ γ ∈ I with fst (g γ) = fst (g γ₀), c γ * monomialAt (snd (g γ)) (D.S'.x j) = 0 := fun j => by
    refine block_zero D.pair.code (I.image fun γ => fst (g γ)) id Function.injective_id.injOn (fun b hb => ?_)
      (fun b => ∑ γ ∈ I with fst (g γ) = b, c γ * monomialAt (snd (g γ)) (D.S'.x j)) (fun i => ?_) (fst (g γ₀)) (Finset.mem_image_of_mem _ hγ₀)
    · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hb
      have := hI γ hγ
      rw [degree_fst_snd] at this
      exact (Nat.le_add_right _ _).trans this
    · rw [← h (i, j), ← Finset.sum_fiberwise_of_maps_to (g := fun γ => fst (g γ)) (t := I.image fun γ => fst (g γ)) fun γ hγ => Finset.mem_image_of_mem _ hγ]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [site, monomialAt_joinE, (Finset.mem_filter.1 hγ).2, id]
      ring
  refine block_zero D.pair.code' (I.filter fun γ => fst (g γ) = fst (g γ₀)) (fun γ => snd (g γ)) (fun γ hγ γ' hγ' e => ?_) (fun γ hγ => ?_) c h1 γ₀
    (Finset.mem_filter.2 ⟨hγ₀, rfl⟩)
  · rw [Finset.mem_coe, Finset.mem_filter] at hγ hγ'
    exact inj hγ.1 hγ'.1 (fst_snd_ext (hγ.2.trans hγ'.2.symm) e)
  · have := hI γ (Finset.mem_filter.1 hγ).1
    rw [degree_fst_snd] at this
    exact (Nat.le_add_left _ _).trans this

/-- all block monomials of degree at most 23 are selected -/
theorem Selection.mem_of_degree_le (s : D.Selection) {β : Bx J e e' →₀ ℕ} (h : Finsupp.degree β ≤ 23) : β ∈ s.sel := by
  classical
  by_contra hβ
  have hI : ∀ γ ∈ insert β (s.sel.filter fun γ => Finsupp.degree γ ≤ Finsupp.degree β), Finsupp.degree γ ≤ 23 := fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with hγ | hγ
    · rw [hγ]; exact h
    · have h' := (Finset.mem_filter.1 hγ).2
      exact h'.trans h
  have hn : β ∉ s.sel.filter fun γ => Finsupp.degree γ ≤ Finsupp.degree β := fun c => hβ (Finset.mem_filter.1 c).1
  have := D.low_zero _ id Function.injective_id.injOn hI (fun γ => if γ = β then 1 else -s.c β γ) (fun ij => by
    simp only [id]
    rw [Finset.sum_insert hn, ite_eq_left rfl, one_mul, s.repl β hβ (h.trans (by norm_num)) ij, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have ne : γ ≠ β := fun c => hn (by rw [c] at hγ; exact hγ)
    rw [ite_eq_right ne]
    ring) β (Finset.mem_insert_self _ _)
  rw [ite_eq_left rfl] at this
  exact one_ne_zero this

theorem Selection.bas_at' (s : D.Selection) {α : Ix J e e'} (h : zPart α ∉ s.sel) (hα : Finsupp.degree α ≤ 48) (ij H) : s.bas α (D.at' ij H) = 0 := by
  rw [Selection.bas, ite_eq_right h, monomialAt_eq, blocks_at', lastCoord_at', s.repl _ h ((degree_eq α ▸ Nat.le_add_right _ _).trans hα), sub_self]

theorem Selection.mem_idxA (s : D.Selection) {α : Ix J e e'} : α ∈ s.idxA ↔ α ∈ orders J e e' 1 48 ∧ ¬(zPart α ∈ s.sel ∧ 1 ≤ hPart α) := by
  rw [Selection.idxA, Finset.mem_filter]

theorem Selection.mem_idxR (s : D.Selection) {α : Ix J e e'} : α ∈ s.idxR ↔ α ∈ orders J e e' 1 48 ∧ zPart α ∈ s.sel ∧ 1 ≤ hPart α := by
  rw [Selection.idxR, Finset.mem_filter]

theorem Selection.mem_idxA0 (s : D.Selection) {α : Ix J e e'} : α ∈ s.idxA0 ↔ α ∈ s.idxA ∧ Finsupp.degree α < 24 := by
  rw [Selection.idxA0, Finset.mem_filter]

theorem Selection.mem_idxA1 (s : D.Selection) {α : Ix J e e'} : α ∈ s.idxA1 ↔ α ∈ s.idxA ∧ 24 ≤ Finsupp.degree α := by
  rw [Selection.idxA1, Finset.mem_filter]

/-- an entry of `A` of degree below 24 is a monomial in `z` -/
theorem Selection.idxA0_spec (s : D.Selection) {α : Ix J e e'} (h : α ∈ s.idxA) (h2 : Finsupp.degree α < 24) : hPart α = 0 ∧ zPart α ∈ s.sel ∧ 1 ≤ Finsupp.degree α := by
  have hz : zPart α ∈ s.sel := s.mem_of_degree_le ((degree_eq α ▸ Nat.le_add_right _ _).trans (Nat.lt_succ_iff.1 h2))
  rw [s.mem_idxA] at h
  exact ⟨by_contra fun c => h.2 ⟨hz, Nat.one_le_iff_ne_zero.2 c⟩, hz, (mem_orders.1 h.1).1⟩

/-- one component of a combination of gradients -/
theorem component (I : Finset (Ix J e e')) (b : Ix J e e' → ℝ) (x : Jt J e e') (r : Bx J e e') :
    blocks (∑ γ ∈ I, b γ • gradient (monomialAt γ) x) r =
      ∑ γ ∈ I, b γ * (lastCoord x ^ hPart γ * ((zPart γ r : ℝ) * monomialAt (zPart γ - Finsupp.single r 1) (blocks x))) := by
  classical
  rw [blocks_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [blocks_smul, blocks_gradient_monomialAt, PiLp.smul_apply, PiLp.smul_apply, gradient_monomialAt_apply, smul_eq_mul, smul_eq_mul]

/-- the gradients of the entries of `A` of degree below 24 are independent at the sites -/
theorem Selection.gradient_zero (s : D.Selection) (b : Ix J e e' → ℝ)
    (h1 : ∀ ij, ∑ γ ∈ s.idxA0, b γ • gradient (monomialAt γ) (D.at' ij 0) = 0) : ∀ γ ∈ s.idxA0, b γ = 0 := by
  classical
  intro γ₀ hγ₀
  have spec : ∀ γ ∈ s.idxA0, hPart γ = 0 ∧ 1 ≤ Finsupp.degree γ ∧ Finsupp.degree γ < 24 := fun γ hγ => by
    have h := s.mem_idxA0.1 hγ
    exact ⟨(s.idxA0_spec h.1 h.2).1, (s.idxA0_spec h.1 h.2).2.2, h.2⟩
  obtain ⟨r, hr⟩ : ∃ r, zPart γ₀ r ≠ 0 := by
    by_contra hall
    push Not at hall
    have : zPart γ₀ = 0 := Finsupp.ext hall
    have h3 := degree_eq γ₀
    have h4 := spec γ₀ hγ₀
    rw [this, h4.1, map_zero] at h3
    omega
  have h2 : ∀ ij, ∑ γ ∈ s.idxA0, b γ * ((zPart γ r : ℝ) * monomialAt (zPart γ - Finsupp.single r 1) (D.site ij)) = 0 := fun ij => by
    have h3 := component s.idxA0 b (D.at' ij 0) r
    rw [h1 ij] at h3
    refine Eq.trans (Finset.sum_congr rfl fun γ hγ => ?_) h3.symm
    rw [(spec γ hγ).1, pow_zero, one_mul, blocks_at']
  set I : Finset (Ix J e e') := s.idxA0.filter fun γ => zPart γ r ≠ 0 with hI
  have inj : Set.InjOn (fun γ : Ix J e e' => zPart γ - Finsupp.single r 1) I := fun γ hγ γ' hγ' h => by
    rw [Finset.mem_coe, Finset.mem_filter] at hγ hγ'
    have e1 : zPart γ = zPart γ' := by
      rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hγ.2)), ← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hγ'.2))]
      exact congrArg (· + Finsupp.single r 1) h
    exact ix_ext e1 ((spec γ hγ.1).1.trans (spec γ' hγ'.1).1.symm)
  have hdeg : ∀ γ ∈ I, Finsupp.degree (zPart γ - Finsupp.single r 1) ≤ 23 := fun γ hγ => by
    have h5 := (spec γ (Finset.mem_filter.1 hγ).1).2.2
    rw [degree_eq] at h5
    have h6 : Finsupp.degree (zPart γ) ≤ 23 := by omega
    exact le_trans (Finsupp.degree_mono tsub_le_self) h6
  have hsum : ∀ ij, ∑ γ ∈ I, (b γ * (zPart γ r : ℝ)) * monomialAt (zPart γ - Finsupp.single r 1) (D.site ij) = 0 := fun ij => by
    rw [← h2 ij, hI, Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs with h
    · exact mul_assoc _ _ _
    · push Not at h
      rw [h, Nat.cast_zero, zero_mul, mul_zero]
  have h4 := D.low_zero I _ inj hdeg (fun γ => b γ * (zPart γ r : ℝ)) hsum γ₀ (Finset.mem_filter.2 ⟨hγ₀, hr⟩)
  exact (mul_eq_zero.1 h4).resolve_right (Nat.cast_ne_zero.2 hr)

/-- **l. 17643–17650, 17810–17811 and 17832–17846**: at the sites the entries of `A` do not depend on `H`; those of degree below
24 are functions of `z` alone, and the gradients of their combinations are nondegenerate at the sites -/
theorem a_entries (s : D.Selection) :
    (∀ α ∈ s.idxA, (∀ ij H H', s.bas α (D.at' ij H) = s.bas α (D.at' ij H')) ∧
      (∀ ij H, deriv (fun y => s.bas α (D.at' ij y)) H = 0) ∧ (Finsupp.degree α < 24 → hPart α = 0)) ∧
    ∃ c > 0, ∀ b : Ix J e e' → ℝ, c * ∑ γ ∈ s.idxA0, b γ ^ 2 ≤
      ∑ i, ∑ j, D.S.a i * D.S'.a j * ‖∑ γ ∈ s.idxA0, b γ • gradient (s.bas γ) (D.at' (i, j) 0)‖ ^ 2 := by
  classical
  have h0 : ∀ α ∈ s.idxA, ∀ ij H H', s.bas α (D.at' ij H) = s.bas α (D.at' ij H') := fun α hα ij H H' => by
    rw [s.mem_idxA, mem_orders] at hα
    by_cases h : zPart α ∈ s.sel
    · have hl : hPart α = 0 := by_contra fun c => hα.2 ⟨h, Nat.one_le_iff_ne_zero.2 c⟩
      rw [s.bas_of_mem h, s.bas_of_mem h, monomialAt_eq, monomialAt_eq, hl, pow_zero, pow_zero]
      rfl
    · rw [s.bas_at' h hα.1.2, s.bas_at' h hα.1.2]
  refine ⟨fun α hα => ⟨h0 α hα, fun ij H => ?_, fun h => (s.idxA0_spec hα h).1⟩, ?_⟩
  · rw [show (fun y => s.bas α (D.at' ij y)) = fun _ => s.bas α (D.at' ij 0) from funext fun y => h0 α hα ij y 0]
    exact deriv_const _ _
  -- the quadratic form of the gradients
  set q : Unit → (s.idxA0 → ℝ) → ℝ := fun _ b => ∑ ij, D.wt ij * ‖∑ γ : s.idxA0, b γ • gradient (s.bas γ) (D.at' ij 0)‖ ^ 2 with hq
  have hbas : ∀ γ ∈ s.idxA0, s.bas γ = monomialAt γ := fun γ hγ => funext fun x => by
    have := s.mem_idxA0.1 hγ
    exact s.bas_of_mem (s.idxA0_spec this.1 this.2).2.1 x
  have hqc : Continuous (Function.uncurry q) := by
    unfold Function.uncurry
    fun_prop
  have hqh : ∀ p r b, q p (r • b) = r ^ 2 * q p b := fun _ r b => by
    simp only [hq, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij _ => by ring
  have hqp : ∀ p ∈ (univ : Set Unit), ∀ b, b ≠ 0 → 0 < q p b := fun _ _ b hb => by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun ij _ => mul_nonneg (D.wt_pos ij).le (sq_nonneg _)) fun hz => hb ?_
    have h1 : ∀ ij, ∑ γ ∈ s.idxA0, ext0 s.idxA0 b γ • gradient (monomialAt γ) (D.at' ij 0) = 0 := fun ij => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun ij _ => mul_nonneg (D.wt_pos ij).le (sq_nonneg _)).1 hz.symm ij (Finset.mem_univ ij)
      have h2 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (D.wt_pos ij).ne'))
      rw [← h2, ← Finset.sum_coe_sort s.idxA0]
      exact Finset.sum_congr rfl fun γ _ => by rw [ext0_coe, hbas γ γ.2]
    funext γ₀
    rw [← ext0_coe s.idxA0 b γ₀]
    exact s.gradient_zero _ h1 γ₀ γ₀.2
  obtain ⟨c, c0, hc⟩ := exists_form_lower (K := (univ : Set Unit)) isCompact_univ hqc hqh hqp
  refine ⟨c, c0, fun b => ?_⟩
  have := hc () (mem_univ _) fun γ => b γ
  rw [Finset.sum_coe_sort s.idxA0 fun γ => b γ ^ 2] at this
  refine this.trans (le_of_eq ?_)
  simp only [hq]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_coe_sort s.idxA0 fun γ => b γ • gradient (s.bas γ) (D.at' (i, j) 0)]
  rfl

end Data

end SGF.SlowText
