module

public import SinkhornGradientFlow.Independent.ArraySiteCode

/-! # Lemma `ng:lem:code-array` (line 15969): the sites form a code -/

@[expose] public section

open Finset Matrix MvPolynomial
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.CodeArr

/-! ## derivatives of an even polynomial -/

lemma eval_neg_of_coeffs {σ : Type*} [Fintype σ] [DecidableEq σ] (c : EIdx σ → ℝ) (x : σ → ℝ) :
    MvPolynomial.eval (-x) (∑ α, c α • mono α.1) = MvPolynomial.eval x (∑ α, c α • mono α.1) := by
  rw [map_sum, map_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [smul_eval, smul_eval]
  congr 1
  simp only [mono, map_prod, map_pow, eval_X, Pi.neg_apply]
  have : ∏ i, (-x i) ^ (α.1 i : ℕ) = (-1) ^ (∑ i, (α.1 i : ℕ)) * ∏ i, x i ^ (α.1 i : ℕ) := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => neg_pow _ _
  rw [this, α.2.2.neg_one_pow, one_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the first derivative of `x ↦ P(x)` -/
def d1 (P : MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ∑ i, ev (pderiv i P) x • (EuclideanSpace.proj (𝕜 := ℝ) i)

lemma fderiv_ev (P : MvPolynomial ι ℝ) : fderiv ℝ (fun x => ev P x) = d1 P :=
  funext fun x => (hasFDerivAt_ev P x).fderiv

lemma d1_apply (P : MvPolynomial ι ℝ) (x v : EuclideanSpace ℝ ι) :
    d1 P x v = ∑ i, ev (pderiv i P) x * v i := by
  simp [d1, _root_.sum_apply]

lemma hasFDerivAt_d1 (P : MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (d1 P) (∑ i, (d1 (pderiv i P) x).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i :
      EuclideanSpace ℝ ι →L[ℝ] ℝ)) x := by
  change HasFDerivAt (fun y => ∑ i, ev (pderiv i P) y • (EuclideanSpace.proj (𝕜 := ℝ) i :
    EuclideanSpace ℝ ι →L[ℝ] ℝ)) _ x
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have a : HasFDerivAt (fun y => ev (pderiv i P) y) (d1 (pderiv i P) x) x := hasFDerivAt_ev (pderiv i P) x
  exact a.smul_const (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ)

lemma gradient_ev (P : MvPolynomial ι ℝ) (x w : EuclideanSpace ℝ ι) (h : ∀ i, ev (pderiv i P) x = w i) :
    gradient (fun x => ev P x) x = w := by
  refine ext_inner_right ℝ fun v => ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, fderiv_ev, d1_apply, PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by rw [h]; exact mul_comm _ _

lemma iterated_ev (P : MvPolynomial ι ℝ) (x y z : EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ 2 (fun x => ev P x) x ![y, z] = ∑ i, (∑ j, ev (pderiv j (pderiv i P)) x * y j) * z i := by
  rw [iteratedFDeriv_two_apply, fderiv_ev, (hasFDerivAt_d1 P x).fderiv]
  simp [_root_.sum_apply, d1_apply]

/-- an even function has an odd derivative and an even second derivative -/
lemma neg_derivs (P : MvPolynomial ι ℝ) (h : (fun x : EuclideanSpace ℝ ι => ev P (-x)) = fun x => ev P x)
    (x y z : EuclideanSpace ℝ ι) :
    d1 P (-x) = -d1 P x ∧ iteratedFDeriv ℝ 2 (fun x => ev P x) (-x) ![y, z]
      = iteratedFDeriv ℝ 2 (fun x => ev P x) x ![y, z] := by
  have flip : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : EuclideanSpace ℝ ι → G)
      (x v : EuclideanSpace ℝ ι), fderiv ℝ (fun y => f (-y)) x v = -(fderiv ℝ f (-x) v) := by
    intro G _ _ f x v
    have := (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ ι)).comp_right_fderiv (f := f) (x := x)
    have e : (fun y => f (-y)) = f ∘ (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ ι)) := rfl
    rw [e, this, ContinuousLinearMap.comp_apply]
    change fderiv ℝ f (-x) (-v) = _
    rw [map_neg]
  have odd : ∀ x, d1 P (-x) = -d1 P x := fun x => by
    ext v
    have := flip (fun x => ev P x) x v
    rw [h, fderiv_ev] at this
    rw [_root_.neg_apply, this, neg_neg]
  refine ⟨odd x, ?_⟩
  have second : fderiv ℝ (d1 P) (-x) = fderiv ℝ (d1 P) x := by
    ext v : 1
    have a := flip (d1 P) x v
    have b : (fun y => d1 P (-y)) = fun y => -d1 P y := funext odd
    rw [b, fderiv_fun_neg, _root_.neg_apply] at a
    exact (neg_inj.1 a).symm
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, fderiv_ev, second]

/-! ## the sites form a code -/

namespace Data

variable {J e n : ℕ} [NeZero J] {D : Data J e n} {m : (Fin e → ℕ) → ℝ}

lemma He_y (h : D.Good m) (s : D.Site) (b : Fin (J - 1)) :
    (He 24).eval (D.pos s (.inl b)) = D.w s.1.1.1 b := by
  refine He_gr_sign (h.small _ _) (s.1.1.2.1 b) ?_
  unfold pos
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- opposite or equal special coordinates force the same grid point -/
lemma y_injective (h : D.Good m) (hv : IsCodeFrame J D.v) (hJ : 2 ≤ J) (η0 : 0 < D.η)
    (Zinj : ∀ g, Function.Injective (D.Z g)) : Function.Injective D.pos := by
  rintro ⟨⟨⟨c, k⟩, q⟩, s⟩ ⟨⟨⟨c', k'⟩, q'⟩, s'⟩ eq
  have coord : ∀ b, D.pos (((c, k), q), s) (.inl b) = D.pos (((c', k'), q'), s') (.inl b) :=
    fun b => by rw [eq]
  have cc : c = c' := by
    refine frame_injective hv hJ (PiLp.ext fun b => ?_)
    have a := He_y h (((c, k), q), s) b
    have b' := He_y h (((c', k'), q'), s') b
    rw [coord, b'] at a
    exact mul_left_cancel₀ η0.ne' a.symm
  subst cc
  have mono := fun b => (gr_strictMono (h.small c b)).injective
  have opp : ∀ k1 k2 : Half D.i0, (∀ b, gr (D.w c b) (k1.1 b) = -gr (D.w c b) (k2.1 b)) → False := by
    intro k1 k2 hk
    have e := hk D.i0
    rw [← gr_rev (h.small c D.i0)] at e
    have := congrArg Fin.val (mono D.i0 e)
    rw [Fin.val_rev] at this
    have := k1.2
    have := k2.2
    omega
  have same : ∀ k1 k2 : Half D.i0, (∀ b, gr (D.w c b) (k1.1 b) = gr (D.w c b) (k2.1 b)) → k1 = k2 :=
    fun k1 k2 hk => Subtype.ext (funext fun b => mono b (hk b))
  have ss : s = s' := by
    cases s <;> cases s'
    · rfl
    · exact (opp k k' fun b => neg_eq_iff_eq_neg.1 (coord b)).elim
    · exact (opp k k' fun b => coord b).elim
    · rfl
  subst ss
  have kk : k = k' := by
    refine same k k' fun b => ?_
    have := coord b
    cases s
    · exact neg_inj.1 this
    · exact this
  subst kk
  have qq : q = q' := by
    refine Zinj (c, k) (funext fun l => ?_)
    have : D.pos (((c, k), q), s) (.inr l) = D.pos (((c, k), q'), s) (.inr l) := by rw [eq]
    cases s
    · exact neg_inj.1 this
    · exact this
  rw [qq]

lemma total_low (h : D.Good m) (hv : IsCodeFrame J D.v) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ)
    (deg : α.degree ≤ 23) : (∀ c, D.G α c = m (fun l => α (.inr l)) * ∏ b, gmom (α (.inl b))) ∧
      ∑ i, D.arr.a i * monomialAt α (D.arr.x i) = m (fun l => α (.inr l)) * ∏ b, gmom (α (.inl b)) := by
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  have split : ∑ b, α (.inl b) + ∑ l, α (.inr l) = α.degree := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  have each : ∀ c, D.G α c = m (fun l => α (.inr l)) * ∏ b, gmom (α (.inl b)) := fun c => by
    rw [G_value h (by omega) c]
    refine congrArg _ (prod_congr rfl fun b _ => gM_low (h.small c b) ?_)
    have := Finsupp.le_degree (.inl b) α
    omega
  refine ⟨each, ?_⟩
  rw [total_eq]
  simp only [each, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ J0]

lemma defect_special (h : D.Good m) (hv : IsCodeFrame J D.v) (c : ZMod J) (b : Fin (J - 1)) :
    D.arr.groupDefect c (Finsupp.single (.inl b) 24) = D.η * D.v c b := by
  classical
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  set α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ := Finsupp.single (.inl b) 24 with hα
  have zr : (fun l => α (.inr l)) = fun _ => 0 := funext fun l => by
    rw [hα, Finsupp.single_eq_of_ne (by simp)]
  have m0 : m (fun _ => 0) = 1 := by
    rw [h.low _ (by simp)]
    exact prod_eq_one fun _ _ => gmom_zero
  have val : ∀ c, D.G α c = D.w c b + gmom 24 := fun c => by
    rw [G_value h (by rw [zr]; simp) c, zr, m0, one_mul,
      prod_eq_single b (fun b' _ hb => ?_) (fun hb => absurd (mem_univ _) hb)]
    · rw [hα, Finsupp.single_eq_same, gM_24 (h.small c b)]
    · rw [hα, Finsupp.single_eq_of_ne (fun e => hb (Sum.inl_injective e)), gM_low (h.small c b') (by omega),
        gmom_zero]
  have zero : ∑ c, D.w c b = 0 := by
    have := congrArg (fun z : E (J - 1) => z b) (frame_sum hv)
    simp only [PiLp.zero_apply] at this
    rw [show (∑ c, D.v c) b = ∑ c, D.v c b from by
      rw [WithLp.ofLp_sum, Finset.sum_apply]] at this
    change ∑ c, D.η * D.v c b = 0
    rw [← mul_sum, this, mul_zero]
  rw [defect_eq]
  simp only [val, sum_add_distrib, zero, zero_add, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ J0]
  change D.w c b + gmom 24 - gmom 24 = _
  rw [add_sub_cancel_right]
  rfl

lemma defect_other (h : D.Good m) (hv : IsCodeFrame J D.v) (c : ZMod J)
    (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ) (deg : α.degree = 24)
    (ne : ∀ b, α ≠ Finsupp.single (.inl b) 24) : D.arr.groupDefect c α = 0 := by
  classical
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  have split : ∑ b, α (.inl b) + ∑ l, α (.inr l) = α.degree := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  have le : ∀ b, α (.inl b) ≤ 23 := by
    intro b
    by_contra hb
    have h24 : α (.inl b) = 24 := by
      have := Finsupp.le_degree (.inl b) α
      omega
    refine ne b (Finsupp.ext fun s => ?_)
    by_cases hs : s = .inl b
    · rw [hs, Finsupp.single_eq_same, h24]
    · rw [Finsupp.single_eq_of_ne hs]
      have two : α (.inl b) + α s ≤ α.degree := by
        rw [Finsupp.degree_eq_sum, ← sum_pair (Ne.symm hs)]
        exact sum_le_sum_of_subset (subset_univ _)
      omega
  have each : ∀ c, D.G α c = m (fun l => α (.inr l)) * ∏ b, gmom (α (.inl b)) := fun c => by
    rw [G_value h (by omega) c]
    exact congrArg _ (prod_congr rfl fun b _ => gM_low (h.small c b) (le b))
  rw [defect_eq]
  simp only [each, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ J0, sub_self]

lemma low_moment (h : D.Good m) (hv : IsCodeFrame J D.v) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ)
    (deg : α.degree ≤ 2) : ∑ i, D.arr.a i * monomialAt α (D.arr.x i) = ∏ s, gmom (α s) := by
  have split : ∑ b, α (.inl b) + ∑ l, α (.inr l) = α.degree := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  rw [(total_low h hv α (deg.trans (by norm_num))).2, h.low _ (by omega), Fintype.prod_sum_type, mul_comm]

lemma sum_one (h : D.Good m) (hv : IsCodeFrame J D.v) : ∑ i, D.arr.a i = 1 := by
  have := low_moment h hv 0 (by simp)
  simpa [monomialAt, gmom_zero] using this

lemma covariance (h : D.Good m) (hv : IsCodeFrame J D.v) (u v : Blk J e) :
    ∑ i, D.arr.a i * ⟪D.arr.x i, u⟫ * ⟪D.arr.x i, v⟫ = ⟪u, v⟫ := by
  classical
  have g1 : gmom 1 = 0 := gmom_odd 0
  have g2 : gmom 2 = 1 := by
    have := gmom_even 1
    simpa using this
  have second : ∀ s t, ∑ i, D.arr.a i * (D.arr.x i s * D.arr.x i t) = if s = t then 1 else 0 := by
    intro s t
    set α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ := Finsupp.single s 1 + Finsupp.single t 1 with hα
    have mono : ∀ x : Blk J e, monomialAt α x = x s * x t := by
      intro x
      have one : ∀ r : Fin (J - 1) ⊕ Fin e, ∏ i, x i ^ (Finsupp.single r 1 i) = x r := fun r => by
        rw [prod_eq_single r (fun i _ hi => by rw [Finsupp.single_eq_of_ne hi, pow_zero])
          (fun h => absurd (mem_univ _) h), Finsupp.single_eq_same, pow_one]
      simp only [monomialAt, hα, Finsupp.add_apply, pow_add, prod_mul_distrib, one]
    have deg : α.degree ≤ 2 := by rw [hα, map_add, Finsupp.degree_single, Finsupp.degree_single]
    have val : ∏ r, gmom (α r) = if s = t then 1 else 0 := by
      split_ifs with st
      · rw [prod_eq_single s (fun r _ hr => ?_) (fun h => absurd (mem_univ _) h)]
        · rw [hα, ← st, Finsupp.add_apply, Finsupp.single_eq_same, g2]
        · rw [hα, ← st, Finsupp.add_apply, Finsupp.single_eq_of_ne hr, add_zero, gmom_zero]
      · refine prod_eq_zero (mem_univ s) ?_
        rw [hα, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne st, add_zero, g1]
    rw [← val, ← low_moment h hv α deg]
    exact sum_congr rfl fun i _ => by rw [mono]
  have inner : ∀ a b : Blk J e, ⟪a, b⟫ = ∑ s, a s * b s := fun a b => by
    rw [PiLp.inner_apply]; exact sum_congr rfl fun s _ => mul_comm _ _
  have expand : ∀ i, D.arr.a i * ⟪D.arr.x i, u⟫ * ⟪D.arr.x i, v⟫
      = ∑ s, ∑ t, u s * v t * (D.arr.a i * (D.arr.x i s * D.arr.x i t)) := fun i => by
    rw [inner, inner, mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by ring
  simp_rw [expand]
  rw [sum_comm, inner]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, second]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]

lemma group_injective (h : D.Good m) (c : ZMod J) (P Q : MvPolynomial (Fin (J - 1) ⊕ Fin e) ℝ)
    (hP : P.totalDegree ≤ 23) (hQ : Q.totalDegree ≤ 23)
    (eq : ∀ i, D.arr.c i = c → MvPolynomial.eval (D.arr.x i) P = MvPolynomial.eval (D.arr.x i) Q) : P = Q := by
  classical
  refine sub_eq_zero.1 ?_
  set R := P - Q with hR
  have Rd : R.totalDegree ≤ 23 := (totalDegree_sub _ _).trans (max_le hP hQ)
  have van : ∀ (k : Half D.i0) q s, MvPolynomial.eval (D.pos (((c, k), q), s)) R = 0 := by
    intro k q s
    have a : D.arr.c (D.es (((c, k), q), s)) = c := by
      change (D.es.symm (D.es (((c, k), q), s))).1.1.1 = c
      rw [Equiv.symm_apply_apply]
    have := eq _ a
    rw [x_es] at this
    rw [hR, map_sub, this, sub_self]
  -- each grid point, both signs, all transverse positions
  have half : ∀ (k : Half D.i0) (s : Bool) (z : Fin e → ℝ), MvPolynomial.eval
      (Sum.elim (fun b => (if s then 1 else -1) * upt (D.w c) k.1 b) z) R = 0 := by
    intro k s z
    set σ : ℝ := if s then 1 else -1 with hσ
    have σσ : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
    set f : Fin (J - 1) ⊕ Fin e → MvPolynomial (Fin e) ℝ :=
      Sum.elim (fun b => MvPolynomial.C (σ * upt (D.w c) k.1 b)) (fun l => MvPolynomial.C σ * MvPolynomial.X l)
      with hf
    have ev : ∀ z, MvPolynomial.eval z (aeval f R)
        = MvPolynomial.eval (Sum.elim (fun b => σ * upt (D.w c) k.1 b) (fun l => σ * z l)) R := by
      intro z
      rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval]
      change (aeval z) (aeval f R) = aeval _ R
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun g => aeval g R) (funext fun t => ?_)
      rcases t with b | l <;> simp [hf]
    have zero : aeval f R = 0 := by
      refine eq_zero_of_vanish (D.Z (c, k)) (h.full _) _ ?_ fun q => ?_
      · refine (totalDegree_aeval_le f (fun t => ?_) R).trans (Rd.trans (by norm_num))
        rcases t with b | l
        · change (MvPolynomial.C _).totalDegree ≤ 1
          rw [totalDegree_C]; omega
        · change (MvPolynomial.C _ * MvPolynomial.X l).totalDegree ≤ 1
          refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_C, totalDegree_X]
      · rw [ev]
        refine Eq.trans ?_ (van k q s)
        refine congrArg (fun g => MvPolynomial.eval g R) (funext fun t => ?_)
        rcases t with b | l
        · cases s
          · change σ * upt (D.w c) k.1 b = -(upt (D.w c) k.1 b)
            rw [hσ]; simp
          · change σ * upt (D.w c) k.1 b = upt (D.w c) k.1 b
            rw [hσ]; simp
        · cases s
          · change σ * D.Z (c, k) q l = -(D.Z (c, k) q l)
            rw [hσ]; simp
          · change σ * D.Z (c, k) q l = D.Z (c, k) q l
            rw [hσ]; simp
    have := ev (fun l => σ * z l)
    rw [zero, map_zero] at this
    refine Eq.trans ?_ this.symm
    refine congrArg (fun g => MvPolynomial.eval g R) (funext fun t => ?_)
    rcases t with b | l
    · rfl
    · change z l = σ * (σ * z l)
      rw [← mul_assoc, σσ, one_mul]
  -- all transverse positions, every point of the full grid
  refine MvPolynomial.funext fun x => ?_
  rw [map_zero]
  set z : Fin e → ℝ := fun l => x (.inr l) with hz
  set f : Fin (J - 1) ⊕ Fin e → MvPolynomial (Fin (J - 1)) ℝ :=
    Sum.elim MvPolynomial.X (fun l => MvPolynomial.C (z l)) with hf
  have ev : ∀ u, MvPolynomial.eval u (aeval f R) = MvPolynomial.eval (Sum.elim u z) R := by
    intro u
    rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval]
    change (aeval u) (aeval f R) = aeval _ R
    rw [← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun g => aeval g R) (funext fun t => ?_)
    rcases t with b | l <;> simp [hf]
  have zero : aeval f R = 0 := by
    refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun b => univ.image (gr (D.w c b)))
      (fun b => ?_) fun u hu => ?_
    · rw [card_image_of_injective _ (gr_strictMono (h.small c b)).injective, card_univ, Fintype.card_fin]
      refine lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans
        ((totalDegree_aeval_le f (fun t => ?_) R).trans Rd)) (by norm_num)
      rcases t with b' | l
      · change (MvPolynomial.X b').totalDegree ≤ 1
        rw [totalDegree_X]
      · change (MvPolynomial.C _).totalDegree ≤ 1
        rw [totalDegree_C]; omega
    · have pre : ∀ b, ∃ j, gr (D.w c b) j = u b := fun b => by
        obtain ⟨j, -, hj⟩ := mem_image.1 (hu b)
        exact ⟨j, hj⟩
      choose k hk using pre
      have uk : u = upt (D.w c) k := funext fun b => (hk b).symm
      rw [ev, uk]
      by_cases hh : (k D.i0 : ℕ) < 12
      · have := half ⟨k, hh⟩ true z
        simpa using this
      · have h2 : ((rv k) D.i0 : ℕ) < 12 := by
          change ((k D.i0).rev : ℕ) < 12
          have := (k D.i0).2
          rw [Fin.val_rev]; omega
        have := half ⟨rv k, h2⟩ false z
        refine Eq.trans ?_ this
        refine congrArg (fun g => MvPolynomial.eval (Sum.elim g z) R) (funext fun b => ?_)
        rw [upt_rv (h.small c)]
        simp
  have := ev fun b => x (.inl b)
  rw [zero, map_zero] at this
  refine Eq.trans ?_ this.symm
  refine congrArg (fun g => MvPolynomial.eval g R) (funext fun t => ?_)
  rcases t with b | l <;> rfl

end Data

end SGF.CodeArr
