module

public import SinkhornGradientFlow.Independent.ArrayExist

/-! # Lemma `ng:lem:code-array` (line 15969): the pieces of the assembly -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Finset Matrix
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF.CodeArr

lemma gmom_nonneg (n : ℕ) : 0 ≤ gmom n := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | h
  · rw [hk, ← two_mul, gmom_even]; positivity
  · rw [gmom_of_odd h]

/-! ## the data with re-solved weights -/

section

variable {J e n : ℕ} [NeZero J] (i0 : Fin (J - 1)) (v : ZMod J → E (J - 1)) (η : ℝ)
  (Zt : Fin n × Bool → Fin e → ℝ) (At : Fin n × Bool → ℝ)

/-- the data at the positions `Z`, the weights solved to keep the moments of the reference -/
def datOf (Z : ZMod J × Half i0 → Fin n × Bool → Fin e → ℝ) : Data J e n where
  i0 := i0
  v := v
  η := η
  Z := Z
  A g := solveW (Phi ex24 (Z g)) At (Phi ex24 Zt *ᵥ At)

/-- the total moment at the positions `Z` -/
def totalOf (Z : ZMod J × Half i0 → Fin n × Bool → Fin e → ℝ) (α : Fin (J - 1) ⊕ Fin e →₀ ℕ) : ℝ :=
  ∑ i, (datOf i0 v η Zt At Z).arr.a i * monomialAt α ((datOf i0 v η Zt At Z).arr.x i)

lemma totalOf_sites (Z : ZMod J × Half i0 → Fin n × Bool → Fin e → ℝ) (α : Fin (J - 1) ⊕ Fin e →₀ ℕ) :
    totalOf i0 v η Zt At Z α = ∑ s : ((ZMod J × Half i0) × (Fin n × Bool)) × Bool,
      (datOf i0 v η Zt At Z).wt s * monomialAt α ((datOf i0 v η Zt At Z).pos s) := by
  refine ((datOf i0 v η Zt At Z).sum_sites fun i => (datOf i0 v η Zt At Z).arr.a i *
    monomialAt α ((datOf i0 v η Zt At Z).arr.x i)).trans ?_
  refine sum_congr rfl fun s _ => ?_
  rw [Data.x_es]
  refine congrArg (· * _) ?_
  change (datOf i0 v η Zt At Z).wt ((datOf i0 v η Zt At Z).es.symm ((datOf i0 v η Zt At Z).es s)) = _
  rw [Equiv.symm_apply_apply]

lemma datOf_A_ref : ∀ g : ZMod J × Half i0, (datOf i0 v η Zt At fun _ => Zt).A g = At :=
  fun _ => solveW_self _ _

variable {Zt At}

lemma continuousAt_A (full : (Phi ex24 Zt * (Phi ex24 Zt)ᵀ).det ≠ 0) (g : ZMod J × Half i0)
    (q : Fin n × Bool) : ContinuousAt (fun Z => (datOf i0 v η Zt At Z).A g q) fun _ => Zt := by
  have c : Continuous fun Z : ZMod J × Half i0 → Fin n × Bool → Fin e → ℝ => Phi ex24 (Z g) :=
    (continuous_Phi ex24).comp (continuous_apply g)
  exact (continuous_apply q).continuousAt.comp
    (continuousAt_solveW (x0 := fun _ => Zt) c full At (Phi ex24 Zt *ᵥ At))

lemma continuousAt_total (full : (Phi ex24 Zt * (Phi ex24 Zt)ᵀ).det ≠ 0) (α : Fin (J - 1) ⊕ Fin e →₀ ℕ) :
    ContinuousAt (fun Z => totalOf i0 v η Zt At Z α) fun _ => Zt := by
  simp only [totalOf_sites]
  refine tendsto_finsetSum _ fun s _ => ?_
  have wt : ContinuousAt (fun Z : ZMod J × Half i0 → Fin n × Bool → Fin e → ℝ =>
      (datOf i0 v η Zt At Z).wt s) fun _ => Zt :=
    ContinuousAt.mul continuousAt_const (continuousAt_A i0 v η full s.1.1 s.1.2)
  have y : Continuous fun Z : ZMod J × Half i0 → Fin n × Bool → Fin e → ℝ =>
      (datOf i0 v η Zt At Z).y s.1.1 s.1.2 := by
    change Continuous fun Z : ZMod J × Half i0 → Fin n × Bool → Fin e → ℝ =>
      WithLp.toLp 2 (Sum.elim (upt (fun b => η * v s.1.1.1 b) s.1.1.2.1) (Z s.1.1 s.1.2))
    have c : Continuous fun Z : ZMod J × Half i0 → Fin n × Bool → Fin e → ℝ =>
        (Sum.elim (upt (fun b => η * v s.1.1.1 b) s.1.1.2.1) (Z s.1.1 s.1.2) : Fin (J - 1) ⊕ Fin e → ℝ) := by
      refine continuous_pi fun t => ?_
      rcases t with b | l
      · simp only [Sum.elim_inl]; exact continuous_const
      · simp only [Sum.elim_inr]; fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (J - 1) ⊕ Fin e => ℝ)).comp c
  have pos : Continuous fun Z : ZMod J × Half i0 → Fin n × Bool → Fin e → ℝ =>
      (datOf i0 v η Zt At Z).pos s := by
    obtain ⟨a, b⟩ := s
    cases b
    · exact y.neg
    · exact y
  have mono : Continuous fun x : Blk J e => monomialAt α x := by
    unfold monomialAt
    fun_prop
  exact wt.mul (mono.comp pos).continuousAt

end

/-! ## the reference moments and their limit as `η → 0` -/

/-- the total moment at the reference positions -/
def refOf {J e : ℕ} [NeZero J] (v : ZMod J → E (J - 1)) (m : (Fin e → ℕ) → ℝ) (η : ℝ)
    (α : Fin (J - 1) ⊕ Fin e → Fin 33) : ℝ :=
  (J : ℝ)⁻¹ * ∑ c, m (fun l => α (.inr l)) * ∏ b, gM (η * v c b) (α (.inl b))

lemma total_ref {J e n : ℕ} [NeZero J] {i0 : Fin (J - 1)} {v : ZMod J → E (J - 1)} {η : ℝ}
    (p : Fin n → ℝ) (w0 : Fin n → Fin e → ℝ) (small : ∀ c b, |η * v c b| < 1)
    (α : Fin (J - 1) ⊕ Fin e → Fin 33) :
    totalOf i0 v η (pm w0) (fun q => p q.1 / 2) (fun _ => pm w0)
      (Finsupp.equivFunOnFinite.symm fun s => (α s : ℕ)) = refOf v (smom p w0) η α := by
  rw [totalOf, Data.total_eq, refOf]
  refine congrArg _ (sum_congr rfl fun c _ => ?_)
  refine (Data.G_value_of (D := datOf i0 v η (pm w0) (fun q => p q.1 / 2) fun _ => pm w0) small _ (smom p w0)
    (fun β hβ => smom_odd _ _ hβ) c fun k => ?_).trans rfl
  change ∑ q, (datOf i0 v η (pm w0) (fun q => p q.1 / 2) fun _ => pm w0).A (c, k) q * _ = _
  refine Eq.trans (sum_congr rfl fun q _ => ?_) (sum_pm p w0 _)
  exact congrArg (· * _) (congrFun (datOf_A_ref i0 v η (pm w0) (fun q => p q.1 / 2) (c, k)) q)

lemma eventually_ref {J e : ℕ} [NeZero J] (v : ZMod J → E (J - 1)) (m : (Fin e → ℕ) → ℝ) (ζ : ℝ)
    (ζ0 : 0 < ζ) (B : ℝ) (B0 : 0 < B) (hB : ∀ a : Fin (J - 1) → Fin 33, ∏ b, gmom (a b) ≤ B)
    (close : ∀ β : Fin e → Fin 33, ∑ l, (β l : ℕ) ≤ 32 → |m (fun l => β l) - ∏ l, gmom (β l)| ≤ ζ / (2 * B)) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ α : Fin (J - 1) ⊕ Fin e → Fin 33, ∑ s, (α s : ℕ) ≤ 32 →
      |refOf v m η α - ∏ s, gmom (α s)| < 3 * ζ / 4 := by
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  refine eventually_all.2 fun α => ?_
  by_cases hα : ∑ s, (α s : ℕ) ≤ 32
  swap
  · exact Eventually.of_forall fun _ h => absurd h hα
  have split : ∑ s, (α s : ℕ) = ∑ b, (α (.inl b) : ℕ) + ∑ l, (α (.inr l) : ℕ) := Fintype.sum_sum_type _
  have le : ∀ s, (α s : ℕ) ≤ 32 := fun s =>
    (single_le_sum (f := fun s => (α s : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ s)).trans hα
  have lim : Tendsto (fun η => refOf v m η α) (𝓝 0)
      (𝓝 (m (fun l => α (.inr l)) * ∏ b, gmom (α (.inl b)))) := by
    have each : ∀ c : ZMod J, Tendsto (fun η : ℝ => m (fun l => α (.inr l)) * ∏ b, gM (η * v c b) (α (.inl b)))
        (𝓝 0) (𝓝 (m (fun l => α (.inr l)) * ∏ b, gmom (α (.inl b)))) := by
      intro c
      refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun b _ => ?_)
      have h0 : Tendsto (fun η : ℝ => η * v c b) (𝓝 0) (𝓝 0) := by
        have h : Continuous fun η : ℝ => η * v c b := continuous_id.mul continuous_const
        simpa using h.tendsto 0
      have := (gM_tendsto (α (.inl b))).comp h0
      rwa [gM_zero (show (α (.inl b) : ℕ) ≤ 47 by have := le (.inl b); omega)] at this
    have := (tendsto_finsetSum univ fun c _ => each c).const_mul (J : ℝ)⁻¹
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, inv_mul_cancel_left₀ J0] at this
    exact this
  have dist : |m (fun l => α (.inr l)) * ∏ b, gmom (α (.inl b)) - ∏ s, gmom (α s)| ≤ ζ / 2 := by
    have Ga0 : 0 ≤ ∏ b, gmom (α (.inl b)) := prod_nonneg fun b _ => gmom_nonneg _
    have cl := close (fun l => α (.inr l)) (by omega)
    have e' : ∏ s, gmom (α s) = (∏ b, gmom (α (.inl b))) * ∏ l, gmom (α (.inr l)) := Fintype.prod_sum_type _
    rw [e', mul_comm (m _), ← mul_sub, abs_mul, abs_of_nonneg Ga0]
    refine (mul_le_mul (hB fun b => α (.inl b)) cl (abs_nonneg _) B0.le).trans (le_of_eq ?_)
    field_simp
  have : Tendsto (fun η => |refOf v m η α - ∏ s, gmom (α s)|) (𝓝 0)
      (𝓝 |m (fun l => α (.inr l)) * (∏ b, gmom (α (.inl b))) - ∏ s, gmom (α s)|) :=
    (lim.sub_const _).abs
  exact (this.eventually_lt_const (u := 3 * ζ / 4) (by linarith)).mono fun η h _ => h

/-! ## the two polynomial conditions -/

/-- distinct transverse positions inside every group -/
def injPoly (J e n : ℕ) [NeZero J] (i0 : Fin (J - 1)) :
    MvPolynomial ((ZMod J × Half i0) × (Fin n × Bool) × Fin e) ℝ :=
  ∏ g : ZMod J × Half i0, ∏ q ∈ (univ : Finset (Fin n × Bool)).offDiag,
    ∑ l, (MvPolynomial.X (g, q.1, l) - MvPolynomial.X (g, q.2, l)) ^ 2

lemma injPoly_ne_zero {J e n : ℕ} [NeZero J] (i0 : Fin (J - 1)) (e0 : 0 < e) : injPoly J e n i0 ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun t : (ZMod J × Half i0) × (Fin n × Bool) × Fin e =>
    ((Fintype.equivFin (Fin n × Bool) t.2.1 : ℕ) : ℝ)) h
  rw [injPoly, map_prod, map_zero] at this
  obtain ⟨g', -, hg⟩ := prod_eq_zero_iff.1 this
  rw [map_prod] at hg
  obtain ⟨q, hq, hz⟩ := prod_eq_zero_iff.1 hg
  simp only [map_sum, map_pow, map_sub, MvPolynomial.eval_X, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hz
  rcases mul_eq_zero.1 hz with h1 | h1
  · exact e0.ne' (Nat.cast_eq_zero.1 h1)
  · have h2 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    exact (mem_offDiag.1 hq).2.2 ((Fintype.equivFin _).injective (Fin.ext (Nat.cast_injective h2)))

lemma injective_of_injPoly {J e n : ℕ} [NeZero J] {i0 : Fin (J - 1)}
    {x : (ZMod J × Half i0) × (Fin n × Bool) × Fin e → ℝ} (h : MvPolynomial.eval x (injPoly J e n i0) ≠ 0)
    (g : ZMod J × Half i0) : Function.Injective fun q l => x (g, q, l) := by
  intro q q' eq
  by_contra ne
  apply h
  rw [injPoly, map_prod]
  refine prod_eq_zero (mem_univ g) ?_
  rw [map_prod]
  refine prod_eq_zero (i := (q, q')) (mem_offDiag.2 ⟨mem_univ _, mem_univ _, ne⟩) ?_
  rw [map_sum]
  refine sum_eq_zero fun l _ => ?_
  have : x (g, q, l) = x (g, q', l) := congrFun eq l
  rw [map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, this, sub_self, zero_pow two_ne_zero]

/-- the interpolation determinant is not the zero polynomial -/
lemma jetPoly_ne_zero {J e n p : ℕ} [NeZero J] [Fact p.Prime] (D : Data J e n) (p28 : 28 ≤ p)
    (pe : 28 * p ≤ e) (count : Fintype.card ((ZMod J × Half D.i0) × (Fin n × Bool)) ≤ p ^ 26) :
    Data.jetPoly D ≠ 0 := by
  classical
  obtain ⟨A, Ac, meet⟩ := exists_sets p28 pe ((ZMod J × Half D.i0) × (Fin n × Bool)) count
  set x : (ZMod J × Half D.i0) × (Fin n × Bool) × Fin e → ℝ :=
    fun t => if t.2.2 ∈ A (t.1, t.2.1) then 1 else 0 with hx
  have surj : Function.Surjective (jetMat (Data.ysub D x)).mulVec := by
    refine jetMat_surjective _ (fun r => (A r).map Function.Embedding.inr) (fun r => ?_) (fun r r' h => ?_)
      (univ.map Function.Embedding.inr) (fun r => map_subset_map.2 (subset_univ _)) fun r l hl => ?_
    · rw [card_map]; exact Ac r
    · rw [← map_inter, card_map]; exact meet r r' h
    · obtain ⟨l', -, rfl⟩ := mem_map.1 hl
      exact if_congr (mem_map' _).symm rfl rfl
  intro h
  have := congrArg (MvPolynomial.eval x) h
  rw [Data.eval_jetPoly, map_zero] at this
  exact det_of_surjective _ surj this

/-! ## the array of good data is a code -/

lemma isCode_arr {J e n : ℕ} [NeZero J] (hJ : 2 ≤ J) (D : Data J e n) {m : (Fin e → ℕ) → ℝ}
    (good : D.Good m) (hv : IsCodeFrame J D.v) (η0 : 0 < D.η) (Zinj : ∀ g, Function.Injective (D.Z g))
    (jets : Function.Surjective (jetMat fun r : D.Grp × (Fin n × Bool) => fun s => D.y r.1 r.2 s).mulVec) :
    D.arr.IsCode D.v D.η := by
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  have wt : ∀ t, D.arr.a (D.es t) = D.wt t := fun t => by
    change D.wt (D.es.symm (D.es t)) = _
    rw [Equiv.symm_apply_apply]
  have cl : ∀ t, D.arr.c (D.es t) = t.1.1.1 := fun t => by
    change (D.es.symm (D.es t)).1.1.1 = _
    rw [Equiv.symm_apply_apply]
  exact
    { injective := by
        intro i j h
        have := Data.y_injective good hv hJ η0 Zinj (show D.pos (D.es.symm i) = D.pos (D.es.symm j) from h)
        exact D.es.symm.injective this
      pos := fun i => by
        refine mul_pos (mul_pos (inv_pos.2 ?_) (prod_pos fun b _ => good.wpos _ b _)) (good.Apos _ _)
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
      sum_one := Data.sum_one good hv
      opposite := fun i => by
        obtain ⟨⟨a, s⟩, rfl⟩ := D.es.surjective i
        have o := D.opp_es (a, s)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [o]
          intro h
          have := congrArg Prod.snd (D.es.injective h)
          cases s <;> exact Bool.noConfusion this
        · rw [o, Data.x_es, Data.x_es]
          cases s
          · exact (neg_neg _).symm
          · rfl
        · rw [o, wt, wt]; rfl
        · rw [o, cl, cl]
      group_low := fun c α hα => by
        rw [Data.defect_eq]
        have t := (Data.total_low good hv α hα).1
        simp only [t, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        rw [inv_mul_cancel_left₀ J0, sub_self]
      covariance := Data.covariance good hv
      hermite := fun i b => by
        have e' : ∀ x : ℝ, hermite24 x = (He 24).eval x := fun x => by
          rw [hermite24, He, Polynomial.aeval_def, Polynomial.eval_map]
          rfl
        rw [e']
        exact Data.He_y good (D.es.symm i) b
      group_special := fun c b => Data.defect_special good hv c b
      group_other := fun c α hα ne => Data.defect_other good hv c α hα ne
      group_injective := fun c P Q hP hQ h => Data.group_injective good c P Q hP hQ h
      interpolation := Data.interpolation jets }

end SGF.CodeArr
