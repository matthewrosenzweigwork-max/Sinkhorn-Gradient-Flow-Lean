module

public import SinkhornGradientFlow.Independent.ArrayIsCode
public import SinkhornGradientFlow.Independent.ArrayFamily

/-! # Lemma `ng:lem:code-array` (line 15969): choosing the positions and the assembly -/

@[expose] public section

open Finset Matrix MvPolynomial Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.CodeArr

lemma mom_one {ι : Type} [Fintype ι] (α : ι →₀ ℕ) :
    mom α (fun _ => 1) = ∏ s, gmom (α s) := by
  rw [mom]
  simp only [mul_one]
  rw [← map_pi_eq_stdGaussian, integral_map (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable]
  · exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (f := fun s (x : ℝ) => x ^ α s)
  · refine Continuous.aestronglyMeasurable ?_
    unfold monomialAt
    fun_prop

namespace Data

variable {J e n : ℕ} [NeZero J] {D : Data J e n}

/-- the group value when the transverse moments agree in every degree -/
lemma G_value_of (small : ∀ c b, |D.w c b| < 1) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ)
    (m : (Fin e → ℕ) → ℝ) (odd : ∀ β : Fin e → ℕ, Odd (∑ l, β l) → m β = 0) (c : ZMod J)
    (mu : ∀ k, D.mu α (c, k) = m (fun l => α (.inr l))) :
    D.G α c = m (fun l => α (.inr l)) * ∏ b, gM (D.w c b) (α (.inl b)) := by
  rw [G_eq, prod_gM D.i0 (small c)]
  simp_rw [mu]
  rw [← sum_mul]
  rcases Nat.even_or_odd (∑ l, α (.inr l)) with ev | od
  · rw [pow_add, ev.neg_one_pow, mul_one]; ring
  · rw [odd _ od]; ring

/-- the positions as polynomials in the transverse variables -/
def posPoly (D : Data J e n) (r : D.Grp × (Fin n × Bool)) :
    Fin (J - 1) ⊕ Fin e → MvPolynomial (D.Grp × (Fin n × Bool) × Fin e) ℝ :=
  Sum.elim (fun b => MvPolynomial.C (upt (D.w r.1.1) r.1.2.1 b)) fun l => MvPolynomial.X (r.1, r.2, l)

open Classical in
/-- the Gram determinant of the jet matrix -/
def jetPoly (D : Data J e n) : MvPolynomial (D.Grp × (Fin n × Bool) × Fin e) ℝ :=
  let M : Matrix ((D.Grp × (Fin n × Bool)) × Jet (Fin (J - 1) ⊕ Fin e)) (EIdx (Fin (J - 1) ⊕ Fin e))
      (MvPolynomial (D.Grp × (Fin n × Bool) × Fin e) ℝ) :=
    Matrix.of fun p α => aeval (posPoly D p.1) (jetL p.2 (mono α.1))
  (M * Mᵀ).det

/-- the positions when the transverse coordinates are `x` -/
def ysub (D : Data J e n) (x : D.Grp × (Fin n × Bool) × Fin e → ℝ) (r : D.Grp × (Fin n × Bool)) :
    Fin (J - 1) ⊕ Fin e → ℝ :=
  Sum.elim (upt (D.w r.1.1) r.1.2.1) fun l => x (r.1, r.2, l)

open Classical in
lemma eval_jetPoly (x : D.Grp × (Fin n × Bool) × Fin e → ℝ) :
    MvPolynomial.eval x (jetPoly D) = (jetMat (ysub D x) * (jetMat (ysub D x))ᵀ).det := by
  have entry : ∀ r (P : MvPolynomial (Fin (J - 1) ⊕ Fin e) ℝ),
      MvPolynomial.eval x (aeval (posPoly D r) P) = MvPolynomial.eval (ysub D x r) P := by
    intro r P
    rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval]
    change (aeval x) (aeval (posPoly D r) P) = aeval _ P
    rw [← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun g => aeval g P) (funext fun t => ?_)
    rcases t with b | l <;> simp [posPoly, ysub]
  rw [jetPoly, RingHom.map_det]
  refine congrArg Matrix.det ?_
  ext p q
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul,
    Matrix.transpose_apply, Matrix.of_apply, entry]
  rfl

/-- **the interpolation clause** -/
lemma interpolation (jets : Function.Surjective
      (jetMat fun r : D.Grp × (Fin n × Bool) => fun s => D.y r.1 r.2 s).mulVec) :
    ∀ I : Finset (Fin D.arr.n), (∀ i, i ∈ I ↔ D.arr.opp i ∉ I) →
      ∀ (b : Fin D.arr.n → ℝ) (w : Fin D.arr.n → Blk J e) (M : Fin D.arr.n → Blk J e →ₗ[ℝ] Blk J e),
        (∀ i, (M i).IsSymmetric) →
        ∃ P : MvPolynomial (Fin (J - 1) ⊕ Fin e) ℝ, P.totalDegree ≤ 32 ∧
          (∀ x : Blk J e, MvPolynomial.eval (-x) P = MvPolynomial.eval x P) ∧ ∀ i ∈ I,
            let f : Blk J e → ℝ := fun x => MvPolynomial.eval x P
            f (D.arr.x i) = b i ∧ gradient f (D.arr.x i) = w i ∧
              ∀ y z, iteratedFDeriv ℝ 2 f (D.arr.x i) ![y, z] = ⟪M i y, z⟫ := by
  classical
  intro I hI b w M Msym
  set t : D.Grp × (Fin n × Bool) → Bool := fun r => decide (D.es (r, true) ∈ I) with ht
  set rep : D.Grp × (Fin n × Bool) → Fin D.arr.n := fun r => D.es (r, t r) with hrep
  set sg : Bool → ℝ := fun s => if s then 1 else -1 with hsg
  set H : (D.Grp × (Fin n × Bool)) → Sym2 (Fin (J - 1) ⊕ Fin e) → ℝ := fun r =>
    Sym2.lift ⟨fun h k => ⟪M (rep r) (EuclideanSpace.single h 1), EuclideanSpace.single k 1⟫, fun h k =>
      (Msym (rep r) (EuclideanSpace.single h 1) (EuclideanSpace.single k 1)).trans (real_inner_comm _ _)⟩ with hH
  set d : (D.Grp × (Fin n × Bool)) × Jet (Fin (J - 1) ⊕ Fin e) → ℝ := fun p =>
    match p.2 with
    | .inl _ => b (rep p.1)
    | .inr (.inl h) => sg (t p.1) * w (rep p.1) h
    | .inr (.inr s) => H p.1 s with hd
  obtain ⟨c, hc⟩ := jets d
  set P : MvPolynomial (Fin (J - 1) ⊕ Fin e) ℝ := ∑ α, c α • mono α.1 with hP
  have jet : ∀ r κ, MvPolynomial.eval (fun s => D.y r.1 r.2 s) (jetL κ P) = d (r, κ) := fun r κ => by
    rw [hP, ← jetMat_mulVec (fun r : D.Grp × (Fin n × Bool) => fun s => D.y r.1 r.2 s), hc]
  have deg : P.totalDegree ≤ 32 := by
    refine totalDegree_finsetSum_le fun α _ => (totalDegree_smul_le _ _).trans ?_
    refine (totalDegree_finsetProd _ _).trans (le_trans (sum_le_sum fun i _ => ?_) α.2.1)
    exact (totalDegree_X_pow _ _).le
  have even : ∀ x : Blk J e, MvPolynomial.eval (-x) P = MvPolynomial.eval x P := fun x =>
    eval_neg_of_coeffs c (fun s => x s)
  have feven : (fun x : Blk J e => ev P (-x)) = fun x => ev P x := funext fun x => even x
  refine ⟨P, deg, even, fun i hi => ?_⟩
  obtain ⟨⟨r, s⟩, rfl⟩ := D.es.surjective i
  have st : s = t r := by
    cases s
    · have : D.es (r, true) ∉ I := by
        have h := (hI (D.es (r, false))).1 hi
        rwa [opp_es] at h
      exact (decide_eq_false this).symm
    · exact (decide_eq_true hi).symm
  have ir : D.es (r, s) = rep r := by rw [hrep, st]
  have xr : D.arr.x (D.es (r, s)) = if s then D.y r.1 r.2 else -D.y r.1 r.2 := by rw [x_es]; rfl
  intro f
  have fe : f = fun x => ev P x := rfl
  have value : ev P (D.y r.1 r.2) = b (rep r) := jet r (.inl ())
  have first : ∀ h, ev (pderiv h P) (D.y r.1 r.2) = sg (t r) * w (rep r) h := fun h => jet r (.inr (.inl h))
  have second : ∀ h k, ev (pderiv k (pderiv h P)) (D.y r.1 r.2) = H r s(h, k) := fun h k => by
    have := jet r (.inr (.inr s(h, k)))
    rwa [jetL_hess] at this
  have d1y : ∀ (x : Blk J e) h, d1 P x (EuclideanSpace.single h 1) = ev (pderiv h P) x := fun x h => by
    rw [d1_apply, sum_eq_single h (fun k _ hk => by rw [PiLp.single_apply, if_neg hk, mul_zero])
      (fun h => absurd (mem_univ _) h), PiLp.single_apply, if_pos rfl, mul_one]
  have hess : ∀ y z, iteratedFDeriv ℝ 2 (fun x => ev P x) (D.y r.1 r.2) ![y, z] = ⟪M (rep r) y, z⟫ := by
    intro y z
    rw [iterated_ev]
    have basis : ∀ a : Blk J e, a = ∑ k, a k • EuclideanSpace.single k (1 : ℝ) := fun a => by
      have := (EuclideanSpace.basisFun (Fin (J - 1) ⊕ Fin e) ℝ).sum_repr a
      simpa using this.symm
    have H' : ∀ h k, H r s(h, k) = ⟪M (rep r) (EuclideanSpace.single h 1), EuclideanSpace.single k 1⟫ :=
      fun _ _ => rfl
    have e1 : ⟪M (rep r) y, z⟫ = ∑ k, ∑ h, H r s(h, k) * y k * z h := by
      conv_lhs => rw [basis y, basis z]
      rw [map_sum, sum_inner]
      refine sum_congr rfl fun k _ => ?_
      rw [map_smul, inner_smul_left, inner_sum, conj_trivial, mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [inner_smul_right, show s(h, k) = s(k, h) from Sym2.eq_swap, H']
      ring
    rw [e1, sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [second]
  rw [ir] at xr ⊢
  rw [fe, xr]
  cases s
  · have tf : sg (t r) = -1 := by rw [← st]; rfl
    simp only [Bool.false_eq_true, if_false]
    refine ⟨?_, ?_, fun y z => ?_⟩
    · exact (even (D.y r.1 r.2)).trans value
    · refine gradient_ev P _ _ fun h => ?_
      rw [← d1y, (neg_derivs P feven (D.y r.1 r.2) 0 0).1, _root_.neg_apply, d1y, first, tf, neg_one_mul,
        neg_neg]
    · rw [(neg_derivs P feven (D.y r.1 r.2) y z).2]; exact hess y z
  · have tt : sg (t r) = 1 := by rw [← st]; rfl
    simp only [if_true]
    refine ⟨value, gradient_ev P _ _ fun h => ?_, hess⟩
    rw [first, tt, one_mul]

end Data

end SGF.CodeArr
