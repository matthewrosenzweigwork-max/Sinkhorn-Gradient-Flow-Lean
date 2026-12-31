module

public import SinkhornGradientFlow.DefsB.Rest4
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Lemma `ng:lem:code-array` (line 15969): frames, weight solving and generic perturbation -/

@[expose] public section

open Finset Matrix Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.CodeArr

/-! ## the code frame -/

lemma exists_frame (J : ℕ) [NeZero J] : ∃ v : ZMod J → E (J - 1), IsCodeFrame J v := by
  classical
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  set one : EuclideanSpace ℝ (ZMod J) := WithLp.toLp 2 fun _ => 1 with hone
  have one0 : one ≠ 0 := fun h => by
    have := congrArg (fun f : EuclideanSpace ℝ (ZMod J) => f 0) h
    simp [hone] at this
  set S := (ℝ ∙ one)ᗮ with hS
  have dim : Module.finrank ℝ S = J - 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ one)
    rw [finrank_span_singleton one0, finrank_euclideanSpace, ZMod.card] at h
    rw [hS]; omega
  set iso : S ≃ₗᵢ[ℝ] E (J - 1) := ((stdOrthonormalBasis ℝ S).reindex (finCongr dim)).repr with hiso
  set w : ZMod J → EuclideanSpace ℝ (ZMod J) := fun c => EuclideanSpace.single c 1 - (J : ℝ)⁻¹ • one with hw
  have inner_one : ∀ c : ZMod J, ⟪one, EuclideanSpace.single c (1 : ℝ)⟫ = 1 := fun c => by
    rw [EuclideanSpace.inner_single_right]; simp [hone]
  have one_one : ⟪one, one⟫ = (J : ℝ) := by
    rw [PiLp.inner_apply]; simp [hone]
  have mem : ∀ c, w c ∈ S := fun c => by
    rw [hS, Submodule.mem_orthogonal_singleton_iff_inner_right, hw]
    change ⟪one, EuclideanSpace.single c (1 : ℝ) - (J : ℝ)⁻¹ • one⟫ = 0
    rw [inner_sub_right, inner_smul_right, inner_one, one_one, inv_mul_cancel₀ J0, sub_self]
  have gram : ∀ c c', ⟪w c, w c'⟫ = (if c = c' then 1 else 0) - (J : ℝ)⁻¹ := fun c c' => by
    have h1 : ⟪EuclideanSpace.single c (1 : ℝ), EuclideanSpace.single c' (1 : ℝ)⟫ = if c = c' then 1 else 0 := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
    have h2 : ⟪EuclideanSpace.single c (1 : ℝ), one⟫ = 1 := by rw [real_inner_comm, inner_one]
    change ⟪EuclideanSpace.single c (1 : ℝ) - (J : ℝ)⁻¹ • one, EuclideanSpace.single c' (1 : ℝ) - (J : ℝ)⁻¹ • one⟫ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, h1, h2, inner_one, one_one]
    simp only [conj_trivial]
    field_simp
    ring
  refine ⟨fun c => Real.sqrt J • iso ⟨w c, mem c⟩, fun c c' => ?_⟩
  rw [inner_smul_left, inner_smul_right, iso.inner_map_map, Submodule.coe_inner]
  change (starRingEnd ℝ) (Real.sqrt J) * (Real.sqrt J * ⟪w c, w c'⟫) = _
  rw [conj_trivial, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg J), gram, mul_sub, mul_inv_cancel₀ J0]

section frame

variable {J : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} (hv : IsCodeFrame J v)
include hv

lemma frame_sum : ∑ c, v c = 0 := by
  have : ⟪∑ c, v c, ∑ c, v c⟫ = 0 := by
    rw [sum_inner]
    refine sum_eq_zero fun c _ => ?_
    rw [inner_sum]
    simp only [hv c, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, if_true,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, sub_self]
  exact inner_self_eq_zero.1 this

lemma frame_injective (hJ : 2 ≤ J) : Function.Injective v := fun c c' h => by
  by_contra ne
  have h1 := hv c c
  have h2 := hv c c'
  rw [← h, h1, if_pos rfl, if_neg ne] at h2
  have : (J : ℝ) = 0 := by linarith
  exact NeZero.ne J (Nat.cast_eq_zero.1 this)

lemma frame_gram (c c' : ZMod J) : ⟪v c, v c'⟫ = (J : ℝ) * (if c = c' then 1 else 0) - 1 := hv c c'

lemma frame_span : Submodule.span ℝ (Set.range v) = ⊤ := by
  classical
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  have li : LinearIndependent ℝ fun c : {c : ZMod J // c ≠ 0} => v c := by
    rw [Fintype.linearIndependent_iff]
    intro a ha c
    have key : ∀ d : ZMod J, (J : ℝ) * (∑ c : {c : ZMod J // c ≠ 0}, if d = c.1 then a c else 0) - ∑ c, a c = 0 := by
      intro d
      have e : ∀ c : {c : ZMod J // c ≠ 0}, ⟪v d, a c • v c⟫
          = (J : ℝ) * (if d = c.1 then a c else 0) - a c := fun c => by
        rw [inner_smul_right, frame_gram hv]
        split_ifs <;> ring
      rw [mul_sum, ← sum_sub_distrib, ← sum_congr rfl fun c _ => e c, ← inner_sum, ha, inner_zero_right]
    have h0 := key 0
    rw [sum_eq_zero fun c _ => if_neg c.2.symm, mul_zero, zero_sub, neg_eq_zero] at h0
    have hc := key c.1
    rw [h0, sub_zero, sum_eq_single c (fun b _ hb => if_neg fun h => hb (Subtype.ext h.symm))
      (fun h => absurd (mem_univ _) h), if_pos rfl] at hc
    exact (mul_eq_zero.1 hc).resolve_left J0
  have card : Fintype.card {c : ZMod J // c ≠ 0} = Module.finrank ℝ (E (J - 1)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq]
  refine top_le_iff.1 ((li.span_eq_top_of_card_eq_finrank' card) ▸ Submodule.span_mono ?_)
  rintro _ ⟨c, rfl⟩
  exact ⟨c.1, rfl⟩

lemma frame_parseval (u w : E (J - 1)) : (J : ℝ)⁻¹ * ∑ c, ⟪v c, u⟫ * ⟪v c, w⟫ = ⟪u, w⟫ := by
  classical
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  set T : E (J - 1) →ₗ[ℝ] E (J - 1) := ∑ c, (innerₛₗ ℝ (v c)).smulRight (v c) with hT
  have Ta : ∀ x, T x = ∑ c, ⟪v c, x⟫ • v c := fun x => by
    rw [hT, LinearMap.sum_apply]; rfl
  have eq : T = (J : ℝ) • LinearMap.id := by
    refine LinearMap.ext_on_range (frame_span hv) fun d => ?_
    rw [Ta]
    simp only [frame_gram hv, sub_smul, sum_sub_distrib, one_smul, frame_sum hv, sub_zero, mul_ite, mul_one, mul_zero,
      ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true, LinearMap.smul_apply, LinearMap.id_apply]
  have h : ⟪T u, w⟫ = (J : ℝ) * ⟪u, w⟫ := by
    rw [eq, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, conj_trivial]
  rw [Ta, sum_inner] at h
  simp only [inner_smul_left, conj_trivial] at h
  rw [h, inv_mul_cancel_left₀ J0]

end frame

/-! ## solving for weights -/

variable {K T : Type*} [Fintype K] [Fintype T] [DecidableEq K]

lemma det_of_surjective (M : Matrix K T ℝ) (s : Function.Surjective M.mulVec) : (M * Mᵀ).det ≠ 0 := by
  intro h
  obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 h
  have t : Mᵀ *ᵥ x = 0 := by
    have h0 : x ⬝ᵥ ((M * Mᵀ) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at h0
    exact dotProduct_self_eq_zero.1 h0
  obtain ⟨y, hy⟩ := s x
  apply x0
  have : x ⬝ᵥ x = 0 := by
    conv_lhs => arg 2; rw [← hy]
    rw [dotProduct_mulVec, ← mulVec_transpose, t, zero_dotProduct]
  exact dotProduct_self_eq_zero.1 this

/-- the minimal correction of `a0` with moments `m` -/
def solveW (M : Matrix K T ℝ) (a0 : T → ℝ) (m : K → ℝ) : T → ℝ :=
  a0 + Mᵀ *ᵥ ((M * Mᵀ)⁻¹ *ᵥ (m - M *ᵥ a0))

lemma solveW_moments {M : Matrix K T ℝ} (h : (M * Mᵀ).det ≠ 0) (a0 : T → ℝ) (m : K → ℝ) :
    M *ᵥ solveW M a0 m = m := by
  rw [solveW, mulVec_add, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h),
    one_mulVec, add_sub_cancel]

lemma surjective_of_det {M : Matrix K T ℝ} (h : (M * Mᵀ).det ≠ 0) : Function.Surjective M.mulVec :=
  fun m => ⟨_, solveW_moments h 0 m⟩

lemma solveW_self (M : Matrix K T ℝ) (a0 : T → ℝ) : solveW M a0 (M *ᵥ a0) = a0 := by
  simp [solveW]

lemma continuousAt_solveW {X : Type*} [TopologicalSpace X] {M : X → Matrix K T ℝ} {x0 : X}
    (c : Continuous M) (h : (M x0 * (M x0)ᵀ).det ≠ 0) (a0 : T → ℝ) (m : K → ℝ) :
    ContinuousAt (fun x => solveW (M x) a0 m) x0 := by
  have g : Continuous fun x => M x * (M x)ᵀ := c.matrix_mul c.matrix_transpose
  have inv : ContinuousAt (fun x => (M x * (M x)ᵀ)⁻¹) x0 := by
    refine (continuousAt_matrix_inv _ ?_).comp g.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h
  have r : Continuous fun x => m - M x *ᵥ a0 := continuous_const.sub (c.matrix_mulVec continuous_const)
  unfold solveW
  refine continuousAt_const.add ?_
  have mv : Continuous fun p : Matrix T K ℝ × (K → ℝ) => p.1 *ᵥ p.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  have mv' : Continuous fun p : Matrix K K ℝ × (K → ℝ) => p.1 *ᵥ p.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  exact mv.continuousAt.comp (c.matrix_transpose.continuousAt.prodMk
    (mv'.continuousAt.comp (inv.prodMk r.continuousAt)))

/-! ## generic perturbation -/

/-- a nonzero polynomial is nonzero somewhere near every point -/
lemma exists_near_eval_ne {σ : Type*} [Finite σ] {F : MvPolynomial σ ℝ} (F0 : F ≠ 0) (x0 : σ → ℝ)
    {U : Set (σ → ℝ)} (hU : U ∈ 𝓝 x0) : ∃ x ∈ U, MvPolynomial.eval x F ≠ 0 := by
  have := Fintype.ofFinite σ
  obtain ⟨ε, ε0, sub⟩ := Metric.mem_nhds_iff.1 hU
  by_contra h
  push Not at h
  refine F0 (MvPolynomial.funext_set (fun i => Metric.ball (x0 i) ε) (fun i => ?_) fun x hx => ?_)
  · rw [Real.ball_eq_Ioo]; exact Set.Ioo_infinite (by linarith)
  · rw [map_zero]
    refine h x (sub ?_)
    rw [ball_pi x0 ε0]
    exact hx

/-- distinct monomials have a nonsingular evaluation matrix at suitably many points -/
lemma exists_unisolvent {σ : Type*} [Fintype σ] (β : K → σ → ℕ) (inj : Function.Injective β)
    (le : Fintype.card K ≤ Fintype.card T) :
    ∃ z : T → σ → ℝ, ∀ m : K → ℝ, ∃ a : T → ℝ, ∀ k, ∑ t, (∏ b : σ, z t b ^ β k b) * a t = m k := by
  classical
  set ψ : (σ → ℝ) → (K → ℝ) := fun x k => ∏ b, x b ^ β k b with hψ
  have top : Submodule.span ℝ (Set.range ψ) = ⊤ := by
    by_contra h
    obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h) inferInstance
    set c : K → ℝ := fun k => φ (Pi.single k 1) with hc
    have rep : ∀ v : K → ℝ, φ v = ∑ k, v k * c k := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp [hc, map_sum]
    set e : K → σ →₀ ℕ := fun k => Finsupp.equivFunOnFinite.symm (β k) with he
    have einj : Function.Injective e := fun a b h => inj (Finsupp.equivFunOnFinite.symm.injective h)
    set P : MvPolynomial σ ℝ := ∑ k, MvPolynomial.monomial (e k) (c k) with hP
    have P0 : P = 0 := by
      refine MvPolynomial.funext fun x => ?_
      have z : φ (ψ x) = 0 := by
        have : φ (ψ x) ∈ (Submodule.span ℝ (Set.range ψ)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)
        rwa [hφ, Submodule.mem_bot] at this
      rw [rep] at z
      rw [map_zero, hP, map_sum, ← z]
      refine sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.eval_monomial, mul_comm, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    have c0 : ∀ k, c k = 0 := fun k => by
      have := congrArg (fun p : MvPolynomial σ ℝ => p.coeff (e k)) P0
      rw [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at this
      simpa [MvPolynomial.coeff_monomial, einj.eq_iff] using this
    refine φ0 (LinearMap.ext fun v => ?_)
    rw [rep, LinearMap.zero_apply]
    exact sum_eq_zero fun k _ => by rw [c0, mul_zero]
  obtain ⟨s, ssub, sspan, sli⟩ := exists_linearIndependent ℝ (Set.range ψ)
  rw [top] at sspan
  have sfin : s.Finite := sli.set_finite_of_isNoetherian
  have := sfin.fintype
  have cs : Fintype.card s ≤ Fintype.card T := by
    have := sli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this.trans le
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le cs
  have pre : ∀ v : s, ∃ x, ψ x = v := fun v => ssub v.2
  choose x hx using pre
  set z : T → σ → ℝ := fun t => if h : ∃ v, emb v = t then x h.choose else 0 with hz
  have zemb : ∀ v, z (emb v) = x v := fun v => by
    have h : ∃ w, emb w = emb v := ⟨v, rfl⟩
    rw [hz]
    simp only [dif_pos h]
    rw [emb.injective h.choose_spec]
  refine ⟨z, fun m => ?_⟩
  have mm : m ∈ Submodule.span ℝ (Set.range ((↑) : s → K → ℝ)) := by
    rw [Subtype.range_coe, sspan]; trivial
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 mm
  refine ⟨fun t => if h : ∃ v, emb v = t then d h.choose else 0, fun k => ?_⟩
  rw [← hd, Finset.sum_apply, eq_comm]
  refine sum_of_injOn (fun v => emb v) emb.injective.injOn (fun _ _ => mem_univ _)
    (fun t _ ht => ?_) (fun v _ => ?_)
  · have n : ¬ ∃ v, emb v = t := fun ⟨v, hv⟩ => ht ⟨v, mem_univ _, hv⟩
    simp only [dite_eq_right_iff.2 fun h => absurd h n, mul_zero]
  · have h : ∃ w, emb w = emb v := ⟨v, rfl⟩
    have e : (if h : ∃ w, emb w = emb v then d h.choose else 0) = d v := by
      rw [dite_eq_left h, emb.injective h.choose_spec]
    change _ = (∏ b, z (emb v) b ^ β k b) * (if h : ∃ w, emb w = emb v then d h.choose else 0)
    rw [e, zemb, Pi.smul_apply, smul_eq_mul, mul_comm, ← hx v]

end SGF.CodeArr
