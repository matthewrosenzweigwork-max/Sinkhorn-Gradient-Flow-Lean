module

public import SinkhornGradientFlow.Slow.Bregman
public import SinkhornGradientFlow.Slow.OldJ
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Proposition C.11: the gradient of the auxiliary energy (l. 17744 and 17752) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

/-- the derivative of a polynomial along a curve -/
theorem hasDerivAt_eval_curve {σ : Type*} {I : Finset σ} {P : MvPolynomial σ ℝ} (hP : ∀ v ∈ P.vars, v ∈ I) {x : ℝ → σ → ℝ} {u : σ → ℝ} {r : ℝ}
    (hx : ∀ v ∈ I, HasDerivAt (fun r => x r v) (u v) r) :
    HasDerivAt (fun r : ℝ => MvPolynomial.eval (x r) P) (∑ v ∈ I, MvPolynomial.eval (x r) (MvPolynomial.pderiv v P) * u v) r := by
  classical
  have mem : P ∈ MvPolynomial.supported ℝ (I : Set σ) := MvPolynomial.mem_supported.2 fun v hv => hP v hv
  clear hP
  rw [MvPolynomial.supported] at mem
  induction mem using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨w, hw, rfl⟩ := hp
    simp only [MvPolynomial.eval_X]
    rw [Finset.sum_eq_single_of_mem w hw fun v _ ne => by rw [MvPolynomial.pderiv_X_of_ne ne.symm, map_zero, zero_mul], MvPolynomial.pderiv_X_self, map_one, one_mul]
    exact hx w hw
  | algebraMap a =>
    simp only [MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const r a
  | add p q _ _ hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.fun_add hq
  | mul p q _ _ hp hq =>
    simp only [map_mul]
    refine (hp.fun_mul hq).congr_deriv ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    ring

section general

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem continuous_gradient {f : V → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- a continuous function of a bounded position is integrable -/
theorem integrable_comp_bounded {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {f : V → F} (hf : Continuous f) {X : Ω → V} (hX : Measurable X) {R : ℝ} (hXR : ∀ᵐ w ∂P, ‖X w‖ ≤ R) :
    Integrable (fun w => f (X w)) P := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.measurable.comp hX).aestronglyMeasurable C (hXR.mono fun w hw => hC _ (by simpa using hw))

theorem integrable_inner_gradient {f : V → ℝ} (hf : ContDiff ℝ 1 f) {X u : Ω → V} (hX : Measurable X) (hu : Measurable u) {R R' : ℝ}
    (hXR : ∀ᵐ w ∂P, ‖X w‖ ≤ R) (huR : ∀ᵐ w ∂P, ‖u w‖ ≤ R') : Integrable (fun w => ⟪gradient f (X w), u w⟫) P := by
  have h : Continuous fun z : V × V => ⟪gradient f z.1, z.2⟫ := ((continuous_gradient hf).comp continuous_fst).inner continuous_snd
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : V) R).prod (isCompact_closedBall (0 : V) R')).exists_bound_of_continuousOn h.continuousOn
  refine Integrable.of_bound (h.measurable.comp (hX.prodMk hu)).aestronglyMeasurable C ?_
  filter_upwards [hXR, huR] with w h1 h2
  exact hC (X w, u w) ⟨by simpa using h1, by simpa using h2⟩

/-- the derivative of the mean of a smooth function of a bounded position -/
theorem hasDerivAt_mean {f : V → ℝ} (hf : ContDiff ℝ 1 f) {X u : Ω → V} (hX : Measurable X) (hu : Measurable u) {R : ℝ}
    (hXR : ∀ w, ‖X w‖ ≤ R) (huR : ∀ w, ‖u w‖ ≤ R) :
    HasDerivAt (fun r : ℝ => ∫ w, f (X w + r • u w) ∂P) (∫ w, ⟪gradient f (X w), u w⟫ ∂P) 0 := by
  have hg := continuous_gradient hf
  have h : Continuous fun z : V × V => ⟪gradient f z.1, z.2⟫ := (hg.comp continuous_fst).inner continuous_snd
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : V) (2 * R)).prod (isCompact_closedBall (0 : V) R)).exists_bound_of_continuousOn h.continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (F := fun (r : ℝ) w => f (X w + r • u w)) (F' := fun (r : ℝ) w => ⟪gradient f (X w + r • u w), u w⟫)
    (x₀ := 0) (s := Icc (-1) 1) (bound := fun _ => C) (Icc_mem_nhds (by norm_num) (by norm_num))
    (.of_forall fun r => (hf.continuous.measurable.comp (hX.add (hu.const_smul r))).aestronglyMeasurable)
    (by simpa using integrable_comp_bounded (P := P) hf.continuous hX (.of_forall hXR))
    (h.measurable.comp ((hX.add (hu.const_smul (0 : ℝ))).prodMk hu)).aestronglyMeasurable
    (.of_forall fun w r hr => hC (X w + r • u w, u w) ⟨by
      rw [mem_closedBall_zero_iff]
      have h1 : |r| ≤ 1 := abs_le.2 hr
      calc _ ≤ ‖X w‖ + |r| * ‖u w‖ := (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
        _ ≤ R + 1 * R := add_le_add (hXR w) (mul_le_mul h1 (huR w) (norm_nonneg _) zero_le_one)
        _ = 2 * R := by ring, by simpa using huR w⟩)
    (integrable_const C)
    (.of_forall fun w r _ => by
      have h1 := ((hf.differentiable one_ne_zero (X w + r • u w)).hasGradientAt.hasFDerivAt).comp_hasDerivAt r (((hasDerivAt_id r).smul_const (u w)).const_add (X w))
      simp only [one_smul, InnerProductSpace.toDual_apply_apply, id] at h1
      exact h1)
  simpa using key.2

/-- the integral of a combination -/
theorem integral_combo {A : Type*} (I I' : Finset A) (c c' : A → ℝ) (k : ℝ) {f : Ω → ℝ} {g : A → Ω → ℝ} (hf : Integrable f P) (hg : ∀ α, Integrable (g α) P) :
    Integrable (fun w => f w + ∑ α ∈ I, c α * g α w + k * ∑ α ∈ I', c' α * g α w) P ∧
      ∫ w, (f w + ∑ α ∈ I, c α * g α w + k * ∑ α ∈ I', c' α * g α w) ∂P = ∫ w, f w ∂P + ∑ α ∈ I, c α * ∫ w, g α w ∂P + k * ∑ α ∈ I', c' α * ∫ w, g α w ∂P := by
  have i2 : Integrable (fun w => ∑ α ∈ I, c α * g α w) P := integrable_finsetSum _ fun α _ => (hg α).const_mul _
  have i3 : Integrable (fun w => ∑ α ∈ I', c' α * g α w) P := integrable_finsetSum _ fun α _ => (hg α).const_mul _
  refine ⟨(hf.add i2).add (i3.const_mul _), ?_⟩
  rw [integral_add (f := fun w => f w + ∑ α ∈ I, c α * g α w) (hf.add i2) (i3.const_mul _), integral_add hf i2, integral_const_mul,
    integral_finsetSum _ fun α _ => (hg α).const_mul _, integral_finsetSum _ fun α _ => (hg α).const_mul _]
  simp only [integral_const_mul]

end general

variable {J e e' : ℕ} [NeZero J]

namespace Data

variable {D : Data J e e'}

/-- the derivatives of `𝓑_n` and `𝓑` along a curve of moments -/
theorem hasDerivAt_breg_curve (t : ℝ) (n : ℕ) {m : ℝ → Ix J e e' → ℝ} {m' : Ix J e e' → ℝ} {r : ℝ} (h : ∀ α ∈ orders J e e' 1 n, HasDerivAt (fun r => m r α) (m' α) r) :
    HasDerivAt (fun r => D.breg t n (m r)) (∑ α ∈ orders J e e' 1 n, D.bregD t n α (m r) * m' α) r := by
  have h1 := hasDerivAt_eval_curve (I := (orders J e e' 1 n).disjSum (orders J e e' 1 n)) (P := Mom.EnU _ n) (fun v hv => by
    have := EnU_vars n v hv
    rcases v with α | α
    · exact Finset.inl_mem_disjSum.2 (mem_orders.2 this)
    · exact Finset.inr_mem_disjSum.2 (mem_orders.2 this)) (x := fun r => D.point t (m r)) (u := Sum.elim m' 0) (r := r) (fun v hv => by
    rcases v with α | α
    · exact (h α (Finset.inl_mem_disjSum.1 hv)).const_add _
    · exact hasDerivAt_const _ _)
  have h2 : HasDerivAt (fun r : ℝ => ∑ α ∈ orders J e e' 1 n, MvPolynomial.eval (D.base t) (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n)) * m r α)
      (∑ α ∈ orders J e e' 1 n, MvPolynomial.eval (D.base t) (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n)) * m' α) r :=
    HasDerivAt.fun_sum fun α hα => (h α hα).const_mul _
  refine ((h1.sub_const _).fun_sub h2).congr_deriv ?_
  rw [Finset.sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun α _ => by rw [bregD, sub_mul]

theorem bregD_zero {t : ℝ} {n : ℕ} {α : Ix J e e'} (h : n < Finsupp.degree α) (m : Ix J e e' → ℝ) : D.bregD t n α m = 0 := by
  rw [bregD, pderiv_EnU_zero h, map_zero, map_zero, sub_self]

theorem hasDerivAt_calB_curve (t : ℝ) {m : ℝ → Ix J e e' → ℝ} {m' : Ix J e e' → ℝ} {r : ℝ} (h : ∀ α ∈ orders J e e' 1 48, HasDerivAt (fun r => m r α) (m' α) r) :
    HasDerivAt (fun r => D.calB t (m r)) (∑ α ∈ orders J e e' 1 48, D.calBD t α (m r) * m' α) r := by
  have sub : ∀ n ∈ Finset.Icc 1 48, orders J e e' 1 n ⊆ orders J e e' 1 48 := fun n hn α hα =>
    mem_orders.2 ⟨(mem_orders.1 hα).1, (mem_orders.1 hα).2.trans (Finset.mem_Icc.1 hn).2⟩
  refine (HasDerivAt.fun_sum fun n hn => (hasDerivAt_breg_curve (D := D) t n fun α hα => h α (sub n hn hα)).const_mul (t ^ (n - 1))).congr_deriv ?_
  have e1 : ∀ n ∈ Finset.Icc 1 48, t ^ (n - 1) * ∑ α ∈ orders J e e' 1 n, D.bregD t n α (m r) * m' α = ∑ α ∈ orders J e e' 1 48, t ^ (n - 1) * D.bregD t n α (m r) * m' α := fun n hn => by
    rw [Finset.mul_sum, ← Finset.sum_subset (sub n hn) fun α hα hα' => ?_]
    · exact Finset.sum_congr rfl fun α _ => by ring
    · have : n < Finsupp.degree α := by
        by_contra c
        exact hα' (mem_orders.2 ⟨(mem_orders.1 hα).1, not_lt.1 c⟩)
      rw [bregD_zero this, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => by rw [calBD, Finset.sum_mul]

/-- the reference term of the energy is integrable -/
theorem integrable_site (Λ : D.Space) (f : Jt J e e' → ℝ) : Integrable (fun w => f (D.at' (Λ.lab w).1 0)) Λ.P := by
  have h : AEStronglyMeasurable (fun w => f (D.at' (Λ.lab w).1 0)) Λ.P :=
    ((measurable_of_countable fun ij => f (D.at' ij 0)).comp measurable_fst).comp_aemeasurable Λ.law.aemeasurable |>.aestronglyMeasurable
  exact Integrable.of_bound h (∑ ij, ‖f (D.at' ij 0)‖) (.of_forall fun w => Finset.single_le_sum (f := fun ij => ‖f (D.at' ij 0)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (Λ.lab w).1))

/-- the pairing with the gradient of the energy -/
theorem integral_gradE (Λ : D.Space) {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) (ε : Coeff) {X u : Λ.Ω → Jt J e e'}
    (hX : Measurable X) (hu : Measurable u) {R R' : ℝ} (hXR : ∀ᵐ w ∂Λ.P, ‖X w‖ ≤ R) (huR : ∀ᵐ w ∂Λ.P, ‖u w‖ ≤ R') :
    Integrable (fun w => ⟪Λ.gradE ε t X w, u w⟫) Λ.P ∧ ∫ w, ⟪Λ.gradE ε t X w, u w⟫ ∂Λ.P = ∫ w, ⟪gradient (D.J0 ε t) (X w), u w⟫ ∂Λ.P +
      ∑ α ∈ orders J e e' 1 48, D.calBD t α (Λ.dRaw X) * ∫ w, ⟪gradient (monomialAt α) (X w), u w⟫ ∂Λ.P +
      t ^ 48 * ∑ α ∈ orders J e e' 1 49, D.bregD t 49 α (Λ.dRaw X) * ∫ w, ⟪gradient (monomialAt α) (X w), u w⟫ ∂Λ.P := by
  have i0 := integrable_inner_gradient (P := Λ.P) ((D.contDiff_J0 ht ε).of_le (by simp)) hX hu hXR huR
  have i1 := fun α : Ix J e e' => integrable_inner_gradient (P := Λ.P) (contDiff_monomialAt α) hX hu hXR huR
  have e : ∀ w, ⟪Λ.gradE ε t X w, u w⟫ = ⟪gradient (D.J0 ε t) (X w), u w⟫ + ∑ α ∈ orders J e e' 1 48, D.calBD t α (Λ.dRaw X) * ⟪gradient (monomialAt α) (X w), u w⟫ +
      t ^ 48 * ∑ α ∈ orders J e e' 1 49, D.bregD t 49 α (Λ.dRaw X) * ⟪gradient (monomialAt α) (X w), u w⟫ := fun w => by
    simp only [Space.gradE, inner_add_left, sum_inner, real_inner_smul_left]
  simp only [e]
  exact integral_combo _ _ _ _ _ i0 i1

/-- **l. 17744 and 17752**: the gradient of the energy in the `L²` pairing with bounded label velocities -/
theorem energy_gradient (Λ : D.Space) {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) {ε : Coeff} (hε : ε.1 = t⁻¹) {X u : Λ.Ω → Jt J e e'}
    (hX : Measurable X) (hu : Measurable u) {R : ℝ} (hXR : ∀ w, ‖X w‖ ≤ R) (huR : ∀ w, ‖u w‖ ≤ R) :
    HasDerivAt (fun r : ℝ => Λ.energy ε t fun w => X w + r • u w) (∫ w, ⟪Λ.gradE ε t X w, u w⟫ ∂Λ.P) 0 := by
  have cJ := (D.contDiff_J0 ht ε).of_le (m := 1) (by simp)
  have hR : ∀ r : ℝ, ∀ᵐ w ∂Λ.P, ‖X w + r • u w‖ ≤ R + |r| * R := fun r => .of_forall fun w => (norm_add_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]; exact add_le_add (hXR w) (mul_le_mul_of_nonneg_left (huR w) (abs_nonneg _)))
  have h0 := hasDerivAt_mean (P := Λ.P) cJ hX hu hXR huR
  have h1 := fun α : Ix J e e' => (hasDerivAt_mean (P := Λ.P) (contDiff_monomialAt α) hX hu hXR huR).sub_const (rawMoment D.star α)
  have h2 := hasDerivAt_calB_curve (D := D) t (m := fun r => Λ.dRaw fun w => X w + r • u w) (r := 0) fun α _ => h1 α
  have h3 := hasDerivAt_breg_curve (D := D) t 49 (m := fun r => Λ.dRaw fun w => X w + r • u w) (r := 0) fun α _ => h1 α
  have e : (fun r : ℝ => Λ.energy ε t fun w => X w + r • u w) = fun r => ∫ w, D.J0 ε t (X w + r • u w) ∂Λ.P - ∫ w, D.J0 ε t (D.at' (Λ.lab w).1 0) ∂Λ.P +
      D.calB t (Λ.dRaw fun w => X w + r • u w) + t ^ 48 * D.breg t 49 (Λ.dRaw fun w => X w + r • u w) := funext fun r => by
    rw [Space.energy, integral_sub (f := fun w => D.J0 ε t (X w + r • u w)) (integrable_comp_bounded cJ.continuous (hX.add (hu.const_smul r)) (hR r)) (integrable_site Λ _)]
  rw [e]
  refine (((h0.sub_const _).fun_add h2).fun_add (h3.const_mul (t ^ 48))).congr_deriv ?_
  rw [(integral_gradE Λ ht ε hX hu (.of_forall hXR) (.of_forall huR)).2]
  simp

end Data

end SGF.SlowText
