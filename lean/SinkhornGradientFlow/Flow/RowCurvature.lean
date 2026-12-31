module
public import SinkhornGradientFlow.Flow.CrossTransport
public import SinkhornGradientFlow.Flow.GibbsVariance
import SinkhornGradientFlow.Flow.CrossRow
import SinkhornGradientFlow.Flow.RowCov

/-! # The curvature of the rows of the self plan, l. 9730–9785

The rows `R_x` of the self plan of `p ∝ e^{-U}`, `m ≤ D²U ≤ L`, are the laws with density proportional to `e^{-W_x}`,
`W_x(y) = U(y) + (G(y) - ⟨x,y⟩)/ε`, and `D²W_x(y) = D²U(y) + ε⁻² Cov(R_y)` does not depend on `x`. The best constants `k ≤ D²W_x ≤ Λ` satisfy
`k ≥ m + 1/(ε²Λ)` and `Λ ≤ L + 1/(ε²k)`; hence `k ≥ m/(2Lε)` and `Λ ≤ 2L/(mε)` if `mε ≤ 1`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {p : PTwo (E d)} {U g : E d → ℝ} {m L k Λ : ℝ}

/-- `W_x(y) = U(y) + (G(y) - ⟨x,y⟩)/ε` -/
def rowPot (ε : Coeff) (p : PTwo (E d)) (g U : E d → ℝ) (x y : E d) : ℝ := U y + (rightPot ε p g y - ⟪x, y⟫) / ε.1

section
variable (hm : 0 < m) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (hp : HasPotential p U) (h : IsDualPair ε p p g g)
include hm hU h1 hp h

theorem volume_ac_target : (volume : Measure (E d)) ≪ p.meas :=
  IsStronglyLogConcave.volume_absolutelyContinuous (p := p) ⟨U, hU, h1, hp⟩ hm

theorem contDiff_rowPot (x : E d) : ContDiff ℝ 2 (rowPot ε p g U x) := by
  have hr := h.contDiff_rightPot (volume_ac_target hm hU h1 hp h)
  unfold rowPot
  exact hU.add (((hr.of_le (by simp)).sub (contDiff_const.inner ℝ contDiff_id)).div_const _)

/-- the rows as Gibbs laws -/
theorem rowLaw_self_eq (x : E d) : rowLaw ε p g x = volume.tilted fun y => -rowPot ε p g U x y := by
  have e1 : (fun y => (⟪x, y⟫ - g y) / ε.1) =ᵐ[p.meas] fun y => (⟪x, y⟫ - rightPot ε p g y) / ε.1 :=
    h.ae_eq_rightPot.mono fun y hy => by simp only; rw [hy]
  rw [rowLaw, tilted_congr e1, hp, tilted_tilted (target_moments hm hU h1).1]
  congr 1; funext y
  simp only [Pi.add_apply, rowPot]; ring

/-- `D²W_x(y)(v,v) = D²U(y)(v,v) + ε⁻² Var_{R_y}⟨v,·⟩` -/
theorem hessian_rowPot (x y v : E d) : iteratedFDeriv ℝ 2 (rowPot ε p g U x) y ![v, v] =
    iteratedFDeriv ℝ 2 U y ![v, v] + (ε.1 ^ 2)⁻¹ * variance (fun z => ⟪v, z⟫) (rowLaw ε p g y) := by
  have hε := ε.2
  have hv := volume_ac_target hm hU h1 hp h
  have a1 (y : E d) : HasFDerivAt (rowPot ε p g U x) (fderiv ℝ U y + ε.1⁻¹ • innerSL ℝ (condMean ε p p y - x)) y := by
    have b1 := (hU.differentiable (by norm_num) y).hasFDerivAt
    have b2 := h.hasFDerivAt_rightPot hv y
    have b3 : HasFDerivAt (fun y : E d => ⟪x, y⟫) (innerSL ℝ x) y := (innerSL ℝ x).hasFDerivAt
    refine ((b1.add ((b2.sub b3).mul_const ε.1⁻¹)).congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [rowPot, div_eq_mul_inv])
    rw [map_sub]
  have a2 : fderiv ℝ (rowPot ε p g U x) = fun y => fderiv ℝ U y + ε.1⁻¹ • innerSL ℝ (condMean ε p p y - x) := funext fun y => (a1 y).fderiv
  have c1 : DifferentiableAt ℝ (fderiv ℝ U) y := (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y
  have c2 := ((h.contDiff_condMean_right hv).differentiable (by norm_num) y).hasFDerivAt
  have a3 := c1.hasFDerivAt.add (((innerSL ℝ).hasFDerivAt.comp y (c2.sub_const x)).const_smul ε.1⁻¹)
  have a4 := h.inner_fderiv_condMean (Or.inr rfl) y v
  have a5 : fderiv ℝ (fun y => fderiv ℝ U y + ε.1⁻¹ • innerSL ℝ (condMean ε p p y - x)) y = _ := a3.fderiv
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, a2, a5, ← a4]
  simp
  rw [real_inner_comm]
  field_simp
  exact innerSL_apply_apply _ _ _

/-- a lower bound for the curvature gives an upper bound -/
theorem hessianLE_rowPot (h2 : HessianLE L U) (hk : 0 < k) (hc : ∀ x, HessianGE k (rowPot ε p g U x)) (x : E d) :
    HessianLE (L + (ε.1 ^ 2 * k)⁻¹) (rowPot ε p g U x) := fun y v => by
  have hε := ε.2
  have hs := HessianGE.strongConvexOn (contDiff_rowPot hm hU h1 hp h y) (hc y)
  have h3 : variance (fun z => ⟪v, z⟫) (rowLaw ε p g y) ≤ ‖v‖ ^ 2 / k := by
    rw [rowLaw_self_eq hm hU h1 hp h y]; exact variance_inner_tilted_neg_le hs hk v
  rw [hessian_rowPot hm hU h1 hp h]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (ε.1 ^ 2)⁻¹)
  have h5 : (ε.1 ^ 2)⁻¹ * (‖v‖ ^ 2 / k) = (ε.1 ^ 2 * k)⁻¹ * ‖v‖ ^ 2 := by field_simp
  have h6 := h2 y v
  rw [add_mul]; linarith

theorem exists_row_PTwo (hk : 0 < k) (hc : ∀ x, HessianGE k (rowPot ε p g U x)) (x : E d) :
    ∃ P : PTwo (E d), P.meas = rowLaw ε p g x ∧ HasPotential P (rowPot ε p g U x) := by
  obtain ⟨_, i1, i2, _⟩ := target_moments hk (contDiff_rowPot hm hU h1 hp h x) (hc x)
  let P : PTwo (E d) := WassersteinSpace.mk ⟨volume.tilted fun y => -rowPot ε p g U x y, i1⟩ i2
  have e : P.meas = volume.tilted fun y => -rowPot ε p g U x y := PTwo.meas_mk _ _
  exact ⟨P, e.trans (rowLaw_self_eq hm hU h1 hp h x).symm, e⟩

/-- an upper bound for the curvature improves the lower bound -/
theorem hessianGE_rowPot (hc : ∀ x, HessianGE m (rowPot ε p g U x)) (hmΛ : m ≤ Λ) (hC : ∀ x, HessianLE Λ (rowPot ε p g U x)) (x : E d) :
    HessianGE (m + (ε.1 ^ 2 * Λ)⁻¹) (rowPot ε p g U x) := fun y v => by
  have hε := ε.2
  have hΛ : 0 < Λ := hm.trans_le hmΛ
  obtain ⟨P, e1, e2⟩ := exists_row_PTwo hm hU h1 hp h hm hc y
  have h3 := le_variance_inner hm hmΛ (contDiff_rowPot hm hU h1 hp h y) (hc y) (hC y) e2 v
  rw [e1] at h3
  rw [hessian_rowPot hm hU h1 hp h]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (ε.1 ^ 2)⁻¹)
  have h5 : (ε.1 ^ 2)⁻¹ * (‖v‖ ^ 2 / Λ) = (ε.1 ^ 2 * Λ)⁻¹ * ‖v‖ ^ 2 := by field_simp
  have h6 := h1 y v
  rw [add_mul]; linarith

/-- **the curvature of the rows** -/
theorem exists_row_curvature [NeZero d] (h2 : HessianLE L U) : ∃ k Λ : ℝ, m ≤ k ∧ 0 < Λ ∧ m + (ε.1 ^ 2 * Λ)⁻¹ ≤ k ∧ Λ ≤ L + (ε.1 ^ 2 * k)⁻¹ ∧
    ∀ x, HessianGE k (rowPot ε p g U x) ∧ HessianLE Λ (rowPot ε p g U x) := by
  have hε := ε.2
  have hc : ∀ x, HessianGE m (rowPot ε p g U x) := fun x y v => by
    rw [hessian_rowPot hm hU h1 hp h]
    have := h1 y v
    have : 0 ≤ (ε.1 ^ 2)⁻¹ * variance (fun z => ⟪v, z⟫) (rowLaw ε p g y) := mul_nonneg (by positivity) (variance_nonneg _ _)
    linarith
  set S : Set ℝ := {Λ | ∀ x, HessianLE Λ (rowPot ε p g U x)} with hS
  have hne : S.Nonempty := ⟨_, hessianLE_rowPot hm hU h1 hp h h2 hm hc⟩
  have hb : ∀ Λ ∈ S, m ≤ Λ := fun Λ hΛ => by
    set e := EuclideanSpace.basisFun (Fin d) ℝ 0
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 0
    have := (hc 0 0 e).trans (hΛ 0 0 e)
    simpa [he] using this
  have hbd : BddBelow S := ⟨m, hb⟩
  have hmem : sInf S ∈ S := fun x y v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simpa using hne.some_mem x y 0
    have hv2 : 0 < ‖v‖ ^ 2 := by positivity
    rw [← div_le_iff₀ hv2]
    exact le_csInf hne fun Λ hΛ => (div_le_iff₀ hv2).2 (hΛ x y v)
  have h3 : m ≤ sInf S := le_csInf hne hb
  have h4 := hessianGE_rowPot hm hU h1 hp h hc h3 hmem
  have h5 : m ≤ m + (ε.1 ^ 2 * sInf S)⁻¹ := by have := hm.trans_le h3; linarith [inv_pos.2 (mul_pos (pow_pos hε 2) this)]
  exact ⟨m + (ε.1 ^ 2 * sInf S)⁻¹, sInf S, h5, hm.trans_le h3, le_rfl,
    csInf_le hbd (hessianLE_rowPot hm hU h1 hp h h2 (hm.trans_le h5) h4), fun x => ⟨h4 x, hmem x⟩⟩

end

/-- the two inequalities for `k` and `Λ` give the bounds of order `1/ε` in (sh:curv), with `κ = L/m` -/
theorem curvature_bounds {e : ℝ} (he : 0 < e) (hm : 0 < m) (hmL : m ≤ L) (hme : m * e ≤ 1) (hk : m ≤ k) (hΛ : 0 < Λ)
    (h1 : m + (e ^ 2 * Λ)⁻¹ ≤ k) (h2 : Λ ≤ L + (e ^ 2 * k)⁻¹) : Λ ≤ 2 * (L / m) / e ∧ (2 * (L / m) * e)⁻¹ ≤ k := by
  have hL : 0 < L := hm.trans_le hmL
  have hk0 : 0 < k := hm.trans_le hk
  have hκ : 1 ≤ L / m := (one_le_div hm).2 hmL
  -- `(eΛ)² ≤ κ (1 + eΛ)`
  have h3 : (e ^ 2 * k)⁻¹ ≤ Λ / (1 + m * e ^ 2 * Λ) := by
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ hΛ]
    have : e ^ 2 * Λ * (m + (e ^ 2 * Λ)⁻¹) = 1 + m * e ^ 2 * Λ := by field_simp; ring
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ e ^ 2 * Λ)
    linarith
  have h4 : m * (e * Λ) ^ 2 ≤ L * (1 + e * Λ) := by
    have h5 : 0 < 1 + m * e ^ 2 * Λ := by positivity
    have h6 : Λ * (1 + m * e ^ 2 * Λ) ≤ L * (1 + m * e ^ 2 * Λ) + Λ := by
      have h7 := mul_le_mul_of_nonneg_right (h2.trans (add_le_add_right h3 L)) h5.le
      rwa [add_mul, div_mul_cancel₀ _ h5.ne'] at h7
    have h8 : L * (m * e ^ 2 * Λ) ≤ L * (e * Λ) := by
      refine mul_le_mul_of_nonneg_left ?_ hL.le
      have := mul_le_mul_of_nonneg_right hme (by positivity : 0 ≤ e * Λ)
      nlinarith
    nlinarith
  have h5 : Λ ≤ 2 * (L / m) / e := by
    rw [le_div_iff₀ he]
    by_contra hcon
    rw [not_le] at hcon
    set t := Λ * e
    have h6 : t ^ 2 ≤ L / m * (1 + t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]; simp only [t]; nlinarith
    nlinarith
  refine ⟨h5, le_trans ?_ (le_trans (by linarith : (e ^ 2 * Λ)⁻¹ ≤ m + (e ^ 2 * Λ)⁻¹) h1)⟩
  refine inv_anti₀ (by positivity) ?_
  calc e ^ 2 * Λ ≤ e ^ 2 * (2 * (L / m) / e) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by field_simp

end SGF
