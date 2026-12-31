module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Strict.MomentCompact
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.GaussianTarget.CrossMean
import SinkhornGradientFlow.GaussianTarget.SelfSquare
import SinkhornGradientFlow.Nested.TargetScore
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Flow.Oscillation
import SinkhornGradientFlow.Empirical.ConditionalCovariance

/-! # The second square and the cross mean

Manuscript, Section 7.2, lines 9301–9327: integration by parts in the cross conditional law at `x`, (ng:crossmean), and
`DB_{q,p}(x) - Γ = (1/ε) Γ Cov(L(Y) + (ε/2) ψ(Y), Y | X = x)`, for every `x`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ} {a : ℝ} {M : ℝ≥0}

/-- `L(y)·u + (ε/2) ψ(y)·u`, with `g(y) = E[X | Y = y]` and `ψ(y)·u = y·u/β - ∇U(y)·u` -/
@[expose] def crossM (ε : Coeff) (q p : PTwo (E d)) (U : E d → ℝ) (u : E d) (β ρ : ℝ) (y : E d) : ℝ :=
  ρ * ⟪y, u⟫ - ⟪condMean ε p q y, u⟫ + ε.1 * (⟪y, u⟫ / β - ⟪gradient U y, u⟫)

/-- the cross conditional law at `x` has the potential `U + (ζ - x·y)/ε`, l. 9303 -/
theorem exists_row_potential (h : IsMatchedTarget ε p U) (hp : p ∈ gaussianSet (E d) a M) (ha : 0 < a)
    (hd : IsDualPair ε q p f g) (x : E d) : ∃ (r : PTwo (E d)) (Ũ : E d → ℝ), r.meas = rowLaw ε p g x ∧ HasPotential r Ũ ∧
      ContDiff ℝ 1 Ũ ∧ ∀ y v, ε.1 * fderiv ℝ Ũ y v = ε.1 * ⟪gradient U y, v⟫ + ⟪condMean ε p q y, v⟫ - ⟪x, v⟫ := by
  have hε := ε.2
  have hG := hasGaussianMoment_of_mem_gaussianSet ha hp
  have hac : (volume : Measure (E d)) ≪ p.meas := by
    have hI : Integrable fun y => Real.exp (-U y) := by
      by_contra hn
      have : IsProbabilityMeasure p.meas := inferInstance
      rw [h.potential, tilted_of_not_integrable hn] at this
      exact absurd this.measure_univ (by simp)
    rw [h.potential]
    exact absolutelyContinuous_tilted hI
  have hP := hd.isProbabilityMeasure_rowLaw (Or.inl hG) x
  have hM := hd.memLp_id_rowLaw (Or.inl hG) x
  have hM' : HasFiniteMoment 2 (rowLaw ε p g x) := hasFiniteMoment_iff_memLp_id.2 hM
  set r : PTwo (E d) := WassersteinSpace.mk ⟨rowLaw ε p g x, hP⟩ hM' with hr
  have er : r.meas = rowLaw ε p g x := PTwo.meas_mk _ _
  have hζ := hd.contDiff_rightPot hac
  set Ũ : E d → ℝ := fun y => U y + (rightPot ε q f y - ⟪x, y⟫) / ε.1 with hU
  have hU1 : ContDiff ℝ 1 U := h.contDiff
  have cU : ContDiff ℝ 1 Ũ := hU1.add (((hζ.of_le le_top).sub (innerSL ℝ x).contDiff).div_const _)
  refine ⟨r, Ũ, er, ?_, cU, fun y v => ?_⟩
  · unfold HasPotential
    rw [er, rowLaw, tilted_congr (g := fun y => (⟪x, y⟫ - rightPot ε q f y) / ε.1)
      ((hd.ae_eq_rightPot).mono fun y hy => by simp only [hy]), h.potential]
    by_cases hI : Integrable fun y => Real.exp (-U y)
    · rw [tilted_tilted hI]
      congr 1
      funext y
      simp only [hU, Pi.add_apply]
      field_simp
      ring
    · exfalso
      have : IsProbabilityMeasure p.meas := inferInstance
      rw [h.potential, tilted_of_not_integrable hI] at this
      exact absurd this.measure_univ (by simp)
  · have h1 : HasFDerivAt Ũ (fderiv ℝ U y + (ε.1)⁻¹ • (innerSL ℝ (condMean ε p q y) - innerSL ℝ x)) y := by
      have h2 := ((hU1.differentiable (by norm_num)) y).hasFDerivAt
      have h3 := ((hd.hasFDerivAt_rightPot hac y).sub (innerSL ℝ x).hasFDerivAt).const_mul (ε.1)⁻¹
      refine (h2.add h3).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp only [hU, Pi.add_apply, Pi.sub_apply, innerSL_apply_apply]
      rw [div_eq_inv_mul]
    have h4 : ⟪gradient U y, v⟫ = fderiv ℝ U y v := by rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [h1.fderiv, h4]
    change ε.1 * (fderiv ℝ U y v + (ε.1)⁻¹ * (⟪condMean ε p q y, v⟫ - ⟪x, v⟫)) = _
    field_simp
    ring

/-- **(ng:crossmean)** and **the derivative of the cross mean**, l. 9301–9327, for every `x` -/
theorem crossM_moments (h : IsMatchedTarget ε p U) (hq : q ∈ gaussianSet (E d) a M)
    (hp : p ∈ gaussianSet (E d) a M) (ha : 0 < a) (hd : IsDualPair ε q p f g) (x u : E d) {β ρ : ℝ} (hβ : β ≠ 0) (hρ : IsCorrelation ε β ρ) :
    MemLp (crossM ε q p U u β ρ) 2 (rowLaw ε p g x) ∧
    ∫ y, crossM ε q p U u β ρ y ∂rowLaw ε p g x = ρ⁻¹ * ⟪condMean ε q p x, u⟫ - ⟪x, u⟫ ∧
    ∀ v, ρ * cov[crossM ε q p U u β ρ, fun y => ⟪y, v⟫; rowLaw ε p g x] =
      ε.1 * (⟪fderiv ℝ (condMean ε q p) x v, u⟫ - ρ * ⟪v, u⟫) := by
  have hε := ε.2
  have hG := hasGaussianMoment_of_mem_gaussianSet ha hp
  have hP := hd.isProbabilityMeasure_rowLaw (Or.inl hG) x
  obtain ⟨r, Ũ, er, hŨ, cŨ, dŨ⟩ := exists_row_potential h hp ha hd x
  have hL (v : E d) : MemLp (fun y => ⟪y, v⟫) 2 r.meas := r.memLp_id.inner_const v
  have hgr (v : E d) : MemLp (fun y => ⟪gradient U y, v⟫) 2 r.meas :=
    (memLp_gradient_potential (by norm_num) (by norm_num) h.contDiff h.lower h.upper r).inner_const v
  -- the reversed mean has linear growth
  have hB (v : E d) : MemLp (fun y => ⟪condMean ε p q y, v⟫) 2 r.meas := by
    obtain ⟨C, hC, H⟩ := exists_condMean_growth (E d) ε ha M
    have k : MemLp (fun y : E d => C * (1 + ‖y‖)) 2 r.meas := ((memLp_const 1).add r.memLp_id.norm).const_mul C
    have hc : MemLp (condMean ε p q) 2 r.meas :=
      k.mono' (measurable_condMean ε p q).aestronglyMeasurable (ae_of_all _ fun y => (H p hp q hq y).1)
    exact hc.inner_const v
  have hD (v : E d) : MemLp (fun y => fderiv ℝ Ũ y v) 2 r.meas := by
    have e (y : E d) : fderiv ℝ Ũ y v = ⟪gradient U y, v⟫ + (ε.1)⁻¹ * (⟪condMean ε p q y, v⟫ - ⟪x, v⟫) := by
      have := dŨ y v
      field_simp
      linarith
    simp only [e]
    exact (hgr v).add (((hB v).sub (memLp_const _)).const_mul _)
  have hβρ : ρ + ε.1 / β = ρ⁻¹ := by
    obtain ⟨h1, h2, h3⟩ := hρ
    field_simp
    linarith
  have e (y : E d) : crossM ε q p U u β ρ y = ρ⁻¹ * ⟪y, u⟫ + (-ε.1) * fderiv ℝ Ũ y u + (-1) * ⟪x, u⟫ := by
    rw [crossM, ← hβρ]
    linear_combination dŨ y u
  have hM : MemLp (crossM ε q p U u β ρ) 2 r.meas := by
    rw [funext e]
    exact (((hL u).const_mul _).add ((hD u).const_mul _)).add ((memLp_const _).const_mul _)
  -- integration by parts in the row
  have ibp0 (v : E d) : ∫ y, fderiv ℝ Ũ y v ∂r.meas = 0 := by
    have := hŨ.integral_fderiv cŨ (φ := fun _ => 1) contDiff_const v (integrable_const _)
      (by simpa using (hD v).integrable one_le_two) (by simp)
    simpa using this.symm
  have ibp1 (v : E d) : ∫ y, ⟪y, v⟫ * fderiv ℝ Ũ y u ∂r.meas = ⟪u, v⟫ := by
    have ed (y : E d) : fderiv ℝ (fun y : E d => ⟪y, v⟫) y u = ⟪u, v⟫ := by
      have : HasFDerivAt (fun y : E d => ⟪y, v⟫) (innerSL ℝ v) y :=
        (innerSL ℝ v).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun y => real_inner_comm _ _)
      rw [this.fderiv, innerSL_apply_apply, real_inner_comm]
    have := hŨ.integral_fderiv cŨ (φ := fun y => ⟪y, v⟫) (contDiff_id.inner ℝ contDiff_const) u ((hL v).integrable one_le_two)
      ((hL v).integrable_mul (hD u)) (by simp only [ed]; exact integrable_const _)
    rw [← this]
    simp only [ed]
    simp
  have hm (v : E d) : ∫ y, ⟪y, v⟫ ∂r.meas = ⟪condMean ε q p x, v⟫ := by
    rw [er, hd.condMean_eq, real_inner_comm, ← integral_inner (by rw [← er]; exact r.memLp_id.integrable one_le_two)]
    simp only [real_inner_comm]
  have hint : ∫ y, crossM ε q p U u β ρ y ∂r.meas = ρ⁻¹ * ⟪condMean ε q p x, u⟫ - ⟪x, u⟫ := by
    simp only [e]
    rw [(integral_comb ((hL u).integrable one_le_two) ((hD u).integrable one_le_two) (integrable_const _) _ _ _).2, hm, ibp0]
    simp
    ring
  rw [← er]
  refine ⟨hM, hint, fun v => ?_⟩
  have h1 := (hd.inner_fderiv_condMean_eq_covariance (Or.inl hG) x v u).1
  rw [← er] at h1
  have h2 : ∫ y, crossM ε q p U u β ρ y * ⟪y, v⟫ ∂r.meas = ρ⁻¹ * ∫ y, ⟪y, v⟫ * ⟪y, u⟫ ∂r.meas - ε.1 * ⟪u, v⟫ -
      ⟪x, u⟫ * ⟪condMean ε q p x, v⟫ := by
    have e2 (y : E d) : crossM ε q p U u β ρ y * ⟪y, v⟫ = ρ⁻¹ * (⟪y, v⟫ * ⟪y, u⟫) + (-ε.1) * (⟪y, v⟫ * fderiv ℝ Ũ y u) +
        (-⟪x, u⟫) * ⟪y, v⟫ := by rw [e]; ring
    simp only [e2]
    have k1 : Integrable (fun y => ⟪y, v⟫ * ⟪y, u⟫) r.meas := (hL v).integrable_mul (hL u)
    have k2 : Integrable (fun y => ⟪y, v⟫ * fderiv ℝ Ũ y u) r.meas := (hL v).integrable_mul (hD u)
    rw [(integral_comb k1 k2 ((hL v).integrable one_le_two) _ _ _).2,
      ibp1, hm]
    ring
  have hP' : IsProbabilityMeasure r.meas := inferInstance
  rw [covariance_eq_sub hM (hL v)]
  simp only [Pi.mul_apply]
  rw [h2, hint, hm, real_inner_comm u v]
  have hρ0 := hρ.1.ne'
  field_simp
  linear_combination (-1 : ℝ) * h1

end SGF
