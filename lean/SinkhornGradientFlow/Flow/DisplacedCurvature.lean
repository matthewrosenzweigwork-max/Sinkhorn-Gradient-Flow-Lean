module
public import SinkhornGradientFlow.Flow.DisplacementInverse
public import SinkhornGradientFlow.Flow.CrossRow
public import SinkhornGradientFlow.Linear.Diagonal
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-! # The curvature of a displaced marginal

Manuscript, lines 5382–5394: if `p = e^{-U}` with `D²U ≥ m` and `J` is smooth with compact support then for small `δ` the law of `Y + δ J(Y)` has the
potential `U_δ(y + δ J(y)) = U(y) + log det(I + δ DJ(y))` with `D²U_δ ≥ m/2`, and the conditional laws given the first variable inherit the bound. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- a potential moves by the change of variables formula: `φ` a smooth bijection with positive Jacobian, `W ∘ φ = U + log det Dφ` -/
theorem map_withDensity_exp {φ : V → V} {φ' : V → V →L[ℝ] V} (hφ : ∀ y, HasFDerivAt φ (φ' y) y) (hb : Function.Bijective φ) (hdet : ∀ y, 0 < (φ' y).det)
    {U W : V → ℝ} (h : ∀ y, W (φ y) = U y + Real.log (φ' y).det) :
    (volume.withDensity fun y => ENNReal.ofReal (Real.exp (-U y))).map φ = volume.withDensity fun z => ENNReal.ofReal (Real.exp (-W z)) := by
  have hm : Measurable φ := (continuous_iff_continuousAt.2 fun y => (hφ y).continuousAt).measurable
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hm hs) (fun y _ => (hφ y).hasFDerivWithinAt) hb.1.injOn
    fun z => ENNReal.ofReal (Real.exp (-W z))
  rw [image_preimage_eq s hb.2] at h1
  rw [h1]
  refine lintegral_congr fun y => ?_
  rw [h, abs_of_pos (hdet y), ← ENNReal.ofReal_mul (hdet y).le, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (hdet y)]
  congr 1
  have := (hdet y).ne'
  field_simp

/-- **l. 5382–5394**: the potential `Uδ` of the displaced second marginal, its formula, and the lower bound `m/2` of its Hessian -/
theorem displaced_curvature {p : PTwo V} {m L : ℝ} {U : V → ℝ} (hm : 0 < m) (hU : IsPotential m L p U) {J : V → V} (hJ : ContDiff ℝ ∞ J)
    (hJc : HasCompactSupport J) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, |δ| < δ₀ → ∀ ν : PTwo V, ν.meas = p.meas.map (fun y => y + δ • J y) →
      ∃ Uδ : V → ℝ, ContDiff ℝ ∞ Uδ ∧ ν.meas = volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-Uδ z))) ∧
        (∀ y, 0 < LinearMap.det ((ContinuousLinearMap.id ℝ V + δ • fderiv ℝ J y : V →L[ℝ] V) : V →ₗ[ℝ] V) ∧
          Uδ (y + δ • J y) = U y + Real.log (LinearMap.det ((ContinuousLinearMap.id ℝ V + δ • fderiv ℝ J y : V →L[ℝ] V) : V →ₗ[ℝ] V))) ∧
        HessianGE (m / 2) Uδ := by
  obtain ⟨χ, T, cχ, h0, ⟨δ₀, hδ₀, h1⟩, cT, a1, a2, a3, a4⟩ := exists_displacement_inverse hJ hJc
  -- the family of potentials
  set M : ℝ × V → V →L[ℝ] V := fun w => ContinuousLinearMap.id ℝ V + χ w.1 • fderiv ℝ J (T w) with hM
  have cM : ContDiff ℝ ∞ M := contDiff_const.add ((cχ.comp contDiff_fst).smul ((hJ.fderiv_right (m := ∞) (by simp)).comp cT))
  set Us : ℝ × V → ℝ := fun w => U (T w) + Real.log (M w).det with hUs
  have cUs : ContDiff ℝ ∞ Us := (hU.contDiff.comp cT).add ((ContinuousLinearMap.contDiff_det.comp cM).log fun w => (a4 w.1 (T w)).ne')
  have t0 : ∀ z, T (0, z) = z := fun z => by simpa [h0] using a2 0 z
  have u0 : ∀ z, Us (0, z) = U z := fun z => by
    have e : M (0, z) = ContinuousLinearMap.id ℝ V := by simp only [hM, h0, zero_smul, add_zero]
    have e1 : (M (0, z)).det = 1 := by rw [e]; exact LinearMap.det_id
    simp only [hUs]; rw [t0, e1, Real.log_one, add_zero]
  have hout : ∀ δ, ∀ z ∉ tsupport J, Us (δ, z) = Us (0, z) := fun δ z hz => by
    have e : fderiv ℝ J z = 0 := by
      have h2 : J =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz
      rw [h2.fderiv_eq]; simp
    have e1 : M (δ, z) = ContinuousLinearMap.id ℝ V := by simp only [hM]; rw [a3 δ z hz, e, smul_zero, add_zero]
    have e2 : (M (δ, z)).det = 1 := by rw [e1]; exact LinearMap.det_id
    rw [u0]; simp only [hUs]; rw [a3 δ z hz, e2, Real.log_one, add_zero]
  obtain ⟨δ₁, hδ₁, h2⟩ := iteratedFDeriv_partial_close cUs hJc hout 2 (half_pos hm)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun δ hδ ν hν => ⟨fun z => Us (δ, z), cUs.comp (contDiff_const.prodMk contDiff_id), ?_, fun y => ?_, fun z v => ?_⟩⟩
  · have e : χ δ = δ := h1 δ (hδ.trans_le (min_le_left _ _))
    rw [hν, hU.meas_eq]
    refine map_withDensity_exp (φ := fun y => y + δ • J y) (φ' := fun y => ContinuousLinearMap.id ℝ V + δ • fderiv ℝ J y)
      (fun y => (hasFDerivAt_id y).add (((hJ.differentiable (by simp)) y).hasFDerivAt.const_smul δ)) ⟨fun y y' h => ?_, fun z => ⟨T (δ, z), ?_⟩⟩ (fun y => ?_) fun y => ?_
    · rw [← a1 δ y, ← a1 δ y', e]; exact congrArg (fun x => T (δ, x)) h
    · simpa only [e] using a2 δ z
    · simpa only [e] using a4 δ y
    · have h3 := a1 δ y
      rw [e] at h3
      simp only [hUs, hM]; rw [h3, e]
  · have e : χ δ = δ := h1 δ (hδ.trans_le (min_le_left _ _))
    refine ⟨by simpa only [e] using a4 δ y, ?_⟩
    have h3 := a1 δ y
    rw [e] at h3
    simp only [hUs, hM]; rw [h3, e]
  · have h3 := h2 δ (hδ.trans_le (min_le_right _ _)) z
    have e : (fun z => Us (0, z)) = U := funext u0
    rw [e] at h3
    have h4 := (iteratedFDeriv ℝ 2 (fun z => Us (δ, z)) z - iteratedFDeriv ℝ 2 U z).le_opNorm ![v, v]
    rw [Fin.prod_univ_two] at h4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4
    have h5 : ‖(iteratedFDeriv ℝ 2 (fun z => Us (δ, z)) z - iteratedFDeriv ℝ 2 U z) ![v, v]‖ ≤ m / 2 * (‖v‖ * ‖v‖) :=
      h4.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    have h6 := (abs_le.1 h5).1
    have h7 : (iteratedFDeriv ℝ 2 (fun z => Us (δ, z)) z - iteratedFDeriv ℝ 2 U z) ![v, v] = iteratedFDeriv ℝ 2 (fun z => Us (δ, z)) z ![v, v] - iteratedFDeriv ℝ 2 U z ![v, v] := rfl
    have h8 := hU.2.1 z v
    rw [h7] at h6
    nlinarith

/-- the displaced marginal is strongly log-concave with constant `m/2` -/
theorem displaced_isStronglyLogConcave {p : PTwo V} {m L : ℝ} {U : V → ℝ} (hm : 0 < m) (hU : IsPotential m L p U) {J : V → V} (hJ : ContDiff ℝ ∞ J)
    (hJc : HasCompactSupport J) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, |δ| < δ₀ → ∀ ν : PTwo V, ν.meas = p.meas.map (fun y => y + δ • J y) → IsStronglyLogConcave (m / 2) ν := by
  obtain ⟨δ₀, hδ₀, h⟩ := displaced_curvature hm hU hJ hJc
  refine ⟨δ₀, hδ₀, fun δ hδ ν hν => ?_⟩
  obtain ⟨W, cW, hW, -, hW2⟩ := h δ hδ ν hν
  refine ⟨W, cW.of_le (by exact WithTop.coe_le_coe.2 le_top), hW2, ?_⟩
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (-W x)) = 1 := by
    have := measure_univ (μ := ν.meas)
    rwa [hW, withDensity_apply _ .univ, setLIntegral_univ] at this
  have h2 : ∫ x, Real.exp (-W x) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) (by have := cW.continuous; fun_prop), h1]
    rfl
  rw [HasPotential, Measure.tilted, hW, h2]
  simp

/-- **l. 5385 and 5393–5394**: the conditional laws given the first variable inherit the bound -/
theorem displaced_rows {p : PTwo V} {m L : ℝ} {U : V → ℝ} (hm : 0 < m) (hU : IsPotential m L p U) {J : V → V} (hJ : ContDiff ℝ ∞ J)
    (hJc : HasCompactSupport J) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, |δ| < δ₀ → ∀ ν : PTwo V, ν.meas = p.meas.map (fun y => y + δ • J y) →
      ∀ (ε : Coeff) (q : PTwo V) (f g : V → ℝ), IsDualPair ε q ν f g → ∀ x, ∃ W : V → ℝ, StrongConvexOn univ (m / 2) W ∧
        rowLaw ε ν g x = volume.tilted fun y => -W y := by
  obtain ⟨δ₀, hδ₀, h⟩ := displaced_isStronglyLogConcave hm hU hJ hJc
  exact ⟨δ₀, hδ₀, fun δ hδ ν hν ε q f g hfg x => hfg.exists_rowLaw_eq_tilted_neg (h δ hδ ν hν) (half_pos hm) x⟩
end SGF.Lin
