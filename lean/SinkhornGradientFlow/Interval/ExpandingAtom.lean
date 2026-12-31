module
public import SinkhornGradientFlow.Interval.Expanding
import SinkhornGradientFlow.Independent.DilationStatement
import SinkhornGradientFlow.Flow.IsometryFlow
import SinkhornGradientFlow.Flow.Empirical
import TauCeti.MeasureTheory.Measure.Tilted
import Mathlib.Tactic

/-! # An expanding atom, for every `ε`

(sc:expanding), manuscript line 8016, for the potentials of Section 6 and every `ε > 0`; the reduction to `ε = 1` is that of
lines 10783-10798. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- the dilated target -/
theorem HasPotential.dilate {p p' : PTwo ℝ} {U : ℝ → ℝ} (hU : Measurable U) (h : HasPotential p U) {l : ℝ} (hl : 0 < l)
    (hp : p'.meas = p.meas.map fun x => l • x) : HasPotential p' fun y => U (l⁻¹ * y) := by
  have hm : Measurable fun x : ℝ => l • x := by fun_prop
  have e1 : (volume : Measure ℝ).map (fun x => l • x) = ENNReal.ofReal |l⁻¹| • volume := by
    simpa only [smul_eq_mul] using Real.map_volume_mul_left hl.ne'
  have e2 : (volume.tilted fun x => -U x).map (fun x => l • x) =
      ((volume : Measure ℝ).map fun x => l • x).tilted fun y => -U (l⁻¹ * y) := by
    rw [← Measure.map_tilted _ hm (by fun_prop)]
    congr 2
    funext x
    simp only [Function.comp, smul_eq_mul, inv_mul_cancel_left₀ hl.ne']
  have h0 : ENNReal.ofReal |l⁻¹| ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [HasPotential, hp, h, e2, e1, Measure.tilted, Measure.tilted, withDensity_smul_measure, integral_smul_measure, ← withDensity_smul _ (by fun_prop)]
  refine congrArg _ (funext fun y => ?_)
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have : |l⁻¹| ≠ 0 := abs_ne_zero.2 (inv_ne_zero hl.ne')
  rw [← mul_div_assoc, mul_div_mul_left _ _ this]

theorem hessian_dilate {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (r x v : ℝ) :
    iteratedFDeriv ℝ 2 (fun y => U (r * y)) x ![v, v] = iteratedFDeriv ℝ 2 U (r * x) ![r * v, r * v] := by
  let T : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
  have h1 := T.iteratedFDeriv_comp_right (i := 2) hU x (by norm_num)
  have e : (fun y => U (r * y)) = U ∘ T := by funext y; simp [T]
  rw [e, h1, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have e2 : (fun i => T (![v, v] i)) = ![r * v, r * v] := by funext i; fin_cases i <;> simp [T]
  rw [e2]; simp [T]

/-- **(sc:expanding)** -/
theorem exists_expanding_atom (ε : Coeff) {U : ℝ → ℝ} {m L : ℝ} (hm : 0 < m) (hU : ContDiff ℝ 2 U) (hge : HessianGE m U) (hle : HessianLE L U)
    {s p : PTwo ℝ} (hp : HasPotential p U) (hs : IsStationary ε s p) (hne : s ≠ p) :
    ∃ x ∈ s.meas.support, 0 < s.meas {x} ∧ 0 < deriv (velocity ε s p) x := by
  have hε := ε.2
  set r := √ε.1 with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hε
  have hr2 : r ^ 2 = ε.1 := Real.sq_sqrt hε.le
  set l := r⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 hr0
  have hlr : l⁻¹ = r := inv_inv r
  obtain ⟨hex, H⟩ := SGF.dilation (V := ℝ) hl0 (ε := ε) (ε' := unitCoeff) (by
    rw [hl, inv_pow, hr2]; exact (inv_mul_cancel₀ hε.ne').symm)
  obtain ⟨s', hs'⟩ := hex s
  obtain ⟨p', hp'⟩ := hex p
  obtain ⟨-, -, -, -, hvel, hst⟩ := H s p s' p' hs' hp'
  have hmeas : Measurable fun x : ℝ => l • x := by fun_prop
  have hinj : Function.Injective fun x : ℝ => l • x := fun a b hab => mul_left_cancel₀ hl0.ne' hab
  have hne' : s' ≠ p' := fun he => hne (by
    have h1 : s.meas.map (fun x => l • x) = p.meas.map fun x => l • x := by rw [← hs', ← hp', he]
    have h2 (q : PTwo ℝ) : (q.meas.map fun x => l • x).map (fun x => r • x) = q.meas := by
      rw [Measure.map_map (by fun_prop) hmeas]
      have : (fun x : ℝ => r • x) ∘ (fun x => l • x) = id := by
        funext x; simp only [Function.comp, smul_eq_mul, hl, mul_inv_cancel_left₀ hr0.ne', id]
      rw [this, Measure.map_id]
    have h3 : s.meas = p.meas := by rw [← h2 s, h1, h2 p]
    exact PTwo.ext_meas h3)
  have hline : IsLineStationary (fun y => U (r * y)) s' p' := by
    refine ⟨by fun_prop, ⟨m * r ^ 2, L * r ^ 2, by positivity, fun x v => ?_, fun x v => ?_⟩, ?_, hst.2 hs, hne'⟩
    · have := hge (r * x) (r * v)
      rw [hessian_dilate hU]
      rw [norm_mul, mul_pow, Real.norm_of_nonneg hr0.le] at this
      linarith
    · have := hle (r * x) (r * v)
      rw [hessian_dilate hU]
      rw [norm_mul, mul_pow, Real.norm_of_nonneg hr0.le] at this
      linarith
    · have := hp.dilate hU.continuous.measurable hl0 hp'
      rwa [hlr] at this
  obtain ⟨y, hy, hy1, hy2⟩ := hline.exists_expanding
  have hyr : l • (r * y) = y := by rw [smul_eq_mul, hl, inv_mul_cancel_left₀ hr0.ne']
  have hatom : s'.meas {y} = s.meas {r * y} := by
    rw [hs', Measure.map_apply hmeas (measurableSet_singleton y)]
    congr 1
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h => hinj (h.trans hyr.symm), fun h => by rw [h]; exact hyr⟩
  rw [hatom] at hy1
  refine ⟨r * y, ?_, hy1, ?_⟩
  · refine (Measure.mem_support_iff_forall _).2 fun u hu => hy1.trans_le (measure_mono (singleton_subset_iff.2 (mem_of_mem_nhds hu)))
  · have e : velocity ε s p = fun x => r * velocity unitCoeff s' p' (l * x) := by
      funext x
      have := hvel x
      simp only [smul_eq_mul] at this
      rw [this, hl, mul_inv_cancel_left₀ hr0.ne']
    have h1 := (differentiable_velocity unitCoeff s' hline.hasGaussianMoment_target (l * (r * y))).hasDerivAt
    have h2 : HasDerivAt (fun x => r * velocity unitCoeff s' p' (l * x)) (r * (deriv (velocity unitCoeff s' p') (l * (r * y)) * l)) (r * y) := by
      refine HasDerivAt.const_mul r ?_
      have h3 := h1.comp (r * y) ((hasDerivAt_id (r * y)).const_mul l)
      rw [mul_one] at h3
      exact h3
    rw [e, h2.deriv, show l * (r * y) = y from hyr]
    positivity

end SGF
