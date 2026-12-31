module
public import SinkhornGradientFlow.Flow.EntropyFlow
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Relative entropy to a Gaussian law along the flow

(ent-flow), manuscript line 4362, for initial laws with finite relative entropy to a nondegenerate Gaussian law, and
the relation of this relative entropy to the differential entropy. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ} {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} {γ q : PTwo (E d)}

/-- the logarithm of the density of `N(b,S)` -/
def gaussLog (b : E d) (S : Matrix (Fin d) (Fin d) ℝ) (x : E d) : ℝ :=
  Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) -
    ⟪x - b, S⁻¹.toEuclideanLin (x - b)⟫ / 2

theorem continuous_gaussLog : Continuous (gaussLog b S) := by
  have : Continuous S⁻¹.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  unfold gaussLog; fun_prop

theorem gaussian_eq_withDensity (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S) :
    γ.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (gaussLog b S x)) := by
  rw [hγ, TauCeti.Probability.multivariateGaussian_eq_withDensity hS, TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  congr 1
  funext x
  have hc : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    have := hS.det_pos; positivity
  rw [gaussLog, sub_eq_add_neg, Real.exp_add, Real.exp_log hc]
  simp only [neg_div]

theorem gaussian_absolutelyContinuous (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S) : γ.meas ≪ volume := by
  rw [gaussian_eq_withDensity hS hγ]; exact withDensity_absolutelyContinuous _ _

theorem absolutelyContinuous_gaussian (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S) : volume ≪ γ.meas := by
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (gaussLog b S x)) :=
    (continuous_gaussLog.measurable.exp).ennreal_ofReal
  rw [gaussian_eq_withDensity hS hγ]
  exact withDensity_absolutelyContinuous' hm.aemeasurable (ae_of_all _ fun x => by simp [Real.exp_pos])

theorem integrable_gaussLog (b : E d) (S : Matrix (Fin d) (Fin d) ℝ) (q : PTwo (E d)) :
    Integrable (gaussLog b S) q.meas := by
  set L := S⁻¹.toEuclideanLin.toContinuousLinearMap
  have h1 : MemLp (fun x : E d => x - b) 2 q.meas := q.memLp_id.sub (memLp_const b)
  refine (integrable_const _).sub (Integrable.div_const ?_ _)
  refine (h1.integrable_norm_pow two_ne_zero |>.const_mul ‖L‖).mono'
    (by have := L.continuous; exact (by fun_prop : Continuous fun x => ⟪x - b, L (x - b)⟫).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := L.le_opNorm (x - b)
  calc ‖x - b‖ * ‖L (x - b)‖ ≤ ‖x - b‖ * (‖L‖ * ‖x - b‖) := by gcongr
    _ = ‖L‖ * ‖x - b‖ ^ 2 := by ring

theorem llr_gaussian (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S) (hq : q.meas ≪ volume) :
    llr q.meas γ.meas =ᵐ[q.meas] fun x => logDensity q.meas x - gaussLog b S x := by
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (gaussLog b S x)) :=
    (continuous_gaussLog.measurable.exp).ennreal_ofReal
  have hqγ := hq.trans (absolutelyContinuous_gaussian hS hγ)
  have hD : q.meas.HaveLebesgueDecomposition γ.meas := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have h1 := hq (Measure.rnDeriv_mul_rnDeriv (μ := q.meas) (ν := γ.meas) (κ := volume) hqγ)
  have h2 : γ.meas.rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (Real.exp (gaussLog b S x)) := by
    rw [gaussian_eq_withDensity hS hγ]; exact Measure.rnDeriv_withDensity volume hm
  have h3 : ∀ᵐ x ∂q.meas, 0 < q.meas.rnDeriv γ.meas x := Measure.rnDeriv_pos (μ := q.meas) (ν := γ.meas) hqγ
  have h4 : ∀ᵐ x ∂q.meas, q.meas.rnDeriv γ.meas x < ⊤ := hqγ (Measure.rnDeriv_lt_top q.meas γ.meas)
  filter_upwards [h1, hq h2, h3, h4] with x w1 w2 w3 w4
  rw [logDensity, ← w1, Pi.mul_apply, w2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_mul (ENNReal.toReal_pos w3.ne' w4.ne).ne' (Real.exp_pos _).ne', Real.log_exp, llr]
  ring

/-- finite relative entropy to a nondegenerate Gaussian law -/
theorem klDiv_gaussian_ne_top_iff (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S) :
    InformationTheory.klDiv q.meas γ.meas ≠ ⊤ ↔ q.meas ≪ volume ∧ Integrable (logDensity q.meas) q.meas := by
  rw [InformationTheory.klDiv_ne_top_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h1.trans (gaussian_absolutelyContinuous hS hγ)
    refine ⟨h3, ?_⟩
    refine ((h2.congr (llr_gaussian hS hγ h3)).add (integrable_gaussLog b S q)).congr (ae_of_all _ fun x => ?_)
    simp
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans (absolutelyContinuous_gaussian hS hγ),
      (h2.sub (integrable_gaussLog b S q)).congr (llr_gaussian hS hγ h1).symm⟩

theorem toReal_klDiv_gaussian (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S) (hq : q.meas ≪ volume)
    (hL : Integrable (logDensity q.meas) q.meas) : (InformationTheory.klDiv q.meas γ.meas).toReal =
      negEntropy q.meas - ∫ x, gaussLog b S x ∂q.meas := by
  rw [InformationTheory.toReal_klDiv_of_measure_eq (hq.trans (absolutelyContinuous_gaussian hS hγ)) (by simp),
    integral_congr_ae (llr_gaussian hS hγ hq), integral_sub hL (integrable_gaussLog b S q), negEntropy_eq hq]

/-- **(ent-flow)** (line 4362): along a flow whose initial law has finite relative entropy to a nondegenerate Gaussian
law, the logarithm of the density changes along the characteristics `Φ_t` by the integrated divergence, the entropy
stays finite, and `H(q_T) - H(q_0) = -∫₀ᵀ ∫ div V_t dq_t dt`. -/
theorem entropy_flow {ε : ℝ → Coeff} (hε : Continuous ε) {p : PTwo (E d)} (hp : HasGaussianMoment p.meas)
    {q : ℝ → PTwo (E d)} (hq : IsFlow ε p q) (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S)
    (hKL : InformationTheory.klDiv (q 0).meas γ.meas ≠ ⊤) {Φ : ℝ → E d → E d} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t ≥ 0, ∀ x, HasDerivWithinAt (fun s => Φ s x) (velocity (ε t) (q t) p (Φ t x)) (Ici 0) t)
    {T : ℝ} (hT : 0 ≤ T) :
    (∀ᵐ x ∂(q 0).meas, logDensity (q T).meas (Φ T x) = logDensity (q 0).meas x -
      ∫ t in (0 : ℝ)..T, divergence (velocity (ε t) (q t) p) (Φ t x)) ∧
    (Integrable (logDensity (q 0).meas) (q 0).meas ∧ Integrable (logDensity (q T).meas) (q T).meas) ∧
    InformationTheory.klDiv (q T).meas γ.meas ≠ ⊤ ∧
    IntervalIntegrable (fun t => ∫ x, divergence (velocity (ε t) (q t) p) x ∂(q t).meas) volume 0 T ∧
    negEntropy (q T).meas - negEntropy (q 0).meas =
      -∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity (ε t) (q t) p) x ∂(q t).meas := by
  obtain ⟨h0, hL⟩ := (klDiv_gaussian_ne_top_iff hS hγ).1 hKL
  obtain ⟨h1, h2, h3, h4⟩ := hq.entropy hε hp h0 hL hΦ0 hΦ hT
  exact ⟨h1, ⟨hL, h2⟩, (klDiv_gaussian_ne_top_iff hS hγ).2 ⟨hq.absolutelyContinuous hε hp h0 hT, h2⟩, h3, h4⟩

end SGF
