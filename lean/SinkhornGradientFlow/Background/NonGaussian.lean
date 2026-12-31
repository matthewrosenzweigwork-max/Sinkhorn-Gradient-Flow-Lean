module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Defs.Shared
import SinkhornGradientFlow.Flow.GaussianConvergence
import TauCeti.Probability.Distributions.Gaussian.Density

/-! # A law with a strict finite equilibrium is not Gaussian

Support for Proposition 5.5 (manuscript, Section 5.4, line 6680). At a stationary law of a Gaussian target the mean
divergence of the velocity is nonnegative, by (trace) and (s2:compare); at a strict equilibrium it is negative. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

theorem posDef_of_isGaussian {d : ℕ} {p : PTwo (E d)} (hG : IsGaussian p.meas) (hac : p.meas ≪ volume) :
    ∃ (m : E d) (S : Matrix (Fin d) (Fin d) ℝ), S.PosDef ∧ p.meas = multivariateGaussian m S := by
  have h1 := TauCeti.Probability.eq_multivariateGaussian_covMatrix p.meas
  refine ⟨_, _, ?_, h1⟩
  by_contra hS
  have h2 := TauCeti.Probability.mutuallySingular_multivariateGaussian_volume hS (∫ x, x ∂p.meas)
  rw [← h1] at h2
  exact IsProbabilityMeasure.ne_zero p.meas (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac h2)

/-- a law with a density and a strict finite equilibrium is not Gaussian -/
theorem HasStrictEquilibrium.not_isGaussian {d : ℕ} [NeZero d] {ε : Coeff} {p s : PTwo (E d)}
    (h : HasStrictEquilibrium ε p s) (hac : p.meas ≪ volume) : ¬ IsGaussian p.meas := fun hG => by
  obtain ⟨m, S, hS, hp⟩ := posDef_of_isGaussian hG hac
  obtain ⟨n, z, c, κ, hz⟩ := h
  obtain ⟨m₀, hm₀, hmp⟩ := exists_isStronglyLogConcave_gaussian hS hp
  have hgm := hmp.hasGaussianMoment hm₀
  have hae : ∀ {P : E d → Prop}, (∀ i, P (z i)) → ∀ᵐ x ∂s.meas, P x := fun {P} hP => by
    rw [hz.law, ae_finsetSum_measure_iff]
    intro i _
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]
    exact hP i
  have hst : IsStationary ε s p := (isStationary_iff ε hgm).2 (hae hz.zero)
  obtain ⟨β, hβ0, hβ⟩ := exists_isGreatest_spectrum hS
  obtain ⟨h1, h2⟩ := hst.sinkhornDiv_gaussian_le hS hp hβ
  have h3 : 0 ≤ totalVar p - totalVar s :=
    nonneg_of_mul_nonneg_right (h1.trans h2) (div_pos hβ0 ε.2)
  rw [← hst.integral_divergence_eq hgm] at h3
  have h4 : ∀ᵐ x ∂s.meas, divergence (velocity ε s p) x ≤ -κ * d := hae fun i => by
    rw [divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
    calc _ ≤ ∑ _j : Fin d, -κ * (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          have h5 := hz.strict i (EuclideanSpace.basisFun (Fin d) ℝ j)
          rw [OrthonormalBasis.norm_eq_one, one_pow, real_inner_comm] at h5
          exact h5
      _ = _ := by simp; ring
  have h5 : ∫ x, divergence (velocity ε s p) x ∂s.meas ≤ -κ * d := by
    have h6 := integral_mono_ae (integral_divergence_velocity ε s hgm).1 (integrable_const _) h4
    simpa using h6
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h7 := mul_pos hz.rate_pos hd
  have h8 := ε.2
  nlinarith
end SGF
