module
public import SinkhornGradientFlow.Admissible.Close
public import SinkhornGradientFlow.Admissible.Rescale

/-! # The laws at all times and the chain of intervals

Manuscript, Appendix B, lines 12152–12258 and 14160–14330: the definitions for the estimates of the quantiles in Subsection `sc:twoquant`.
`Data` are the two cases (population and samples), `barX` is `X̄_j`, `Chain` are the intervals of (sc:repeated). No claim is proved here. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the laws at the times `j` for a constant step -/
def orbit (ν q₀ : PTwo ℝ) (h : ℝ) (j : ℕ) : PTwo ℝ := iterate unitCoeff ν (fun _ => h) q₀ j

/-- the two cases of l. 12152, for `1/2 ≤ h ≤ 1`: the population, started from the rescaled Gaussian law `Γ`; the particles on the event (sc:approxC),
(sc:sample-tolerance). `CloseCross` contains the Gaussian moments of the iterates. The quantile bound is for both one-sided quantiles, on the ranks
`[τ^5, 1 - τ^5]`: in this form it is preserved by reflection, see `data_neg`, and it follows from (sc:sample-tolerance), see `data_of_tolerance` -/
structure Data (S : RankData) (a₀ C₀ : ℝ) (Γ q₀ ν : PTwo ℝ) (h : ℝ) : Prop where
  gauss : Γ.meas = (gaussianReal 0 1).map fun x => x / S.τ
  step : h ∈ Icc (1 / 2 : ℝ) 1
  laws : (q₀ = Γ ∧ ν = S.P) ∨ (HasGaussianMoment ν.meas ∧ (∀ j, CloseCross S a₀ C₀ (orbit ν q₀ h j) ν) ∧
    wassersteinEDist 4 q₀.meas Γ.meas + wassersteinEDist 4 ν.meas S.P.meas ≤ ENNReal.ofReal (Real.exp (-(1 / S.τ ^ 40))) ∧
    ∀ s ∈ Icc (S.τ ^ 5) (1 - S.τ ^ 5), |q₀.meas.quantile s - Γ.meas.quantile s| ≤ Real.exp (-(1 / S.τ ^ 40)) ∧
      |q₀.meas.upperQuantile s - Γ.meas.quantile s| ≤ Real.exp (-(1 / S.τ ^ 40)))

/-- `X̄_j(s) = λ_j X_G(s) + (1 - λ_j) Y(s)`, `λ_j = (1-h)^j`, l. 14214–14217 -/
def barX (S : RankData) (Γ : PTwo ℝ) (h : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  (1 - h) ^ j * Γ.meas.quantile s + (1 - (1 - h) ^ j) * S.P.meas.quantile s

/-- the upper average `(1-s)⁻¹ ∫_s^1 f`, l. 14224 -/
def upAvg (f : ℝ → ℝ) (s : ℝ) : ℝ := (1 - s)⁻¹ * ∫ t in s..1, f t

/-- the intervals `I_j = [a_j, b_j]` and ranks `(u_j, v_j)` of (sc:repeated) for `k - J ≤ j ≤ k+1`, in a form that is preserved by reflection, l. 14664–14691.
`m`, `L` are the scales, `cs` is `c_*`, `ss` is `s_*`. The field `near` is (sc:nearunit) -/
structure Chain (S : RankData) (A c₀ : ℝ) (Q : ℕ → PTwo ℝ) (ν : PTwo ℝ) (h : ℝ) (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ) : Prop where
  steps : (1 / 2 : ℝ) ^ J ≤ L ^ (-10 : ℤ) ∧ (J : ℝ) ≤ 20 * Real.logb 2 L
  mem : ∀ j ≤ k + 1, k ≤ j + J → 0 ≤ uj j ∧ vj j ≤ 1
  scales : ∀ j ≤ k + 1, k ≤ j + J → ∀ t, t = uj j ∨ t = vj j → A⁻¹ * m ≤ S.mu t ∧ S.mu t ≤ A * m ∧ A⁻¹ * L ≤ S.L t ∧ S.L t ≤ A * L
  near : ∀ j ≤ k + 1, k ≤ j + J → |S.F (uj j) - vj j| + |S.Fm (vj j) - uj j| ≤ A * m * L ^ (-60 : ℤ)
  mean : ∀ j ≤ k + 1, k ≤ j + J → |rankMean S.P.meas (uj j) (vj j) - cs| ≤ A * L ^ (-20 : ℤ)
  stay : ∀ i ≤ k + 1, k ≤ i + J → ∀ j ≤ k + 1, k ≤ j + J → |uj i - uj j| + |vj i - vj j| ≤ A * m * Real.exp (-(c₀ * L ^ 2))
  mid : ∀ j ≤ k + 1, k ≤ j + J → uj j + A⁻¹ * m ≤ ss ∧ ss ≤ vj j - A⁻¹ * m
  le : ∀ j ≤ k + 1, k ≤ j + J → aj j ≤ bj j
  ranks : ∀ j ≤ k + 1, k ≤ j + J → (Q j).meas.real (Iio (aj j)) ≤ uj j ∧ vj j ≤ (Q j).meas.real (Iic (bj j))
  image : ∀ j ≤ k, k ≤ j + J → mapT (Q j) ν h '' Icc (aj j) (bj j) = Icc (aj (j + 1)) (bj (j + 1))
  width : ∀ j ≤ k, k ≤ j + J → bj j - aj j ≤ A * L ^ (-3 : ℤ)
  last : bj (k + 1) - aj (k + 1) ≤ A * L⁻¹

end RankData
end SGF
