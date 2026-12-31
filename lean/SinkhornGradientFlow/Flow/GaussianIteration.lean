module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Flow.GaussStds

/-! # The iteration for a Gaussian target, Remark `sc:gauss-iteration` of the manuscript (line 8532) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem gaussian_target_iteration (ε : Coeff) {b : ℝ≥0} (hb : 0 < b) {γ p : PTwo ℝ}
    (hγ : γ.meas = gaussianReal 0 1) (hp : p.meas = gaussianReal 0 (b ^ 2)) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    let c (w : ℝ) : ℝ := (√(ε.1 ^ 2 + 4 * w ^ 2) - ε.1) / 2
    ∃ s : ℕ → ℝ≥0, s 0 = 1 ∧ (∀ k, 0 < s k) ∧
      (∀ k, (iterate ε p (fun _ => h) γ k).meas = gaussianReal 0 (s k ^ 2)) ∧
      (∀ k, (s (k + 1) : ℝ) = s k + h / s k * (c (s k * b) - c (s k ^ 2))) ∧
      (Monotone s ∨ Antitone s) ∧ (∀ k, dist (iterate ε p (fun _ => h) γ k) p = |(s k : ℝ) - b|) ∧
      Tendsto (iterate ε p (fun _ => h) γ) atTop (𝓝 p) := by
  intro c
  have hb' : (0 : ℝ) < b := hb
  have hpos : ∀ k, 0 < gaussStds ε b h k := gaussStds_pos hb' hh hh1
  have hp' : p.meas = gaussianReal 0 ((b : ℝ) ^ 2).toNNReal := by rw [hp, ← NNReal.coe_pow, Real.toNNReal_coe]
  have hit : ∀ k, (iterate ε p (fun _ => h) γ k).meas = gaussianReal 0 (gaussStds ε b h k ^ 2).toNNReal := fun k => by
    induction k with
    | zero => change γ.meas = _; rw [hγ]; simp [gaussStds]
    | succ k ih => exact step_gaussian (hpos k) hb' ih hp'
  have hd : ∀ k, dist (iterate ε p (fun _ => h) γ k) p = |gaussStds ε b h k - b| := fun k => dist_gaussian (hpos k).le hb'.le (hit k) hp'
  have hs : ∀ k, ((gaussStds ε b h k).toNNReal : ℝ) = gaussStds ε b h k := fun k => Real.coe_toNNReal _ (hpos k).le
  refine ⟨fun k => (gaussStds ε b h k).toNNReal, by simp [gaussStds], fun k => Real.toNNReal_pos.2 (hpos k), fun k => ?_, fun k => ?_, ?_, fun k => ?_, ?_⟩
  · rw [hit, Real.toNNReal_pow (hpos k).le]
  · beta_reduce
    rw [hs, hs]; rfl
  · rcases gaussStds_monotone (ε := ε) hb' hh hh1 with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact .inl fun i j hij => Real.toNNReal_le_toNNReal (h1 hij)
    · exact .inr fun i j hij => Real.toNNReal_le_toNNReal (h1 hij)
  · beta_reduce; rw [hs, hd]
  · refine tendsto_iff_dist_tendsto_zero.2 ?_
    simp_rw [hd]
    have := ((tendsto_gaussStds (ε := ε) hb' hh hh1).sub_const (b : ℝ)).abs
    simpa using this

end SGF
