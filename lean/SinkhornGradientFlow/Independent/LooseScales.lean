module
public import SinkhornGradientFlow.Independent.LooseCoordinate
import SinkhornGradientFlow.Independent.UniformLimits
import SinkhornGradientFlow.Quantizer.Balanced
import TauCeti.Probability.Quantile.Map

/-! # N300: quantiles between the first and the last cut (manuscript, l. 13545–13551)

The cuts `s₁`, `s_{n-1}` converge to points of `(0,1)`, where the quantiles converge uniformly. The scales are functions of
`U(τ Y)`: `L = K e^{U(τY)/3}` and `μ = τ K e^{-2U(τY)/3}` -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText
open SGF.RankData

/-- the quantiles converge uniformly on compact subintervals of `(0,1)` -/
theorem Conv.tendstoUniformlyOn_quantile {U : ℕ → ℝ → ℝ} {p : ℕ → PTwo ℝ} {U₀ : ℝ → ℝ} {p₀ : PTwo ℝ} (h : Conv U p U₀ p₀) {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    TendstoUniformlyOn (fun i => (p i).meas.quantile) p₀.meas.quantile atTop (Icc α β) ∧ ContinuousOn p₀.meas.quantile (Icc α β) := by
  have mono {q : PTwo ℝ} {V : ℝ → ℝ} (hq : IsLoose V q) : MonotoneOn q.meas.quantile (Icc α β) := fun s hs t ht hst => by
    rw [← EReal.coe_le_coe_iff, ← hq.potential.strictMono_rankOf.le_iff_le, hq.potential.rankOf_quantile (hα.trans_le hs.1) (hs.2.trans_lt hβ),
      hq.potential.rankOf_quantile (hα.trans_le ht.1) (ht.2.trans_lt hβ)]
    exact hst
  have pt {s : ℝ} (hs : s ∈ Icc α β) : Tendsto (fun i => (p i).meas.quantile s) atTop (𝓝 (p₀.meas.quantile s)) := by
    refine EReal.isEmbedding_coe.tendsto_nhds_iff.2 (h.tendsto_of_rankOf ?_)
    have e {q : PTwo ℝ} {V : ℝ → ℝ} (hq : IsLoose V q) := hq.potential.rankOf_quantile (hα.trans_le hs.1) (hs.2.trans_lt hβ)
    rw [e h.limit]
    exact tendsto_const_nhds.congr fun i => (e (h.loose i)).symm
  have cont : ContinuousOn p₀.meas.quantile (Icc α β) := by
    intro s hs
    refine EReal.isEmbedding_coe.tendsto_nhds_iff.2 ((tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_)
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (g.map fun t => (p₀.meas.quantile t : EReal)) (by simp)
    have hy' : Tendsto (fun t => (p₀.meas.quantile t : EReal)) g (𝓝 y) := hy
    have hp := h.limit.potential
    have e {t : ℝ} (ht : t ∈ Icc α β) := hp.rankOf_quantile (hα.trans_le ht.1) (ht.2.trans_lt hβ)
    have k1 : Tendsto (fun t : ℝ => t) g (𝓝 (rankOf p₀.meas y)) := by
      refine ((hp.continuous_rankOf.tendsto y).comp hy').congr' ?_
      filter_upwards [hg eventually_mem_nhdsWithin] with t ht using e ht
    have k2 := tendsto_nhds_unique k1 (tendsto_id.mono_left (hg.trans nhdsWithin_le_nhds))
    rw [← e hs] at k2
    rwa [hp.strictMono_rankOf.injective k2] at hy'
  rcases lt_or_ge β α with hab | hab
  · rw [Icc_eq_empty (not_le.2 hab)]; exact ⟨tendstoUniformlyOn_empty, continuousOn_empty _⟩
  refine ⟨tendstoUniformlyOn_of_monotoneOn (.of_forall fun i => mono (h.loose i)) cont (fun x y hx hxy hy => ?_) (pt ⟨le_rfl, hab⟩) (pt ⟨hab, le_rfl⟩), cont⟩
  exact ⟨(x + y) / 2, ⟨by linarith, by linarith⟩, pt ⟨by linarith, by linarith⟩⟩

theorem quantile_rescaled {τ : ℝ} (hτ : 0 < τ) {p P : PTwo ℝ} (h : IsRescaled τ p P) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    P.meas.quantile s = p.meas.quantile s / τ := by
  rw [show P.meas = _ from h]
  exact Measure.quantile_map_of_monotone (g := fun x => x / τ) (fun x y h => by simp only; gcongr) (by fun_prop) h0 h1

/-- the scales as functions of `U(τ Y)` -/
theorem scales_eq {S : RankData} (hU : IsLoose S.U S.p) (hτ : 0 < S.τ) (s : ℝ) :
    let v := S.U (S.τ * S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))))
    S.L s = S.K * Real.exp (v / 3) ∧ S.mu s = S.τ * S.K * Real.exp (-(2 * v / 3)) := by
  intro v
  have e1 : S.density s = S.τ * Real.exp (-v) := by rw [RankData.density, lineDensity, hU.mass, div_one]
  have e2 : S.L s = S.K * Real.exp (v / 3) := by
    rw [RankData.L, e1, mul_div_cancel_left₀ _ hτ.ne', ← Real.exp_mul]; congr 2; ring
  refine ⟨e2, ?_⟩
  rw [RankData.mu, e1, e2, show -(2 * v / 3) = -v + v / 3 by ring, Real.exp_add]; ring

end SGF.LimitText
