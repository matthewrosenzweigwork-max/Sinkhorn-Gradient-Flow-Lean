module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Strict.StrictTransfer
import SinkhornGradientFlow.Strict.Groups
import SinkhornGradientFlow.Strict.EntropyGrowth
import SinkhornGradientFlow.Strict.UnboundedSupport
import SinkhornGradientFlow.Strict.BoundedRatio

/-! # Corollary 5.3, compression onto finitely many points; manuscript l. 5982–5998 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem compression [Nontrivial V] (ε : Coeff) {m L : ℝ} (hm : 0 < m) (hmL : m < L) {ps : PTwo V}
    (hps : ps ∈ targetClass ⊤ m L) {n : ℕ} {z : Fin n → V} {a : Weights n} {κ : ℝ}
    (hs : IsStrictEquilibrium ε ps z a.1 (discrete a z) κ)
    {𝒰' : Set (PTwo V)} {G' : Set (ProbabilityMeasure V)} (hU' : IsOpen 𝒰') (hpU : ps ∈ 𝒰')
    (hG' : IsOpen G') (hsG : (discrete a z : ProbabilityMeasure V) ∈ G') :
    (∃ 𝒰 ⊆ 𝒰', ∃ G ⊆ G', IsOpen 𝒰 ∧ ps ∈ 𝒰 ∧ IsOpen G ∧ (discrete a z : ProbabilityMeasure V) ∈ G ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ 𝒰 ∩ targetClass ⊤ m L, ∀ q, IsFlow (fun _ => ε) p q →
        (q 0 : ProbabilityMeasure V) ∈ G →
        (∀ t ≥ 0, ENNReal.ofReal (c * t - C) ≤ InformationTheory.klDiv (q t).meas p.meas) ∧
        Tendsto (fun t => ⨆ A : {A : Set V // MeasurableSet A}, |(q t).meas.real A.1 - p.meas.real A.1|)
          atTop (𝓝 1)) ∧
      ∃ q₀ : PTwo V, (q₀ : ProbabilityMeasure V) ∈ G ∧
        (∃ (ρ : V → ℝ) (b B : ℝ), 0 < b ∧ Measurable ρ ∧ (∀ x, b ≤ ρ x ∧ ρ x ≤ B) ∧
          q₀.meas = ps.meas.withDensity fun x => ENNReal.ofReal (ρ x)) ∧
        (HasAnalyticDensity ps.meas → HasAnalyticDensity q₀.meas)) ∧
    ∀ p ∈ targetClass ⊤ m L, ∀ q, IsFlow (fun _ => ε) p q →
      (∀ R : ℝ, 0 < (q 0).meas (Metric.closedBall 0 R)ᶜ) → ¬ Tendsto q atTop (𝓝 (discrete a z)) := by
  have hL : 0 < L := hm.trans hmL
  have hpl := isStronglyLogConcave_of_mem hps
  refine ⟨?_, fun p hp q hq h0 => ?_⟩
  · have hz : ps.meas (range z) = 0 :=
      le_antisymm ((meas_le_volume_of_mem hm hL hps _).trans (by rw [(finite_range z).measure_zero, mul_zero])) bot_le
    have hF : 0 < forceBound ε ps a z := hs.forceBound_pos
    obtain ⟨𝒰, G, δ, φ, c, C, hU, hpsU, hG, hsG0, hδ, -, hφ, hc, hC, -, -, hflow, -, -⟩ :=
      strict_transfer ε hs hz (hs' := 1 / forceBound ε ps a z) (by positivity) (div_lt_div_of_pos_right one_lt_two hF) hps
        (exists_uniform_gaussianMoment hm ps L) (η := 1 / 4) (by norm_num) (by norm_num)
    obtain ⟨c', C', hc', hC', hent⟩ := exists_entropy_growth (V := V) hm hL n (η := 1 / 4) (by norm_num) hc hC
    refine ⟨𝒰' ∩ 𝒰, inter_subset_left, G' ∩ G, inter_subset_left, hU'.inter hU, ⟨hpU, hpsU⟩, hG'.inter hG, ⟨hsG, hsG0⟩, ?_,
      exists_bounded_ratio hm hL hps a z (hG'.inter hG) ⟨hsG, hsG0⟩⟩
    refine ⟨c', C', hc', hC', fun p hp q hq h0 => ?_⟩
    have h1 := hflow (q 0) h0.2 p ⟨hp.1.2, hp.2⟩ m L hm hmL hp.2 ε (by rw [sub_self, abs_zero]; exact hδ) q hq rfl
    refine ⟨fun t ht => ?_, hq.tendsto_totalVariation hm (isStronglyLogConcave_of_mem hp.2) hφ (a₀ := 1 - 1 / 4) (by norm_num)
      fun t ht => (h1 t ht).1⟩
    obtain ⟨x, hx⟩ := (h1 t ht).2
    exact hent p hp.2 (q t) t ht x hx
  · obtain ⟨Rs, hRs⟩ := (finite_range fun i => ‖z i‖).bddAbove
    refine hq.not_tendsto_of_unbounded hm (isStronglyLogConcave_of_mem hp) h0 (Rs := Rs) ?_
    have h1 := discrete_compl_eq_zero a (Metric.isClosed_closedBall (x := (0 : V)) (ε := Rs)).measurableSet
      fun i => mem_closedBall_zero_iff.2 (hRs ⟨i, rfl⟩)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with y hy
    simpa using hy

end SGF
