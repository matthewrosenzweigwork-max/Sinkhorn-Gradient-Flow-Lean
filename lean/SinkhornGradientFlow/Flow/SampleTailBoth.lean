module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Flow.SampleTail
import SinkhornGradientFlow.Empirical.SelfSystem
import SinkhornGradientFlow.Admissible.Reflect
import SinkhornGradientFlow.Scales.Orders

/-! # The largest and the least observation: both sides

Manuscript, lines 12303–12314 and 12346–12348, (sc:sample-tail): the statement for the largest observation is applied to the target and to the
reflected target. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

theorem iInf_eq_neg_iSup_neg {l : ℕ} (x : Fin l → ℝ) : ⨅ j, x j = -⨆ j, -x j := by
  rw [iSup, iInf, Real.sInf_def]
  congr 2; ext y; simp only [Set.mem_neg, mem_range]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, by rw [hj, neg_neg]⟩, fun ⟨j, hj⟩ => ⟨j, by rw [← hj, neg_neg]⟩⟩

theorem empirical_real_Iic_neg {l : ℕ} [NeZero l] (x : Fin l → ℝ) (z : ℝ) :
    (empirical x).meas.real (Iic (-z)) = (empirical fun j => -x j).meas.real (Ici z) := by
  have ind (μ : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) : μ.real s = ∫ t, s.indicator (fun _ => (1 : ℝ)) t ∂μ := by
    rw [integral_indicator hs]; simp
  rw [ind _ measurableSet_Iic, ind _ measurableSet_Ici, integral_empirical, integral_empirical]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : x j ∈ Iic (-z) ↔ -x j ∈ Ici z := by simp only [mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
  by_cases h : x j ∈ Iic (-z)
  · rw [indicator_of_mem h, indicator_of_mem (e.1 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (e.2 h')]

theorem sample_tail : ∃ c C z₀ : ℝ, 0 < c ∧ ∀ ξ₀ : ℝ, 0 < ξ₀ → ξ₀ ≤ 1 → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ δ > 0,
    ∃ n₀ : ℕ, ∀ (U : ℝ → ℝ) (p P : PTwo ℝ), IsRankTarget U p → IsRescaled τ p P →
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ζ : ℕ → Ω → ℝ),
        (∀ j, HasLaw (ζ j) p.meas Pr) → iIndepFun ζ Pr → ∀ (M : ℕ) [NeZero M], n₀ ≤ M →
          Pr {w | ¬ ((1 / τ ^ 30 ≤ ⨆ j : Fin M, ζ j w / τ) ∧
                (c * √(Real.log M) ≤ τ * ⨆ j : Fin M, ζ j w / τ) ∧ (τ * (⨆ j : Fin M, ζ j w / τ) ≤ C * √(Real.log M)) ∧
                (∀ z : ℝ, z₀ ≤ τ * z → z ≤ (1 - ξ₀) * ⨆ j : Fin M, ζ j w / τ →
                  P.meas.real (Ici z) / 2 ≤ (empirical fun j : Fin M => ζ j w / τ).meas.real (Ici z) ∧
                  (∫ t, max (t - z) 0 ∂(empirical fun j : Fin M => ζ j w / τ).meas) ≤ C * P.meas.real (Ici z) / τ) ∧
                ((⨅ j : Fin M, ζ j w / τ) ≤ -(1 / τ ^ 30)) ∧
                (c * √(Real.log M) ≤ -(τ * ⨅ j : Fin M, ζ j w / τ)) ∧ (-(τ * ⨅ j : Fin M, ζ j w / τ) ≤ C * √(Real.log M)) ∧
                ∀ z : ℝ, z₀ ≤ τ * z → (1 - ξ₀) * (⨅ j : Fin M, ζ j w / τ) ≤ -z →
                  P.meas.real (Iic (-z)) / 2 ≤ (empirical fun j : Fin M => ζ j w / τ).meas.real (Iic (-z)) ∧
                  (∫ t, max (-z - t) 0 ∂(empirical fun j : Fin M => ζ j w / τ).meas) ≤ C * P.meas.real (Iic (-z)) / τ)} ≤
            ENNReal.ofReal δ := by
  obtain ⟨c, C, z₀, hc, H⟩ := sample_tail_upper
  refine ⟨c, C, z₀, hc, fun ξ₀ h0 h1 τ hτ ht δ hδ => ?_⟩
  obtain ⟨n₀, H⟩ := H ξ₀ h0 h1 τ hτ ht (δ / 2) (by positivity)
  refine ⟨n₀, fun U p P h hP Ω _ Pr _ ζ hζ hi M _ hM => ?_⟩
  obtain ⟨p', hp', h'⟩ := h.exists_neg
  have hP' : IsRescaled τ p' (negLaw P) := by
    rw [IsRescaled, negLaw_meas, show P.meas = _ from hP, hp', Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x; simp only [Function.comp, neg_div]
  have l1 : ∀ j, HasLaw (fun w => ζ j w / τ) P.meas Pr := fun j => by
    have : HasLaw (fun x : ℝ => x / τ) P.meas p.meas := ⟨by fun_prop, hP.symm⟩
    exact this.comp (hζ j)
  have l2 : ∀ j, HasLaw (fun w => -(ζ j w / τ)) (negLaw P).meas Pr := fun j => by
    have : HasLaw (fun x : ℝ => -x) (negLaw P).meas P.meas := ⟨by fun_prop, (negLaw_meas P).symm⟩
    exact this.comp (l1 j)
  have i1 : iIndepFun (fun j w => ζ j w / τ) Pr := hi.comp (fun _ x => x / τ) fun _ => by fun_prop
  have i2 : iIndepFun (fun j w => -(ζ j w / τ)) Pr := hi.comp (fun _ x => -(x / τ)) fun _ => by fun_prop
  have a1 := H U p P h hP Ω Pr _ l1 i1 M hM
  have a2 := H _ p' (negLaw P) h' hP' Ω Pr _ l2 i2 M hM
  have hsum : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine le_trans (le_trans (measure_mono ?_) (measure_union_le _ _)) ((add_le_add a1 a2).trans hsum.le)
  intro w hw
  by_contra hcon
  simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hcon
  obtain ⟨⟨g1, g2, g3, g4⟩, g5, g6, g7, g8⟩ := hcon
  refine hw ⟨g1, g2, g3, g4, ?_, ?_, ?_, fun z hz hzS => ?_⟩
  · rw [iInf_eq_neg_iSup_neg]; linarith
  · rw [iInf_eq_neg_iSup_neg, mul_neg, neg_neg]; exact g6
  · rw [iInf_eq_neg_iSup_neg, mul_neg, neg_neg]; exact g7
  · rw [iInf_eq_neg_iSup_neg] at hzS
    obtain ⟨b1, b2⟩ := g8 z hz (by linarith)
    have e1 : (negLaw P).meas.real (Ici z) = P.meas.real (Iic (-z)) := by
      rw [negLaw_meas, map_measureReal_apply (by fun_prop) measurableSet_Ici]
      congr 1; ext x; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
    rw [e1] at b1 b2
    rw [empirical_real_Iic_neg]
    refine ⟨b1, le_trans (le_of_eq ?_) b2⟩
    rw [integral_empirical, integral_empirical]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring

end SGF.IterationText
