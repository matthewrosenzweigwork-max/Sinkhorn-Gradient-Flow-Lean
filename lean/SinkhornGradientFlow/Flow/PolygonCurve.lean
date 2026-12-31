module
public import SinkhornGradientFlow.Flow.EndHypotheses
public import SinkhornGradientFlow.Independent.EndSetup
public import SinkhornGradientFlow.Defs.Flow
import SinkhornGradientFlow.Flow.PolygonPath
import SinkhornGradientFlow.Flow.CharacteristicFlow
import SinkhornGradientFlow.Flow.Field
import SinkhornGradientFlow.Flow.Tracking
import SinkhornGradientFlow.Flow.FlowStage
import SinkhornGradientFlow.Flow.JointClass
import SinkhornGradientFlow.Flow.EndComparison
import SinkhornGradientFlow.Flow.LabelPlan
import SinkhornGradientFlow.Flow.Wellposed
import SinkhornGradientFlow.Flow.LabelProduct

/-! # Confinement of a polygon in `L²`, from the statement of Proposition C.11, l. 18663–18704 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
open SGF.Polygon

theorem eLpNorm_top_le_of_ae {V Ω : Type*} [NormedAddCommGroup V] [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → V} {c : ℝ} (hF : AEStronglyMeasurable F P)
    (h : ∀ᵐ w ∂P, ‖F w‖ ≤ c) : eLpNorm F ⊤ P ≤ ENNReal.ofReal c := by
  rw [eLpNorm_exponent_top hF]; exact eLpNormEssSup_le_of_ae_bound h

theorem ae_norm_lt_of_eLpNorm_top_lt {V Ω : Type*} [NormedAddCommGroup V] [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → V} {c : ℝ}
    (h : eLpNorm F ⊤ P < ENNReal.ofReal c) : ∀ᵐ w ∂P, ‖F w‖ < c := by
  filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := P)] with w hw
  have := hw.trans_lt (eLpNormEssSup_le_eLpNorm_top.trans_lt h)
  rw [← ofReal_norm] at this
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).1 this

variable {J e e' : ℕ} [NeZero J]

/-- the bounds of Proposition C.11 at one position -/
def Setup.Inside (D : Setup J e e') (t L : ℝ) (l : (Fin D.S.n × Fin D.S'.n) × ℝ) (z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) : Prop :=
  ‖blocks z - joinE (D.S.x l.1.1) (D.S'.x l.1.2)‖ < t ^ (17 / 4 : ℝ) ∧ |lastCoord z| < 2 * L

/-- **Proposition C.11 for polygons.** `A (j+1) = A j + h j • g j` in `L²`; if on each segment the increment `g j` is within `t^50` of the
velocity as long as the segment is inside, then all nodes stay inside -/
theorem confine_sequence_of (HC : SlowConfinementText) (D : Setup J e e') : ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (lab : Ω → (Fin D.S.n × Fin D.S'.n) × ℝ),
      HasLaw lab (labelMeasure D.B D.S D.S') P → ∀ (h : ℕ → ℝ) (A g : ℕ → Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P),
        (∀ j, 0 < h j) → (∀ j, A (j + 1) = A j + h j • g j) → (∃ M, ∀ᵐ w ∂P, ‖A 0 w‖ ≤ M) → (∀ j, ∃ M, ∀ᵐ w ∂P, ‖g j w‖ ≤ M) →
        (∀ᵐ w ∂P, ‖A 0 w - D.goal (cutL Λ t) (lab w)‖ ≤ t ^ 26 / 2) →
        (∀ j, ∀ s ∈ Icc 0 (h j), (∀ᵐ w ∂P, D.Inside t (cutL Λ t) (lab w) (A j w)) → (∀ᵐ w ∂P, D.Inside t (cutL Λ t) (lab w) (A j w + s • g j w)) →
          ∀ᵐ w ∂P, ‖g j w - velocity ε (lawOf (A j + s • g j)) (D.p t) (A j w + s • g j w)‖ ≤ t ^ 50) →
        ∀ k, ∀ᵐ w ∂P, D.Inside t (cutL Λ t) (lab w) (A k w) := by
  obtain ⟨Cc, H⟩ := HC (J := J) (e := e) (e' := e') D.pair D.delta_pos D.delta_le D.theta_pos D.time_pos D.c₀_pos D.block₁ D.block₂ D.flat₁ D.flat₂ D.c₁_pos D.target
  refine ⟨Cc, fun Λ hΛ => ?_⟩
  obtain ⟨t₀, t00, H⟩ := H Λ hΛ
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds D.time_pos), eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds t00)]
    with t h0 htt htt0 ε hε Ω _ P _ lab hlab h A g hh hA hA0 hg hinit herr k
  have h0 : 0 < t := h0
  have ht : t ∈ Ioo 0 D.t₁ := ⟨h0, htt⟩
  have hp : HasGaussianMoment (D.p t).meas := (D.isStronglyLogConcave ht).hasGaussianMoment (by norm_num)
  have mono := time_monotone hh
  have hk : time h k < time h (k + 1) := by rw [time_succ]; linarith [hh k]
  -- positions on a segment
  have ins : ∀ j ≤ k, ∀ u ∈ Icc (time h j) (time h (j + 1)), (eLpNorm (fun w => blocks (polyX h (A 0) g k u w) - joinE (D.S.x (lab w).1.1) (D.S'.x (lab w).1.2)) ⊤ P < ENNReal.ofReal (t ^ (17 / 4 : ℝ)) ∧
      eLpNorm (fun w => lastCoord (polyX h (A 0) g k u w)) ⊤ P < ENNReal.ofReal (2 * cutL Λ t)) →
      ∀ᵐ w ∂P, D.Inside t (cutL Λ t) (lab w) (A j w + (u - time h j) • g j w) := fun j hj u hu hin => by
    filter_upwards [polyX_seg hh hA hj hu, ae_norm_lt_of_eLpNorm_top_lt hin.1, ae_norm_lt_of_eLpNorm_top_lt hin.2] with w a1 a2 a3
    rw [← a1]; exact ⟨a2, a3⟩
  have node : ∀ j ≤ k, (eLpNorm (fun w => blocks (polyX h (A 0) g k (time h j) w) - joinE (D.S.x (lab w).1.1) (D.S'.x (lab w).1.2)) ⊤ P < ENNReal.ofReal (t ^ (17 / 4 : ℝ)) ∧
      eLpNorm (fun w => lastCoord (polyX h (A 0) g k (time h j) w)) ⊤ P < ENNReal.ofReal (2 * cutL Λ t)) → ∀ᵐ w ∂P, D.Inside t (cutL Λ t) (lab w) (A j w) := fun j hj hin => by
    filter_upwards [ins j hj _ ⟨le_rfl, mono (Nat.le_succ j)⟩ hin] with w a1
    rwa [sub_self, zero_smul, add_zero] at a1
  have key := H t (cutL Λ t) h0 htt0 htt rfl ε hε Ω P lab hlab (time h (k + 1)) (polyX h (A 0) g k) (polyErr ε (D.p t) h (A 0) g k) (fun u => lawOf (polyL h (A 0) g k u))
    measurable_polyX (measurable_polyErr hp) (fun u hu => ⟨by rw [lawOf_meas, Measure.map_congr (polyL_ae u)], ?_⟩) (ae_of_all _ fun w u hu => polyX_eq hh hu.1 w)
  · dsimp only at key
    refine node k le_rfl (key ?_ ?_ (time h k) ⟨time_nonneg' hh k, hk⟩)
    · have mb : Measurable (blocks : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → _) := by unfold blocks; fun_prop
      have ml : Measurable (lastCoord : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → ℝ) := by unfold lastCoord; fun_prop
      have mz : Measurable (polyX h (A 0) g k 0) := measurable_polyX.comp measurable_prodMk_left
      have mG : AEMeasurable (fun w => D.goal (cutL Λ t) (lab w)) P := (measurable_joint_labels D.S.x D.S'.x (cutL Λ t)).comp_aemeasurable hlab.aemeasurable
      have h1 : polyX h (A 0) g k 0 =ᵐ[P] A 0 := by
        have := polyX_node hh hA (g := g) (Nat.zero_le k)
        rwa [show time h 0 = 0 by simp [time]] at this
      have b1 : ∀ᵐ w ∂P, ‖polyX h (A 0) g k 0 w - D.goal (cutL Λ t) (lab w)‖ ≤ t ^ 26 / 2 := by
        filter_upwards [h1, hinit] with w a1 a2; rwa [a1]
      have e1 : eLpNorm (fun w => blocks (polyX h (A 0) g k 0 w) - joinE (D.S.x (lab w).1.1) (D.S'.x (lab w).1.2)) ⊤ P ≤ ENNReal.ofReal (t ^ 26 / 2) := by
        refine eLpNorm_top_le_of_ae ?_ (b1.mono fun w hw => (norm_blocks_le (polyX h (A 0) g k 0 w - D.goal (cutL Λ t) (lab w))).trans hw)
        exact ((mb.comp mz).aemeasurable.sub (mb.comp_aemeasurable mG)).aestronglyMeasurable
      have e2 : eLpNorm (fun w => lastCoord (polyX h (A 0) g k 0 w) - max (-cutL Λ t) (min (lab w).2 (cutL Λ t))) ⊤ P ≤ ENNReal.ofReal (t ^ 26 / 2) := by
        refine eLpNorm_top_le_of_ae ?_ (b1.mono fun w hw => (PiLp.norm_apply_le (polyX h (A 0) g k 0 w - D.goal (cutL Λ t) (lab w)) (Sum.inr ())).trans hw)
        exact ((ml.comp mz).aemeasurable.sub (ml.comp_aemeasurable mG)).aestronglyMeasurable
      refine (add_le_add e1 e2).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    · intro u hu hin
      obtain ⟨j, hj, hju⟩ := exists_mem_Ico (t := time h) (by simpa [time] using hu.1) hu.2
      have hju' : u ∈ Icc (time h j) (time h (j + 1)) := ⟨hju.1, hju.2.le⟩
      have i1 := node j hj (hin _ ⟨time_nonneg' hh j, hju.1⟩)
      have i2 := ins j hj u hju' (hin u ⟨hu.1, le_rfl⟩)
      have h1 := herr j (u - time h j) ⟨by linarith [hju.1], by have := hju.2; rw [time_succ] at this; linarith⟩ i1 i2
      refine eLpNorm_top_le_of_ae ((measurable_polyErr hp).comp measurable_prodMk_left).aestronglyMeasurable ?_
      filter_upwards [h1, polyX_seg hh hA hj hju'] with w a1 a2
      rwa [polyErr, polyStep_seg hh hj hju, polyL_seg hh hA hj hju', a2]
  · obtain ⟨M, M0, hM⟩ := poly_bounded (ε := ε) (k := k) hh hp hA0 hg u
    refine ⟨M.toNNReal, fun s hs => ⟨?_, ?_⟩⟩
    · exact eLpNorm_top_le_of_ae ((measurable_polyX.comp measurable_prodMk_left).aestronglyMeasurable) ((hM s hs).mono fun w hw => hw.1)
    · exact eLpNorm_top_le_of_ae (((measurable_polyErr hp).comp measurable_prodMk_left).aestronglyMeasurable) ((hM s hs).mono fun w hw => hw.2)

end SGF.EndText
