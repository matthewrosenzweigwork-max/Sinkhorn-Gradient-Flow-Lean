module
public import SinkhornGradientFlow.Defs.Shared
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import SinkhornGradientFlow.Flow.Lipschitz

/-! # The norm of a Lipschitz field under two laws, l. 9806–9813: `‖F‖_{L²(P)} ≤ ‖F‖_{L²(Q)} + K W₂(P, Q)` -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace SGF
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] {F : V → W} {K : ℝ≥0}

theorem memLp_of_lipschitz (hF : LipschitzWith K F) (P : PTwo V) : MemLp F 2 P.meas := by
  have h1 : MemLp (fun x : V => K * ‖x‖ + ‖F 0‖) 2 P.meas := (P.memLp_id.norm.const_mul (K : ℝ)).add (memLp_const _)
  refine h1.mono' hF.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have := hF.dist_le_mul x 0
  rw [dist_eq_norm, dist_zero_right] at this
  have := norm_sub_norm_le (F x) (F 0)
  linarith

theorem eLpNorm_le_add_dist (hF : LipschitzWith K F) (P Q : PTwo V) :
    (eLpNorm F 2 P.meas).toReal ≤ (eLpNorm F 2 Q.meas).toReal + K * dist P Q := by
  obtain ⟨π, hπ, h1⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist (p := 2) (by norm_num) (by norm_num) P.meas Q.meas
    ⟨_, isCoupling_prod P.meas Q.meas⟩
  have mP := (memLp_of_lipschitz hF P).comp_measurePreserving hπ.measurePreserving_fst
  have mQ := (memLp_of_lipschitz hF Q).comp_measurePreserving hπ.measurePreserving_snd
  have e1 : eLpNorm (F ∘ Prod.fst) 2 π = eLpNorm F 2 P.meas :=
    eLpNorm_comp_measurePreserving (memLp_of_lipschitz hF P).aestronglyMeasurable hπ.measurePreserving_fst
  have e2 : eLpNorm (F ∘ Prod.snd) 2 π = eLpNorm F 2 Q.meas :=
    eLpNorm_comp_measurePreserving (memLp_of_lipschitz hF Q).aestronglyMeasurable hπ.measurePreserving_snd
  have h2 : eLpNorm (F ∘ Prod.fst - F ∘ Prod.snd) 2 π ≤ K * wassersteinEDist 2 P.meas Q.meas := by
    rw [← h1]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (g := fun z : V × V => edist z.1 z.2) (c := K) (mP.sub mQ).aestronglyMeasurable (ae_of_all _ fun z => ?_) 2).trans_eq ?_
    · rw [eNorm_eq_self]
      simp only [Pi.sub_apply, Function.comp_apply]
      rw [← eDist_eq_eNorm_sub]
      exact hF z.1 z.2
    · rw [ENNReal.smul_def, smul_eq_mul]
  have h3 : eLpNorm F 2 P.meas ≤ eLpNorm F 2 Q.meas + K * wassersteinEDist 2 P.meas Q.meas := by
    rw [← e1, ← e2]
    calc _ = eLpNorm (F ∘ Prod.snd + (F ∘ Prod.fst - F ∘ Prod.snd)) 2 π := by rw [add_sub_cancel]
      _ ≤ _ := (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl h2)
  have h4 : wassersteinEDist 2 P.meas Q.meas ≠ ⊤ := WassersteinSpace.wassersteinEDist_ne_top measurable_edist P Q
  have h5 : eLpNorm F 2 Q.meas ≠ ⊤ := (memLp_of_lipschitz hF Q).eLpNorm_ne_top
  have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h5, ENNReal.mul_ne_top ENNReal.coe_ne_top h4⟩) h3
  rwa [ENNReal.toReal_add h5 (ENNReal.mul_ne_top ENNReal.coe_ne_top h4), ENNReal.toReal_mul, ENNReal.coe_toReal, ← WassersteinSpace.dist_def] at h6

/-- the same with square roots of integrals -/
theorem sqrt_integral_norm_sq_le (hF : LipschitzWith K F) (P Q : PTwo V) :
    √(∫ x, ‖F x‖ ^ 2 ∂P.meas) ≤ √(∫ x, ‖F x‖ ^ 2 ∂Q.meas) + K * dist P Q := by
  have e (P : PTwo V) : (eLpNorm F 2 P.meas).toReal = √(∫ x, ‖F x‖ ^ 2 ∂P.meas) := by
    rw [(memLp_of_lipschitz hF P).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    norm_num
  have := eLpNorm_le_add_dist hF P Q
  rwa [e, e] at this

end SGF
