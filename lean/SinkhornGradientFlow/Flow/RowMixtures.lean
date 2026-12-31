module
public import SinkhornGradientFlow.Flow.HeatPlans
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-! # Mixtures of transition probabilities, (sh:mix), l. 9585–9590 -/

public section
open MeasureTheory ProbabilityTheory InformationTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
variable {d : ℕ}

/-- clipping of every coordinate to `[-R, R]` -/
def clip (R : ℝ) (x : E d) : E d := WithLp.toLp 2 fun i => max (-R) (min R (x i))

theorem lipschitzWith_clip (R : ℝ) : LipschitzWith 1 (clip (d := d) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ dist_nonneg ?_ 2
  have h : LipschitzWith 1 fun t : ℝ => max (-R) (min R t) := (LipschitzWith.id.const_min R).const_max (-R)
  simpa [clip] using h.dist_le_mul (x i) (y i)

theorem clip_mem (R : ℝ) (hR : 0 ≤ R) (x : E d) : ‖clip R x‖ ≤ √(d * R ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖clip R x i‖ ^ 2 ≤ ∑ _i : Fin d, R ^ 2 := Finset.sum_le_sum fun i _ => by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simp only [clip, Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    _ = d * R ^ 2 := by simp

theorem clip_eventually (x : E d) : ∀ᶠ n : ℕ in atTop, clip (n : ℝ) x = x := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  ext i
  have h1 : |x i| ≤ n := (PiLp.norm_apply_le x i).trans (hN.trans (by exact_mod_cast hn))
  rw [abs_le] at h1
  simp only [clip]
  rw [min_eq_right h1.2, max_eq_right h1.1]

theorem tendsto_map_clip (μ : ProbabilityMeasure (E d)) :
    Tendsto (β := ProbabilityMeasure (E d)) (fun n : ℕ => ⟨μ.toMeasure.map (clip (n : ℝ)),
      (Measure.isProbabilityMeasure_map_iff (lipschitzWith_clip _).continuous.aemeasurable).2 inferInstance⟩) atTop (𝓝 μ) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  have e (n : ℕ) : ∫ x, f x ∂μ.toMeasure.map (clip (n : ℝ)) = ∫ x, f (clip (n : ℝ) x) ∂μ.toMeasure :=
    integral_map (lipschitzWith_clip _).continuous.aemeasurable f.continuous.aestronglyMeasurable
  change Tendsto (fun n : ℕ => ∫ x, f x ∂μ.toMeasure.map (clip (n : ℝ))) atTop _
  simp only [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => (f.continuous.comp (lipschitzWith_clip _).continuous).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => f.norm_coe_le_norm _) (ae_of_all _ fun x => ?_)
  exact tendsto_const_nhds.congr' ((clip_eventually x).mono fun n hn => (congrArg f hn).symm)

/-- **(sh:mix)**, l. 9585–9590: the squared Wasserstein distance of two mixtures is at most the mixture of the squared distances -/
theorem mixture_convexity {X : Type} [MeasurableSpace X] (q : Measure X) [IsProbabilityMeasure q] (κ η : Kernel X (E d)) [IsMarkovKernel κ] [IsMarkovKernel η] :
    wassersteinEDist 2 (κ ∘ₘ q) (η ∘ₘ q) ^ 2 ≤ ∫⁻ x, wassersteinEDist 2 (κ x) (η x) ^ 2 ∂q := by
  have hW : Measurable fun z : X × X => wassersteinEDist 2 (κ z.1) (η z.2) := by
    have h1 : Measurable fun z : X × X => ((⟨κ z.1, inferInstance⟩, ⟨η z.2, inferInstance⟩) : ProbabilityMeasure (E d) × ProbabilityMeasure (E d)) :=
      (κ.measurable.comp measurable_fst).subtype_mk.prodMk (η.measurable.comp measurable_snd).subtype_mk
    exact (measurable_wassersteinEDist 2).comp h1
  -- the clipped transition probabilities
  have key (n : ℕ) : wassersteinEDist 2 ((κ ∘ₘ q).map (clip (n : ℝ))) ((η ∘ₘ q).map (clip (n : ℝ))) ^ 2 ≤ ∫⁻ x, wassersteinEDist 2 (κ x) (η x) ^ 2 ∂q := by
    have mc : Measurable (clip (d := d) (n : ℝ)) := (lipschitzWith_clip _).continuous.measurable
    have e (κ : Kernel X (E d)) : (κ ∘ₘ q).map (clip (n : ℝ)) = (κ.map (clip (n : ℝ))) ∘ₘ q := by rw [Measure.map_comp _ _ mc]
    have : IsMarkovKernel (κ.map (clip (n : ℝ))) := Kernel.IsMarkovKernel.map _ mc
    have : IsMarkovKernel (η.map (clip (n : ℝ))) := Kernel.IsMarkovKernel.map _ mc
    have hm (κ : Kernel X (E d)) [IsMarkovKernel κ] : HasFiniteMoment 2 ((κ.map (clip (n : ℝ))) ∘ₘ q) := by
      rw [← e κ]
      refine hasFiniteMoment_of_ae_mem_of_isBounded 0 (s := Metric.closedBall 0 √(d * (n : ℝ) ^ 2)) Metric.isBounded_closedBall ?_
      refine (ae_map_iff mc.aemeasurable (p := fun y => y ∈ Metric.closedBall 0 √(d * (n : ℝ) ^ 2)) Metric.isClosed_closedBall.measurableSet).2 ?_
      exact ae_of_all _ fun x => mem_closedBall_zero_iff.2 (clip_mem _ (Nat.cast_nonneg n) x)
    rw [e κ, e η]
    have h1 := wassersteinEDist_comp_le_eLpNorm (p := 2) (by norm_num) (by norm_num) (hm κ) (hm η) (Measure.isCoupling_diagonalCoupling q)
      (g := fun z => wassersteinEDist 2 (κ z.1) (η z.2)) (ae_of_all _ fun z => by
        rw [Kernel.map_apply _ mc, Kernel.map_apply _ mc]
        exact ((wassersteinEDist_map_le_mul_of_ne_zero (K := 1) measurable_edist mc (lipschitzWith_clip (n : ℝ)) one_ne_zero _ _).trans_eq (by simp)))
    refine (pow_le_pow_left h1 2).trans_eq ?_
    rw [eLpNorm_two_sq_eq_lintegral_sq hW.aemeasurable, ← (Measure.measurePreserving_diagonal q).lintegral_comp (hW.pow_const 2)]
  have h2 := wassersteinEDist_le_liminf (tendsto_map_clip ⟨κ ∘ₘ q, inferInstance⟩) (tendsto_map_clip ⟨η ∘ₘ q, inferInstance⟩) 2
  set I := ∫⁻ x, wassersteinEDist 2 (κ x) (η x) ^ 2 ∂q
  have h3 (n : ℕ) : wassersteinEDist 2 ((κ ∘ₘ q).map (clip (n : ℝ))) ((η ∘ₘ q).map (clip (n : ℝ))) ≤ I ^ (1 / 2 : ℝ) := by
    have := ENNReal.rpow_le_rpow (key n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at this
  have h4 : wassersteinEDist 2 (κ ∘ₘ q) (η ∘ₘ q) ≤ I ^ (1 / 2 : ℝ) := h2.trans (liminf_le_of_frequently_le' (.of_forall h3))
  refine (pow_le_pow_left h4 2).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- the rows of a joint law with a density with respect to `q(dx) η(x, dy)` -/
theorem ae_condKernel_eq_withDensity {q : Measure (E d)} [IsProbabilityMeasure q] {μ : Measure (E d × E d)} [IsProbabilityMeasure μ] {η : Kernel (E d) (E d)} [IsMarkovKernel η]
    (hμ : μ.fst = q) {f : E d → E d → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) (hd : μ = (q ⊗ₘ η).withDensity (Function.uncurry f)) :
    ∀ᵐ x ∂q, μ.condKernel x = (η x).withDensity (f x) := by
  have h1 : ∀ᵐ x ∂q, ∫⁻ y, f x y ∂η x = 1 := by
    have hm1 : Measurable fun x => ∫⁻ y, f x y ∂η x := hf.lintegral_kernel_prod_right
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm1 measurable_const fun s hs _ => ?_
    rw [setLIntegral_one]
    conv_rhs => rw [← hμ, Measure.fst_apply hs, hd, withDensity_apply _ (measurable_fst hs)]
    rw [show (Prod.fst ⁻¹' s : Set (E d × E d)) = s ×ˢ univ by ext; simp, Measure.setLIntegral_compProd hf hs MeasurableSet.univ]
    simp only [setLIntegral_univ, Function.uncurry]
  set S : Set (E d) := {x | ∫⁻ y, f x y ∂η x = 1}
  have hS : MeasurableSet S := hf.lintegral_kernel_prod_right (measurableSet_singleton 1)
  classical
  let κ : Kernel (E d) (E d) := Kernel.piecewise hS (η.withDensity f) η
  have hκ1 : ∀ x ∈ S, κ x = (η x).withDensity (f x) := fun x hx => by
    simp only [κ, Kernel.piecewise_apply, ite_eq_left hx, Kernel.withDensity_apply _ hf]
  have hκ : IsMarkovKernel κ := ⟨fun x => by
    by_cases hx : x ∈ S
    · rw [hκ1 x hx]; exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hx⟩
    · simp only [κ, Kernel.piecewise_apply, ite_eq_right hx]; infer_instance⟩
  have hμκ : μ = μ.fst ⊗ₘ κ := by
    rw [hμ]; conv_lhs => rw [hd]
    ext s hs
    rw [withDensity_apply _ hs, Measure.compProd_apply hs, ← lintegral_indicator hs, Measure.lintegral_compProd (hf.indicator hs)]
    refine lintegral_congr_ae ?_
    filter_upwards [h1] with x hx
    rw [hκ1 x hx, withDensity_apply _ (measurable_prodMk_left hs), ← lintegral_indicator (measurable_prodMk_left hs)]
    rfl
  have h2 := eq_condKernel_of_measure_eq_compProd κ hμκ
  rw [hμ] at h2
  filter_upwards [h1, h2] with x hx hx2
  rw [← hx2, hκ1 x hx]

end SGF
