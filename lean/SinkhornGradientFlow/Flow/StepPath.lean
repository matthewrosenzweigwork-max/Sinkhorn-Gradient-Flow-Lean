module
public import SinkhornGradientFlow.Flow.StepDefs
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Quantizer.CellMean
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry

/-! # The unregularized iteration on the line (l. 609–614, 1857–1862 and 8429–8440) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StepText

/-- `W₂(r, s) = ‖X_r - X_s‖` in `L²(0,1)` -/
theorem edist_eq_eLpNorm_quantile (r s : PTwo ℝ) : edist r s = eLpNorm (fun u => r.meas.quantile u - s.meas.quantile u) 2 ranks := by
  rw [WassersteinSpace.edist_def, wassersteinEDist_eq_eLpNorm_quantile_sub one_le_two]
  rfl

theorem ofReal_dist_eq (r s : PTwo ℝ) : ENNReal.ofReal (dist r s) = eLpNorm (fun u => r.meas.quantile u - s.meas.quantile u) 2 ranks := by
  rw [← edist_dist, edist_eq_eLpNorm_quantile]

/-- two left continuous functions on `(0,1)` that agree almost everywhere agree everywhere -/
theorem eqOn_of_ae_eq_ranks {f g : ℝ → ℝ} (h : f =ᵐ[ranks] g) (hf : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt f (Iio u) u)
    (hg : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt g (Iio u) u) : EqOn f g (Ioo 0 1) := fun u hu => by
  have h1 : ∀ᵐ v ∂volume, v ∈ Ioo (0 : ℝ) 1 → f v = g v := (ae_restrict_iff' measurableSet_Ioo).1 h
  have h2 : ∃ᶠ v in 𝓝[<] u, f v = g v := by
    rw [Filter.frequently_iff]
    intro S hS
    obtain ⟨a, ha, haS⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (Filter.inter_mem hS (Ioo_mem_nhdsLT hu.1))
    by_contra hn
    push Not at hn
    have h3 : volume (Ioo a u) = 0 := by
      refine measure_mono_null (fun v hv => ?_) (ae_iff.1 h1)
      have h4 := haS hv
      exact fun h5 => hn v h4.1 (h5 ⟨h4.2.1, h4.2.2.trans hu.2⟩)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
    exact absurd (sub_nonpos.1 h3) (not_le.2 ha)
  have h3 : Tendsto (fun v => f v - g v) (𝓝[<] u) (𝓝 (f u - g u)) := (hf u hu).sub (hg u hu)
  exact sub_eq_zero.1 (isClosed_singleton.mem_of_frequently_of_tendsto (h2.mono fun v hv => by simp [hv]) h3)

/-- the quantile function of the interpolation, at every rank -/
theorem quantile_quantileMix {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (q p : PTwo ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (quantileMix a q p).quantile u = a * q.meas.quantile u + (1 - a) * p.meas.quantile u := by
  have hm : MonotoneOn (fun u => a * q.meas.quantile u + (1 - a) * p.meas.quantile u) (Ioo 0 1) := fun s hs t ht hst =>
    add_le_add (mul_le_mul_of_nonneg_left (q.meas.monotoneOn_quantile hs ht hst) h0) (mul_le_mul_of_nonneg_left (p.meas.monotoneOn_quantile hs ht hst) (by linarith))
  exact eqOn_of_ae_eq_ranks (Measure.quantile_map_volume_Ioo_ae hm) (fun u hu => Measure.continuousWithinAt_Iio_quantile _ hu.2)
    (fun u hu => ((Measure.continuousWithinAt_Iio_quantile _ hu.2).const_mul a).add ((Measure.continuousWithinAt_Iio_quantile _ hu.2).const_mul (1 - a))) hu

variable {γ p : PTwo ℝ} {h : ℝ} {Qbar : ℕ → PTwo ℝ}

theorem IsPath.quantile (hQ : IsPath γ p h Qbar) (h0 : 0 < h) (h1 : h ≤ 1) (k : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (Qbar k).meas.quantile u = (1 - h) ^ k * γ.meas.quantile u + (1 - (1 - h) ^ k) * p.meas.quantile u := by
  rw [hQ k]
  exact quantile_quantileMix (pow_nonneg (by linarith) k) (pow_le_one₀ (by linarith) (by linarith)) γ p hu

theorem IsPath.quantile_succ (hQ : IsPath γ p h Qbar) (h0 : 0 < h) (h1 : h ≤ 1) (k : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (Qbar (k + 1)).meas.quantile u = (1 - h) * (Qbar k).meas.quantile u + h * p.meas.quantile u := by
  rw [hQ.quantile h0 h1 k hu, hQ.quantile h0 h1 (k + 1) hu]; ring

theorem IsPath.zero (hQ : IsPath γ p h Qbar) : Qbar 0 = γ := by
  refine PTwo.ext_meas ?_
  rw [hQ 0]
  simp only [quantileMix, pow_zero, one_mul, sub_self, zero_mul, add_zero]
  exact Measure.map_quantile_volume_Ioo _

theorem ae_ranks {P : ℝ → Prop} (h : ∀ u ∈ Ioo (0 : ℝ) 1, P u) : ∀ᵐ u ∂ranks, P u := (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ h)

theorem IsPath.dist_eq (hQ : IsPath γ p h Qbar) (h0 : 0 < h) (h1 : h ≤ 1) (k : ℕ) : dist (Qbar k) p = (1 - h) ^ k * dist γ p := by
  have hp : 0 ≤ (1 - h) ^ k := pow_nonneg (by linarith) k
  have e : ENNReal.ofReal (dist (Qbar k) p) = ENNReal.ofReal ((1 - h) ^ k * dist γ p) := by
    rw [ofReal_dist_eq, ENNReal.ofReal_mul hp, ofReal_dist_eq, ← Real.eNorm_of_nonneg hp, ← eLpNorm_const_smul]
    refine eLpNorm_congr_ae (ae_ranks fun u hu => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hQ.quantile h0 h1 k hu]; ring
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (mul_nonneg hp dist_nonneg)).1 e

/-- the rank of a position, for a strictly increasing quantile function -/
theorem cdf_quantile_of_strictMonoOn (q : PTwo ℝ) (hq : StrictMonoOn q.meas.quantile (Ioo 0 1)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : cdf q.meas (q.meas.quantile u) = u := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun v hv => ?_) (Measure.le_cdf_quantile _ hu.2)
  rcases lt_or_ge v 1 with h1 | h1
  · exact ((Measure.lt_quantile_iff q.meas (hu.1.trans hv) h1).1 (hq hu ⟨hu.1.trans hv, h1⟩ hv)).le
  · exact (cdf_le_one _ _).trans h1

/-- **l. 609–614, 1857–1862 and 8429–8440, (sc:unreg)**: the quantiles of the unregularized iteration, and the iteration through the optimal maps `T` from `Q̄_k` to `p` -/
theorem unregularized_iteration {γ p : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) (hp : p ∈ targetClass 2 (1 / 2) 2) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {Qbar : ℕ → PTwo ℝ} (hQ : IsPath γ p h Qbar) :
    Qbar 0 = γ ∧ ∀ k : ℕ, (∀ u ∈ Ioo (0 : ℝ) 1,
        (Qbar k).meas.quantile u = (1 - h) ^ k * γ.meas.quantile u + (1 - (1 - h) ^ k) * p.meas.quantile u ∧
        (Qbar (k + 1)).meas.quantile u = (1 - h) * (Qbar k).meas.quantile u + h * p.meas.quantile u ∧
        (Qbar k).meas.quantile u - p.meas.quantile u = (1 - h) ^ k * (γ.meas.quantile u - p.meas.quantile u)) ∧
      dist (Qbar k) p = (1 - h) ^ k * dist γ p ∧
      let T : ℝ → ℝ := fun x => p.meas.quantile (cdf (Qbar k).meas x)
      (∀ u ∈ Ioo (0 : ℝ) 1, T ((Qbar k).meas.quantile u) = p.meas.quantile u) ∧ (Qbar k).meas.map T = p.meas ∧
        dist (Qbar k) p ^ 2 = ∫ x, (x - T x) ^ 2 ∂(Qbar k).meas ∧ (Qbar (k + 1)).meas = (Qbar k).meas.map fun x => x + h * (T x - x) := by
  refine ⟨hQ.zero, fun k => ⟨fun u hu => ⟨hQ.quantile hh hh1 k hu, hQ.quantile_succ hh hh1 k hu, by rw [hQ.quantile hh hh1 k hu]; ring⟩, hQ.dist_eq hh hh1 k, ?_⟩⟩
  intro T
  obtain ⟨U, -, -, -, hU⟩ := hp
  have n1 : NullSingletonClass γ.meas := hγ ▸ nullSingletonClass_gaussianReal one_ne_zero
  have n2 : NullSingletonClass p.meas := hU.nullSingleton_line
  have a0 : 0 ≤ (1 - h) ^ k := pow_nonneg (by linarith) k
  have a1 : (1 - h) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have sm : StrictMonoOn (Qbar k).meas.quantile (Ioo 0 1) := fun s hs t ht hst => by
    rw [hQ.quantile hh hh1 k hs, hQ.quantile hh hh1 k ht]
    have b1 := Measure.strictMonoOn_quantile_of_noAtoms γ.meas hs ht hst
    have b2 := Measure.strictMonoOn_quantile_of_noAtoms p.meas hs ht hst
    rcases a0.eq_or_lt with h2 | h2
    · rw [← h2]; simpa using b2
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left b1 h2) (mul_le_mul_of_nonneg_left b2.le (by linarith))
  have hT : ∀ u ∈ Ioo (0 : ℝ) 1, T ((Qbar k).meas.quantile u) = p.meas.quantile u := fun u hu => by
    change p.meas.quantile (cdf (Qbar k).meas ((Qbar k).meas.quantile u)) = _
    rw [cdf_quantile_of_strictMonoOn _ sm hu]
  have mT : Measurable T := (Measure.measurable_quantile _).comp (monotone_cdf _).measurable
  have mX := Measure.measurable_quantile (Qbar k).meas
  have push : ∀ F : ℝ → ℝ, Measurable F → (Qbar k).meas.map F = ranks.map fun u => F ((Qbar k).meas.quantile u) := fun F mF => by
    conv_lhs => rw [← (measurePreserving_ranks (Qbar k)).map_eq, Measure.map_map mF mX]
    rfl
  refine ⟨hT, ?_, ?_, ?_⟩
  · rw [push T mT, Measure.map_congr (ae_ranks hT)]
    exact (measurePreserving_ranks p).map_eq
  · have e1 : ∫ x, (x - T x) ^ 2 ∂(Qbar k).meas = ∫ u, ((Qbar k).meas.quantile u - p.meas.quantile u) ^ 2 ∂ranks := by
      rw [← Measure.setIntegral_comp_quantile_eq_integral (Qbar k).meas (f := fun x => (x - T x) ^ 2) ((measurable_id.sub mT).pow_const 2).aestronglyMeasurable]
      exact integral_congr_ae (ae_ranks fun u hu => by simp only [hT u hu])
    have m : MemLp (fun u => (Qbar k).meas.quantile u - p.meas.quantile u) 2 ranks := (memLp_quantile _).sub (memLp_quantile _)
    have e2 := TauCeti.eLpNorm_two_sq_eq_lintegral m.aestronglyMeasurable
    rw [← ofReal_dist_eq, ← ENNReal.ofReal_pow dist_nonneg] at e2
    rw [e1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => sq_nonneg _) (m.aestronglyMeasurable.pow 2)]
    rw [← ENNReal.toReal_ofReal (sq_nonneg (dist (Qbar k) p)), e2]
    congr 1
    refine lintegral_congr fun u => ?_
    rw [← Real.eNorm_of_nonneg (sq_nonneg _), eNorm_pow]
  · rw [push _ (by fun_prop), ← (measurePreserving_ranks (Qbar (k + 1))).map_eq]
    refine Measure.map_congr (ae_ranks fun u hu => ?_)
    change _ = (Qbar k).meas.quantile u + h * (T ((Qbar k).meas.quantile u) - (Qbar k).meas.quantile u)
    rw [hT u hu, hQ.quantile_succ hh hh1 k hu]; ring

end SGF.StepText
