module
public import SinkhornGradientFlow.Flow.StepDefs
public import SinkhornGradientFlow.Plans.Step
import SinkhornGradientFlow.Flow.StepPath
import SinkhornGradientFlow.Flow.StepSelf
import SinkhornGradientFlow.Plans.Moments
import SinkhornGradientFlow.Flow.Empirical

/-! # One update coupled by equal ranks before the step, and the iterated errors (l. 1897–1913 and 8483–8528) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StepText

/-- the coupling by equal ranks bounds the distance, whether or not `Y` is increasing -/
theorem ofReal_dist_le_of_map {r s : PTwo ℝ} {Y : ℝ → ℝ} (mY : Measurable Y) (hY : r.meas = ranks.map Y) :
    ENNReal.ofReal (dist r s) ≤ eLpNorm (fun u => Y u - s.meas.quantile u) 2 ranks := by
  have mX := Measure.measurable_quantile s.meas
  have mP : Measurable fun u => (Y u, s.meas.quantile u) := mY.prodMk mX
  have hc : TauCeti.IsCoupling (ranks.map fun u => (Y u, s.meas.quantile u)) r.meas s.meas :=
    isCoupling_map_prodMk_of_measurePreserving ⟨mY, hY.symm⟩ (measurePreserving_ranks s)
  rw [← edist_dist, WassersteinSpace.edist_def]
  refine (wassersteinEDist_le hc 2).trans_eq ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable mP.aemeasurable]
  refine eLpNorm_congr_eNorm_ae (mY.edist mX).aestronglyMeasurable (mY.sub mX).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  simp only [Function.comp_apply, eDist_eq_eNorm_sub]
  rfl

/-- **l. 1897–1903 and 8483–8506**: one update, coupled by equal ranks before the step. The order may change in the step -/
theorem one_update (ε : Coeff) {γ p : PTwo ℝ} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {Qbar : ℕ → PTwo ℝ} (hQ : IsPath γ p h Qbar) (q ν : PTwo ℝ) (k : ℕ) :
    let Y : ℝ → ℝ := fun u => q.meas.quantile u + h * velocity ε q ν (q.meas.quantile u)
    (step ε ν h q).meas = ranks.map Y ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, Y u - (Qbar (k + 1)).meas.quantile u = (1 - h) * (q.meas.quantile u - (Qbar k).meas.quantile u) +
        h * (condMean ε q ν (q.meas.quantile u) - p.meas.quantile u) + h * (q.meas.quantile u - condMean ε q q (q.meas.quantile u))) ∧
      ENNReal.ofReal (dist (step ε ν h q) (Qbar (k + 1))) ≤ eLpNorm (fun u => Y u - (Qbar (k + 1)).meas.quantile u) 2 ranks ∧
      eLpNorm (fun u => Y u - (Qbar (k + 1)).meas.quantile u) 2 ranks ≤
        ENNReal.ofReal ((1 - h) * dist q (Qbar k)) + ENNReal.ofReal h * (rankError ε p q ν + ENNReal.ofReal √ε.1) := by
  intro Y
  have mX := Measure.measurable_quantile q.meas
  have mV := measurable_velocity ε q ν
  have mY : Measurable Y := mX.add ((mV.comp mX).const_mul h)
  have h1 : (step ε ν h q).meas = ranks.map Y := by
    have m : Measurable fun x => x + h • velocity ε q ν x := measurable_id.add (mV.const_smul h)
    have e : (ranks.map q.meas.quantile).map (fun x => x + h • velocity ε q ν x) = ranks.map Y := Measure.map_map m mX
    rw [(measurePreserving_ranks q).map_eq] at e
    exact (step_meas ε ν h q).trans e
  have h2 : ∀ u ∈ Ioo (0 : ℝ) 1, Y u - (Qbar (k + 1)).meas.quantile u = (1 - h) * (q.meas.quantile u - (Qbar k).meas.quantile u) +
        h * (condMean ε q ν (q.meas.quantile u) - p.meas.quantile u) + h * (q.meas.quantile u - condMean ε q q (q.meas.quantile u)) := fun u hu => by
    simp only [Y, velocity]
    rw [hQ.quantile_succ hh hh1 k hu]; ring
  refine ⟨h1, h2, ofReal_dist_le_of_map mY h1, ?_⟩
  have m1 : MemLp (fun u => q.meas.quantile u - (Qbar k).meas.quantile u) 2 ranks := (memLp_quantile _).sub (memLp_quantile _)
  have m2 : MemLp (fun u => condMean ε q ν (q.meas.quantile u) - p.meas.quantile u) 2 ranks :=
    ((memLp_condMean ε q ν).comp_measurePreserving (measurePreserving_ranks q)).sub (memLp_quantile _)
  have m3 : MemLp (fun u => q.meas.quantile u - condMean ε q q (q.meas.quantile u)) 2 ranks := (memLp_sub_condMean ε q q).comp_measurePreserving (measurePreserving_ranks q)
  have s : ∀ {c : ℝ} (_ : 0 ≤ c) (f : ℝ → ℝ), eLpNorm (fun u => c * f u) 2 ranks = ENNReal.ofReal c * eLpNorm f 2 ranks := fun {c} hc f => by
    rw [← Real.eNorm_of_nonneg hc, ← eLpNorm_const_smul]; rfl
  have e : (fun u => Y u - (Qbar (k + 1)).meas.quantile u) =ᵐ[ranks] (fun u => (1 - h) * (q.meas.quantile u - (Qbar k).meas.quantile u)) +
      ((fun u => h * (condMean ε q ν (q.meas.quantile u) - p.meas.quantile u)) + fun u => h * (q.meas.quantile u - condMean ε q q (q.meas.quantile u))) :=
    ae_ranks fun u hu => by simp only [Pi.add_apply]; rw [h2 u hu, add_assoc]
  rw [eLpNorm_congr_ae e]
  refine (eLpNorm_add_le one_le_two).trans ?_
  refine add_le_add ?_ ((eLpNorm_add_le one_le_two).trans ?_)
  · rw [s (by linarith), ENNReal.ofReal_mul (by linarith), ofReal_dist_eq]
  · rw [s hh.le, s hh.le, mul_add]
    exact add_le_add le_rfl (mul_le_mul_right (eLpNorm_self_error_le ε q) _)

/-- one step of the error for a law with the rank estimate -/
theorem dist_step_le (ε : Coeff) {γ p : PTwo ℝ} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {Qbar : ℕ → PTwo ℝ} (hQ : IsPath γ p h Qbar) {q ν : PTwo ℝ} {C₀ : ℝ} (hC : 0 ≤ C₀)
    (H : rankError ε p q ν ≤ ENNReal.ofReal (C₀ * √ε.1)) (k : ℕ) :
    dist (step ε ν h q) (Qbar (k + 1)) ≤ (1 - h) * dist q (Qbar k) + h * ((C₀ + 1) * √ε.1) := by
  obtain ⟨-, -, h1, h2⟩ := one_update ε hh hh1 hQ q ν k
  have h3 : ENNReal.ofReal ((1 - h) * dist q (Qbar k)) + ENNReal.ofReal h * (rankError ε p q ν + ENNReal.ofReal √ε.1) ≤
      ENNReal.ofReal ((1 - h) * dist q (Qbar k) + h * ((C₀ + 1) * √ε.1)) := by
    have a1 : 0 ≤ (1 - h) * dist q (Qbar k) := mul_nonneg (by linarith) dist_nonneg
    rw [ENNReal.ofReal_add a1 (by positivity), ENNReal.ofReal_mul hh.le, show (C₀ + 1) * √ε.1 = C₀ * √ε.1 + √ε.1 by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
  have a1 : 0 ≤ (1 - h) * dist q (Qbar k) := mul_nonneg (by linarith) dist_nonneg
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((h1.trans h2).trans h3)

/-- **l. 1903–1913 and 8508–8528**: the errors after `k` steps, for a sequence of laws with the rank estimate at every step -/
theorem iterated_error (ε : Coeff) {γ p : PTwo ℝ} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {Qbar : ℕ → PTwo ℝ} (hQ : IsPath γ p h Qbar) {ν : PTwo ℝ} {r : ℕ → PTwo ℝ}
    (hr : ∀ k, r (k + 1) = step ε ν h (r k)) {C₀ : ℝ} (hC : 0 ≤ C₀) (H : ∀ k, rankError ε p (r k) ν ≤ ENNReal.ofReal (C₀ * √ε.1)) (k : ℕ) :
    dist (r k) (Qbar k) ≤ (1 - h) ^ k * dist (r 0) γ + (C₀ + 1) * √ε.1 * (h * ∑ j ∈ Finset.range k, (1 - h) ^ j) ∧
      h * ∑ j ∈ Finset.range k, (1 - h) ^ j = 1 - (1 - h) ^ k ∧
      (dist (r 0) γ ≤ √ε.1 → dist (r k) (Qbar k) ≤ (C₀ + 1) * √ε.1 ∧ dist (r k) p ≤ (C₀ + 1) * √ε.1 + (1 - h) ^ k * dist γ p) ∧
      (h = 1 → 1 ≤ k → dist (r k) p ≤ (C₀ + 1) * √ε.1) := by
  have g : ∀ k : ℕ, h * ∑ j ∈ Finset.range k, (1 - h) ^ j = 1 - (1 - h) ^ k := fun k => by
    have := mul_neg_geom_sum (1 - h) k
    rwa [sub_sub_cancel] at this
  have s0 := Real.sqrt_nonneg ε.1
  have key : ∀ k, dist (r k) (Qbar k) ≤ (1 - h) ^ k * dist (r 0) γ + (C₀ + 1) * √ε.1 * (h * ∑ j ∈ Finset.range k, (1 - h) ^ j) := fun k => by
    induction k with
    | zero => simp [hQ.zero]
    | succ k ih =>
      have h1 := dist_step_le ε hh hh1 hQ hC (H k) k
      rw [← hr k] at h1
      have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - h by linarith)
      rw [g] at h2 ⊢
      refine h1.trans ((add_le_add h2 le_rfl).trans_eq ?_)
      ring
  have p0 : 0 ≤ (1 - h) ^ k := pow_nonneg (by linarith) k
  have p1 : (1 - h) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  refine ⟨key k, g k, fun h0 => ?_, fun h1 hk => ?_⟩
  · have h1 : dist (r k) (Qbar k) ≤ (C₀ + 1) * √ε.1 := by
      have h2 := key k
      rw [g] at h2
      have h3 := mul_le_mul_of_nonneg_left h0 p0
      nlinarith [mul_nonneg hC s0, mul_nonneg p0 (mul_nonneg hC s0)]
    refine ⟨h1, (dist_triangle _ (Qbar k) _).trans ?_⟩
    rw [hQ.dist_eq hh hh1 k]
    exact add_le_add h1 le_rfl
  · have h2 := key k
    have z : (1 - h) ^ k = 0 := by rw [h1, sub_self]; exact zero_pow (by lia)
    rw [g, z] at h2
    have h3 := hQ.dist_eq hh hh1 k
    rw [z, zero_mul, dist_eq_zero] at h3
    rw [h3] at h2
    simpa using h2

end SGF.StepText
