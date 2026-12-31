module
public import SinkhornGradientFlow.Admissible.Reflect
public import SinkhornGradientFlow.RankEstimate.RowMoments
public import SinkhornGradientFlow.Plans.Step

/-! # The maps `H` and `T` of one update

Manuscript, Appendix B, lines 12160–12172: (sc:rescaledT). Reflection of the two maps and of the quantile function (l. 13369–13373). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- `H(x) = (1-h) x + h 𝖢(x)`, with `𝖢 = B_{q,ν}` -/
@[expose] def mapH (q ν : PTwo ℝ) (h x : ℝ) : ℝ := (1 - h) * x + h * condMean unitCoeff q ν x

/-- `T(x) = H(x) + h B(x)`, the map of the update -/
@[expose] def mapT (q ν : PTwo ℝ) (h x : ℝ) : ℝ := mapH q ν h x + h * selfDisp q x

variable {q ν : PTwo ℝ} {h : ℝ}

theorem mapT_eq (q ν : PTwo ℝ) (h x : ℝ) : mapT q ν h x = x + h * velocity unitCoeff q ν x := by
  rw [mapT, mapH, velocity, selfDisp]; ring

theorem condMean_monotone (q : PTwo ℝ) (hν : HasGaussianMoment ν.meas) : Monotone (condMean unitCoeff q ν) := by
  obtain ⟨f, g, hd⟩ := exists_isDualPair unitCoeff q ν
  exact monotone_of_hasDerivAt_nonneg (fun x => (hd.hasDerivAt_row (.inl hν) x).2.1) fun x => variance_nonneg _ _

/-- line 12170: `H` is increasing -/
theorem mapH_monotone (hν : HasGaussianMoment ν.meas) (h0 : 0 ≤ h) (h1 : h ≤ 1) : Monotone (mapH q ν h) := fun x y hxy => by
  have := condMean_monotone q hν hxy
  rw [mapH, mapH]
  have : 0 ≤ 1 - h := by linarith
  gcongr

theorem mapH_neg (hν : HasGaussianMoment ν.meas) (x : ℝ) : mapH (negLaw q) (negLaw ν) h (-x) = -mapH q ν h x := by
  rw [mapH, mapH, condMean_neg (.inl hν)]; ring

theorem mapT_neg (hν : HasGaussianMoment ν.meas) (x : ℝ) : mapT (negLaw q) (negLaw ν) h (-x) = -mapT q ν h x := by
  rw [mapT, mapT, mapH_neg hν, selfDisp_neg]; ring

/-- the quantile function of the reflected law, l. 13369–13373 -/
theorem negLaw_quantile (q : PTwo ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (negLaw q).meas.quantile (1 - t) = -q.meas.upperQuantile t := by
  refine eq_of_forall_ge_iff fun y => ?_
  rw [Measure.quantile_le_iff _ (by linarith [ht.2]) (by linarith [ht.1]), cdf_eq_real, neg_le, Measure.le_upperQuantile_iff _ ht.1 ht.2]
  have := negLaw_Iic q (-y)
  rw [neg_neg] at this
  rw [this]
  constructor <;> intro h <;> linarith

theorem negLaw_quantile_ae (q : PTwo ℝ) : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (negLaw q).meas.quantile (1 - t) = -q.meas.quantile t := by
  filter_upwards [Measure.upperQuantile_ae_eq_quantile q.meas, ae_restrict_mem measurableSet_Ioo] with t h1 h2
  rw [negLaw_quantile q h2, h1]

/-- counting ranks after reflection -/
theorem volume_reflect (q : PTwo ℝ) (p : ℝ → Prop) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    volume {t ∈ Ioo (1 - s) 1 | p (-(negLaw q).meas.quantile t)} = volume {t ∈ Ioo 0 s | p (q.meas.quantile t)} := by
  have e1 : (fun t : ℝ => 1 - t) ⁻¹' {t ∈ Ioo (1 - s) 1 | p (-(negLaw q).meas.quantile t)} = {t ∈ Ioo 0 s | p (-(negLaw q).meas.quantile (1 - t))} := by
    ext t; simp only [mem_preimage, mem_setOf_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨by linarith, by linarith⟩, c⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨by linarith, by linarith⟩, c⟩
  have mp : MeasurePreserving (MeasurableEquiv.subLeft (1 : ℝ)) volume volume := Measure.measurePreserving_sub_left volume 1
  have e2 := mp.measure_preimage_equiv {t ∈ Ioo (1 - s) 1 | p (-(negLaw q).meas.quantile t)}
  rw [← e2]
  change volume ((fun t : ℝ => 1 - t) ⁻¹' _) = _
  rw [e1]
  refine measure_congr ?_
  have := (ae_restrict_iff' measurableSet_Ioo).1 (negLaw_quantile_ae q)
  filter_upwards [this] with t ht

  change (t ∈ Ioo 0 s ∧ p (-(negLaw q).meas.quantile (1 - t))) ↔ (t ∈ Ioo 0 s ∧ p (q.meas.quantile t))
  refine and_congr_right fun a => ?_
  rw [ht ⟨a.1, a.2.trans_le hs.2⟩, neg_neg]

end SGF
