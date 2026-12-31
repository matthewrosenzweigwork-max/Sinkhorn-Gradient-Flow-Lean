module

public import SinkhornGradientFlow.Violation.Setting
public import SinkhornGradientFlow.Admissible.FactorIntervals
public import SinkhornGradientFlow.Violation.Out

/-! # Bounds for the quantiles before the first violation, labels

Manuscript, Appendix B, lines 14224 to 14257, (sc:globalupper). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.QuantileText
open SGF.RankData

/-- the integral over the top ranks of the quantile function -/
lemma top_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : Integrable id μ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (1 - s) * μ.quantile s + ∫ x, max (x - μ.quantile s) 0 ∂μ = ∫ t in s..1, μ.quantile t := by
  set a := μ.quantile s with ha
  have iq : IntegrableOn μ.quantile (Ioo 0 1) := (Measure.integrableOn_quantile_iff μ).2 hi
  have sub : Ioo s 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hs.1.le
  have e1 : ∫ x, max (x - a) 0 ∂μ = ∫ t in Ioo 0 1, max (μ.quantile t - a) 0 :=
    (Measure.setIntegral_comp_quantile_eq_integral μ (f := fun x => max (x - a) 0)
      (by fun_prop : Measurable fun x : ℝ => max (x - a) 0).aestronglyMeasurable).symm
  have e2 : ∫ t in Ioo 0 1, max (μ.quantile t - a) 0 = ∫ t in Ioo s 1, (μ.quantile t - a) := by
    have h : ∀ t ∈ Ioo (0 : ℝ) 1, max (μ.quantile t - a) 0 = (Ioo s 1).indicator (fun t => μ.quantile t - a) t := by
      intro t ht
      rcases le_or_gt t s with h | h
      · rw [indicator_of_notMem (fun c : t ∈ Ioo s 1 => absurd c.1 (not_lt.2 h)),
          max_eq_right (sub_nonpos.2 (Measure.monotoneOn_quantile μ ht hs h))]
      · rw [indicator_of_mem (show t ∈ Ioo s 1 from ⟨h, ht.2⟩), max_eq_left (sub_nonneg.2 (Measure.monotoneOn_quantile μ hs ht h.le))]
    rw [setIntegral_congr_fun measurableSet_Ioo h, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.2 sub]
  rw [e1, e2, intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo,
    integral_sub (iq.mono_set sub) (integrableOn_const (by simp)), setIntegral_const, Real.volume_real_Ioo_of_le hs.2.le,
    smul_eq_mul]
  ring

/-- **l. 14229–14236**: the integral of `W` over an event of probability `1 - s` is at most the integral of its quantile function over the top ranks -/
theorem event_average {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] {W : Ω → ℝ} (hW : Integrable W Pr)
    {E : Set Ω} (hE : MeasurableSet E) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hP : Pr.real E = 1 - s) :
    ∫ w in E, W w ∂Pr ≤ (1 - s) * (Pr.map W).quantile s + ∫ w, max (W w - (Pr.map W).quantile s) 0 ∂Pr ∧
    (1 - s) * (Pr.map W).quantile s + ∫ w, max (W w - (Pr.map W).quantile s) 0 ∂Pr = ∫ t in s..1, (Pr.map W).quantile t := by
  have m : AEMeasurable W Pr := hW.aemeasurable
  have : IsProbabilityMeasure (Pr.map W) := (Measure.isProbabilityMeasure_map_iff m).2 inferInstance
  have hi : Integrable id (Pr.map W) := (integrable_map_measure aestronglyMeasurable_id m).2 hW
  have e : ∫ w, max (W w - (Pr.map W).quantile s) 0 ∂Pr = ∫ x, max (x - (Pr.map W).quantile s) 0 ∂(Pr.map W) :=
    (integral_map m (by fun_prop : Measurable fun x : ℝ => max (x - (Pr.map W).quantile s) 0).aestronglyMeasurable).symm
  refine ⟨?_, by rw [e]; exact top_quantile _ hi hs⟩
  set a := (Pr.map W).quantile s
  have ip : Integrable (fun w => max (W w - a) 0) Pr := Integrable.pos_part (f := fun w => W w - a) (hW.sub (integrable_const a))
  have h1 : ∫ w in E, (W w - a) ∂Pr ≤ ∫ w, max (W w - a) 0 ∂Pr :=
    (setIntegral_mono (hW.sub (integrable_const a)).integrableOn ip.integrableOn fun w => le_max_left _ _).trans
      (setIntegral_le_integral ip (.of_forall fun w => le_max_right _ _))
  rw [integral_sub hW.integrableOn (integrable_const a).integrableOn, setIntegral_const, hP, smul_eq_mul] at h1
  linarith

/-- **l. 14237–14244**: the second marginal condition for the cross mean of a random label -/
theorem cross_event {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (q ν : PTwo ℝ) (hν : HasGaussianMoment ν.meas) {Z : Ω → ℝ}
    (hZ : HasLaw Z q.meas Pr) {E : Set Ω} (hE : MeasurableSet E) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hP : Pr.real E = 1 - s) :
    ∫ w in E, condMean unitCoeff q ν (Z w) ∂Pr ≤ ∫ t in s..1, ν.meas.quantile t := by
  have m : AEMeasurable Z Pr := hZ.aemeasurable
  obtain ⟨f, g, h⟩ := exists_isDualPair unitCoeff q ν
  have iν : Integrable id ν.meas := ν.memLp_id.integrable (by norm_num)
  set a := ν.meas.quantile s with ha
  set φ : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (max (y - a) 0) with hφ
  have mφ : Measurable φ := by fun_prop
  set Φ : ℝ → ℝ≥0∞ := fun x => ∫⁻ y, φ y ∂(rowLaw unitCoeff ν g x) with hΦ
  have eΦ : ∫⁻ x, Φ x ∂q.meas = ∫⁻ y, φ y ∂ν.meas := h.lintegral_lintegral_rowLaw mφ
  have mΦ : AEMeasurable Φ q.meas := by
    have e : Φ = fun x => ∫⁻ y, φ y ∂(rowKernel unitCoeff ν h.measurable_right x) := rfl
    rw [e]
    exact (mφ.lintegral_kernel).aemeasurable
  have ip : Integrable (fun y => max (y - a) 0) ν.meas := Integrable.pos_part (f := fun y => y - a) (iν.sub (integrable_const a))
  have fin : ∫⁻ y, φ y ∂ν.meas = ENNReal.ofReal (∫ y, max (y - a) 0 ∂ν.meas) :=
    (ofReal_integral_eq_lintegral_ofReal ip (.of_forall fun y : ℝ => le_max_right (y - a) 0)).symm
  have ne : ∫⁻ x, Φ x ∂q.meas ≠ ⊤ := by
    rw [eΦ, fin]
    exact ENNReal.ofReal_ne_top
  have iΦ : Integrable (fun x => (Φ x).toReal) q.meas := integrable_toReal_of_lintegral_ne_top mΦ ne
  have vΦ : ∫ x, (Φ x).toReal ∂q.meas = ∫ y, max (y - a) 0 ∂ν.meas := by
    rw [integral_toReal mΦ (ae_lt_top' mΦ ne), eΦ, fin,
      ENNReal.toReal_ofReal (integral_nonneg fun y : ℝ => le_max_right (y - a) 0)]
  have row : ∀ᵐ x ∂q.meas, Integrable (fun y : ℝ => y) (rowLaw unitCoeff ν g x) := by
    have mn : Measurable fun y : ℝ => ‖y‖ₑ := measurable_enorm
    have tot : ∫⁻ x, ∫⁻ y, ‖y‖ₑ ∂(rowLaw unitCoeff ν g x) ∂q.meas ≠ ⊤ := by
      rw [h.lintegral_lintegral_rowLaw mn]
      exact (iν.hasFiniteIntegral).ne
    have m : AEMeasurable (fun x => ∫⁻ y, ‖y‖ₑ ∂(rowLaw unitCoeff ν g x)) q.meas :=
      (mn.lintegral_kernel (κ := rowKernel unitCoeff ν h.measurable_right)).aemeasurable
    filter_upwards [ae_lt_top' m tot] with x hx
    exact ⟨aestronglyMeasurable_id, hx⟩
  have pt : ∀ᵐ x ∂q.meas, condMean unitCoeff q ν x - a ≤ (Φ x).toReal := by
    filter_upwards [h.ae_isProbabilityMeasure_rowLaw, row] with x px ix
    have ip' : Integrable (fun y => max (y - a) 0) (rowLaw unitCoeff ν g x) :=
      Integrable.pos_part (f := fun y => y - a) (ix.sub (integrable_const a))
    have eq : (Φ x).toReal = ∫ y, max (y - a) 0 ∂(rowLaw unitCoeff ν g x) := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y : ℝ => le_max_right (y - a) 0) ip'.aestronglyMeasurable]
    have i1 : ∫ y, (y - a) ∂(rowLaw unitCoeff ν g x) = condMean unitCoeff q ν x - a := by
      rw [integral_sub ix (integrable_const a), h.condMean_eq, integral_const, probReal_univ, one_smul]
    rw [eq, ← i1]
    exact integral_mono (ix.sub (integrable_const a)) ip' fun y => le_max_left _ _
  have mpZ : MeasurePreserving (hZ.aemeasurable.mk Z) Pr q.meas :=
    ⟨hZ.aemeasurable.measurable_mk, by rw [Measure.map_congr hZ.aemeasurable.ae_eq_mk.symm, hZ.map_eq]⟩
  set Z' := hZ.aemeasurable.mk Z with hZ'
  have eZ : Z =ᵐ[Pr] Z' := hZ.aemeasurable.ae_eq_mk
  have iC : Integrable (fun w => condMean unitCoeff q ν (Z' w)) Pr :=
    ((memLp_condMean unitCoeff q ν).comp_measurePreserving mpZ).integrable (by norm_num)
  have iZ : Integrable (fun w => (Φ (Z' w)).toReal) Pr := mpZ.integrable_comp_of_integrable iΦ
  have e0 : ∫ w in E, condMean unitCoeff q ν (Z w) ∂Pr = ∫ w in E, condMean unitCoeff q ν (Z' w) ∂Pr :=
    setIntegral_congr_ae hE (eZ.mono fun w h _ => by rw [h])
  have pt' : ∀ᵐ w ∂Pr, condMean unitCoeff q ν (Z' w) - a ≤ (Φ (Z' w)).toReal := mpZ.quasiMeasurePreserving.ae pt
  have h1 : ∫ w in E, (condMean unitCoeff q ν (Z' w) - a) ∂Pr ≤ ∫ w, (Φ (Z' w)).toReal ∂Pr :=
    (setIntegral_mono_ae (iC.sub (integrable_const a)).integrableOn iZ.integrableOn pt').trans
      (setIntegral_le_integral iZ (.of_forall fun w => ENNReal.toReal_nonneg))
  have e1 : ∫ w, (Φ (Z' w)).toReal ∂Pr = ∫ x, (Φ x).toReal ∂q.meas := by
    rw [← mpZ.map_eq, integral_map mpZ.measurable.aemeasurable (by rw [mpZ.map_eq]; exact iΦ.aestronglyMeasurable)]
  rw [integral_sub iC.integrableOn (integrable_const a).integrableOn, setIntegral_const, hP, smul_eq_mul, e1, vΦ] at h1
  rw [e0, ← top_quantile ν.meas iν hs, ← ha]
  linarith

/-- **l. 14245–14249**: the self term, from (sc:exacttail) -/
theorem self_event : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (q : PTwo ℝ) (Z : Ω → ℝ),
    HasLaw Z q.meas Pr → ∀ E : Set Ω, MeasurableSet E → ∀ s ∈ Ioo (0 : ℝ) 1, Pr.real E = 1 - s →
      ∫ w in E, |selfDisp q (Z w)| ∂Pr ≤ C * ((1 - s) * √(Real.log (C / (1 - s)))) := by
  obtain ⟨C₀, C₀0, tail⟩ := exact_tail
  refine ⟨max (max C₀ (Real.exp 1)) 2, (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _), ?_⟩
  intro Ω _ Pr _ q Z hZ E hE s hs hP
  set C := max (max C₀ (Real.exp 1)) 2 with hC
  have C2 : 2 ≤ C := le_max_right _ _
  have Ce : Real.exp 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have CC : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have d0 : 0 < 1 - s := sub_pos.2 hs.2
  have d1 : 1 - s ≤ 1 := by linarith [hs.1]
  have q1 : Real.exp 1 ≤ C / (1 - s) := Ce.trans (le_div_self (by linarith) d0 d1)
  have l1 : 1 ≤ Real.log (C / (1 - s)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact q1
  set t₀ := √(Real.log (C / (1 - s))) with ht₀
  have t1 : 1 ≤ t₀ := by
    rw [ht₀]
    exact Real.one_le_sqrt.2 l1
  have t0 : 0 < t₀ := one_pos.trans_le t1
  have tsq : t₀ ^ 2 = Real.log (C / (1 - s)) := Real.sq_sqrt (zero_le_one.trans l1)
  have mZ : AEMeasurable Z Pr := hZ.aemeasurable
  have mB : AEMeasurable (fun w => |selfDisp q (Z w)|) (Pr.restrict E) :=
    ((measurable_selfDisp q).comp_aemeasurable mZ).norm.restrict
  -- the two bounds for the tail on `E`
  have b1 : ∀ t : ℝ, (Pr.restrict E) {w | t ≤ |selfDisp q (Z w)|} ≤ ENNReal.ofReal (1 - s) := by
    intro t
    refine (measure_mono (subset_univ _)).trans_eq ?_
    rw [Measure.restrict_apply_univ, ← hP, ofReal_measureReal]
  have b2 : ∀ t : ℝ, 0 ≤ t → (Pr.restrict E) {w | t ≤ |selfDisp q (Z w)|} ≤ ENNReal.ofReal (C₀ * Real.exp (-t ^ 2)) := by
    intro t t0'
    refine (Measure.restrict_apply_le E _).trans ?_
    have m : MeasurableSet {x | t ≤ |selfDisp q x|} := measurableSet_le measurable_const (measurable_selfDisp q).norm
    have e : Pr {w | t ≤ |selfDisp q (Z w)|} = q.meas {x | t ≤ |selfDisp q x|} := by
      rw [← hZ.map_eq, Measure.map_apply_of_aemeasurable mZ m]
      rfl
    rw [e, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (tail q t t0')
  have low : ∫⁻ t in Ioc 0 t₀, (Pr.restrict E) {w | t ≤ |selfDisp q (Z w)|} ≤ ENNReal.ofReal ((1 - s) * t₀) := by
    refine (lintegral_mono fun t => b1 t).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul d0.le]
  have high : ∫⁻ t in Ioi t₀, (Pr.restrict E) {w | t ≤ |selfDisp q (Z w)|} ≤ ENNReal.ofReal (1 - s) := by
    have n : -t₀ < 0 := neg_lt_zero.2 t0
    have i : IntegrableOn (fun t => C₀ * Real.exp (-t₀ * t)) (Ioi t₀) := (integrableOn_exp_mul_Ioi n t₀).const_mul _
    have h : ∫⁻ t in Ioi t₀, (Pr.restrict E) {w | t ≤ |selfDisp q (Z w)|}
        ≤ ∫⁻ t in Ioi t₀, ENNReal.ofReal (C₀ * Real.exp (-t₀ * t)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t (ht : t₀ < t) => (b2 t (t0.trans ht).le).trans ?_
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) C₀0.le)
      rw [neg_mul, neg_le_neg_iff, sq]
      exact mul_le_mul_of_nonneg_right ht.le (t0.trans ht).le
    refine h.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun t => mul_nonneg C₀0.le (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul, integral_exp_mul_Ioi n]
    have e : Real.exp (-t₀ * t₀) = (1 - s) / C := by
      rw [neg_mul, ← sq, tsq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [neg_div_neg_eq, e]
    have h1 : (1 - s) / C / t₀ ≤ (1 - s) / C := div_le_self (by positivity) t1
    refine (mul_le_mul_of_nonneg_left h1 C₀0.le).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm (1 - s)]
    exact mul_le_mul_of_nonneg_right CC d0.le
  have all : ∫⁻ w in E, ENNReal.ofReal |selfDisp q (Z w)| ∂Pr ≤ ENNReal.ofReal (C * ((1 - s) * t₀)) := by
    rw [lintegral_eq_lintegral_meas_le _ (.of_forall fun w => abs_nonneg _) mB, ← Ioc_union_Ioi_eq_Ioi t0.le,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    refine (add_le_add low high).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg d0.le t0.le) d0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 - s ≤ (1 - s) * t₀ := le_mul_of_one_le_right d0.le t1
    have h2 := mul_le_mul_of_nonneg_right C2 (mul_nonneg d0.le t0.le)
    linarith
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun w => abs_nonneg _) mB.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith) (mul_nonneg d0.le t0.le)) all

/-- a set of labels of mass `1 - s` on which `Z` is at least its quantile -/
lemma top_set {μ : Measure ℝ} [IsProbabilityMeasure μ] {Z : ℝ → ℝ} (mZ : Measurable Z)
    (hZ : (volume.restrict (Ioo (0 : ℝ) 1)).map Z = μ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ E : Set ℝ, MeasurableSet E ∧ (volume.restrict (Ioo (0 : ℝ) 1)).real E = 1 - s ∧ ∀ w ∈ E, μ.quantile s ≤ Z w := by
  set Pr := volume.restrict (Ioo (0 : ℝ) 1) with hPr
  have : IsProbabilityMeasure Pr := ⟨by simp [hPr]⟩
  set a := μ.quantile s with ha
  set A := {w | a < Z w} with hA
  set B := {w | Z w = a} with hB
  have mA : MeasurableSet A := measurableSet_lt measurable_const mZ
  have mB : MeasurableSet B := mZ (measurableSet_singleton a)
  have le1 : Pr.real A ≤ 1 - s := by
    have e : Pr.real A = μ.real (Ioi a) := by
      rw [← hZ, map_measureReal_apply mZ measurableSet_Ioi]
      rfl
    have h := Measure.le_cdf_quantile μ hs.2
    rw [cdf_eq_real, ← ha] at h
    rw [e, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    linarith
  have le2 : 1 - s ≤ Pr.real (A ∪ B) := by
    have e : Pr.real (A ∪ B) = μ.real (Ici a) := by
      rw [← hZ, map_measureReal_apply mZ measurableSet_Ici]
      congr 1
      ext w
      simp only [hA, hB, mem_union, mem_ofPred_eq, mem_preimage, mem_Ici, le_iff_lt_or_eq, eq_comm]
    have h := Measure.measureReal_Iio_quantile_le μ hs.1
    rw [← ha] at h
    rw [e, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
    linarith
  set F := fun c : ℝ => Pr.real (A ∪ B ∩ Iic c) with hF
  have mono : ∀ c d : ℝ, c ≤ d → F d - F c ∈ Icc 0 (d - c) := by
    intro c d cd
    have sub : A ∪ B ∩ Iic c ⊆ A ∪ B ∩ Iic d := union_subset_union_right _ (inter_subset_inter_right _ (Iic_subset_Iic.2 cd))
    refine ⟨sub_nonneg.2 (measureReal_mono sub), ?_⟩
    have h : A ∪ B ∩ Iic d ⊆ (A ∪ B ∩ Iic c) ∪ Ioc c d := by
      rintro w (h | ⟨h1, h2⟩)
      · exact .inl (.inl h)
      rcases le_or_gt w c with k | k
      · exact .inl (.inr ⟨h1, k⟩)
      · exact .inr ⟨k, h2⟩
    have v : Pr.real (Ioc c d) ≤ d - c := by
      refine (ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)).trans_eq ?_
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 cd)]
    have := (measureReal_mono (μ := Pr) h).trans (measureReal_union_le _ _)
    simp only [hF]
    linarith
  have cF : Continuous F := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun c d => ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total c d with h | h
    · have k := mono c d h
      rw [abs_sub_comm, abs_of_nonneg k.1, abs_sub_comm c, abs_of_nonneg (sub_nonneg.2 h)]
      exact k.2
    · have k := mono d c h
      rw [abs_of_nonneg k.1, abs_of_nonneg (sub_nonneg.2 h)]
      exact k.2
  have F0 : F 0 = Pr.real A := by
    have z : Pr (Iic (0 : ℝ)) = 0 := by
      rw [hPr, Measure.restrict_apply measurableSet_Iic]
      refine measure_mono_null (fun w hw => ?_) measure_empty
      exact absurd hw.2.1 (not_lt.2 hw.1)
    refine measureReal_congr ?_
    refine union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (measure_mono_null inter_subset_right z))
  have F1 : F 1 = Pr.real (A ∪ B) := by
    have h : ∀ᵐ w ∂Pr, w ∈ Iic (1 : ℝ) := (ae_restrict_mem measurableSet_Ioo).mono fun w hw => hw.2.le
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (h.mono fun w hw => ?_))
    simp only [mem_union, mem_inter_iff, hw, and_true]
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc zero_le_one cF.continuousOn
    (show 1 - s ∈ Icc (F 0) (F 1) by rw [F0, F1]; exact ⟨le1, le2⟩)
  refine ⟨A ∪ B ∩ Iic c, mA.union (mB.inter measurableSet_Iic), hc, ?_⟩
  rintro w (h | ⟨h, -⟩)
  · exact le_of_lt h
  · exact le_of_eq h.symm

/-- **l. 14224–14228 and 14250–14257, (sc:globalupper)**: at every rank and time, for every initial law, every target law with a Gaussian moment and every step in
`[0,1]`; admissibility is not used. The constant is absolute -/
theorem global_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ (q₀ ν : PTwo ℝ), HasGaussianMoment ν.meas → ∀ h ∈ Icc (0 : ℝ) 1, ∀ (j : ℕ), ∀ s ∈ Ioo (0 : ℝ) 1,
    (orbit ν q₀ h j).meas.quantile s ≤ (1 - h) ^ j * upAvg q₀.meas.quantile s + (1 - (1 - h) ^ j) * upAvg ν.meas.quantile s +
      C * √(Real.log (C / (1 - s))) := by
  obtain ⟨C, C1, self⟩ := self_event
  refine ⟨C, C1, ?_⟩
  intro q₀ ν hν h hh j s hs
  set Pr := volume.restrict (Ioo (0 : ℝ) 1) with hPr
  have : IsProbabilityMeasure Pr := ⟨by simp [hPr]⟩
  -- the positions of the labels
  set Z : ℕ → ℝ → ℝ := fun n => Nat.rec q₀.meas.quantile (fun i z w => mapT (orbit ν q₀ h i) ν h (z w)) n with hZ
  have Zs : ∀ i, Z (i + 1) = fun w => mapT (orbit ν q₀ h i) ν h (Z i w) := fun i => rfl
  have mZ : ∀ i, Measurable (Z i) := fun i => by
    induction i with
    | zero => exact Measure.measurable_quantile _
    | succ i ih => exact (measurable_mapT _ _ _).comp ih
  have lZ : ∀ i, Pr.map (Z i) = (orbit ν q₀ h i).meas := fun i => by
    induction i with
    | zero => exact Measure.map_quantile_volume_Ioo _
    | succ i ih =>
      have e : Z (i + 1) = mapT (orbit ν q₀ h i) ν h ∘ Z i := rfl
      rw [e, ← Measure.map_map (measurable_mapT _ _ _) (mZ i), ih, show orbit ν q₀ h (i + 1) = step unitCoeff ν h (orbit ν q₀ h i) from rfl, step_eq_map]
  have mp : ∀ i, MeasurePreserving (Z i) Pr (orbit ν q₀ h i).meas := fun i => ⟨mZ i, lZ i⟩
  obtain ⟨E, mE, PE, hE⟩ := top_set (μ := (orbit ν q₀ h j).meas) (mZ j) (lZ j) hs
  set K := C * ((1 - s) * √(Real.log (C / (1 - s)))) with hK
  set Tν := ∫ t in s..1, ν.meas.quantile t with hTν
  have d0 : 0 < 1 - s := sub_pos.2 hs.2
  have iZ : ∀ i, Integrable (Z i) Pr := fun i =>
    (((orbit ν q₀ h i).memLp_id.comp_measurePreserving (mp i)).integrable (by norm_num) :)
  have iC : ∀ i (r : PTwo ℝ), Integrable (fun w => condMean unitCoeff (orbit ν q₀ h i) r (Z i w)) Pr := fun i r =>
    (((memLp_condMean unitCoeff (orbit ν q₀ h i) r).comp_measurePreserving (mp i)).integrable (by norm_num) :)
  have iB : ∀ i, Integrable (fun w => selfDisp (orbit ν q₀ h i) (Z i w)) Pr := fun i =>
    (iZ i).sub (iC i _)
  have one : ∀ i, ∫ w in E, Z (i + 1) w ∂Pr ≤ (1 - h) * ∫ w in E, Z i w ∂Pr + h * (Tν + K) := by
    intro i
    have law : HasLaw (Z i) (orbit ν q₀ h i).meas Pr := ⟨(mZ i).aemeasurable, lZ i⟩
    have c := cross_event Pr (orbit ν q₀ h i) ν hν law mE hs PE
    have b := self ℝ Pr (orbit ν q₀ h i) (Z i) law E mE s hs PE
    have e : Z (i + 1) = fun w => ((1 - h) * Z i w + h * condMean unitCoeff (orbit ν q₀ h i) ν (Z i w))
        + h * selfDisp (orbit ν q₀ h i) (Z i w) := funext fun w => by
      rw [Zs]
      simp only [mapT, mapH]
    have i1 : IntegrableOn (fun w => (1 - h) * Z i w) E Pr := ((iZ i).const_mul _).integrableOn
    have i2 : IntegrableOn (fun w => h * condMean unitCoeff (orbit ν q₀ h i) ν (Z i w)) E Pr :=
      ((iC i ν).const_mul _).integrableOn
    have i3 : IntegrableOn (fun w => h * selfDisp (orbit ν q₀ h i) (Z i w)) E Pr := ((iB i).const_mul _).integrableOn
    rw [e, integral_add (by exact i1.add i2) i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul]
    have b' : ∫ w in E, selfDisp (orbit ν q₀ h i) (Z i w) ∂Pr ≤ K :=
      (integral_mono (iB i).integrableOn (iB i).norm.integrableOn fun w => le_abs_self _).trans b
    have m1 := mul_le_mul_of_nonneg_left c hh.1
    have m2 := mul_le_mul_of_nonneg_left b' hh.1
    linarith
  have start : ∫ w in E, Z 0 w ∂Pr ≤ ∫ t in s..1, q₀.meas.quantile t := by
    have h := event_average Pr (iZ 0) mE hs PE
    rw [lZ 0] at h
    exact h.1.trans_eq h.2
  have all : ∀ i, ∫ w in E, Z i w ∂Pr ≤ (1 - h) ^ i * (∫ t in s..1, q₀.meas.quantile t) + (1 - (1 - h) ^ i) * (Tν + K) := by
    intro i
    induction i with
    | zero => rw [pow_zero, one_mul, sub_self, zero_mul, add_zero]; exact start
    | succ i ih =>
      refine (one i).trans ?_
      have m := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hh.2)
      rw [pow_succ']
      linear_combination m
  have low : (1 - s) * (orbit ν q₀ h j).meas.quantile s ≤ ∫ w in E, Z j w ∂Pr := by
    have h := setIntegral_mono_on (μ := Pr) (integrable_const ((orbit ν q₀ h j).meas.quantile s)).integrableOn
      (iZ j).integrableOn mE hE
    rwa [setIntegral_const, PE, smul_eq_mul] at h
  have K0 : 0 ≤ C * √(Real.log (C / (1 - s))) := mul_nonneg (zero_le_one.trans C1) (Real.sqrt_nonneg _)
  have l0 : 0 ≤ (1 - h) ^ j := pow_nonneg (sub_nonneg.2 hh.2) _
  refine le_of_mul_le_mul_left ((low.trans (all j)).trans ?_) d0
  have e : ∀ r : PTwo ℝ, (1 - s) * upAvg r.meas.quantile s = ∫ t in s..1, r.meas.quantile t := fun r => by
    rw [upAvg, mul_inv_cancel_left₀ d0.ne']
  have eK : K = (1 - s) * (C * √(Real.log (C / (1 - s)))) := by
    rw [hK]
    ring
  have this := mul_nonneg l0 (mul_nonneg d0.le K0)
  rw [eK]
  linear_combination this - (1 - h) ^ j * e q₀ - (1 - (1 - h) ^ j) * e ν

end SGF.QuantileText
