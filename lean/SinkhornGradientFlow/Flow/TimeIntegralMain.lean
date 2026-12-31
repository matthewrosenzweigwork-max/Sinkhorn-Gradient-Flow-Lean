module
public import SinkhornGradientFlow.Flow.TimeIntegralBounds
public import SinkhornGradientFlow.Flow.GaussianConvergence

/-! # The time integral of the Sinkhorn divergence for a Gaussian target

(s2:int), the second part of Theorem 2.3 (manuscript lines 4454–4470). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

/-- a nonincreasing nonnegative function with bounded integrals is integrable, and is `o(1/t)` -/
theorem AntitoneOn.integral_Ici_le {f : ℝ → ℝ} {K : ℝ} (hf : AntitoneOn f (Ici 0)) (h0 : ∀ t ≥ 0, 0 ≤ f t)
    (hK : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, f t ≤ K) :
    IntegrableOn f (Ici 0) ∧ ∫ t in Ici (0 : ℝ), f t ≤ K ∧ (∀ t > 0, t * f t ≤ K) ∧
      f =o[atTop] fun t : ℝ => t⁻¹ := by
  have hii {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
    AntitoneOn.intervalIntegrable (hf.mono (by rw [uIcc_of_le hab]; exact fun t ht => ha.trans ht.1))
  have hint : IntegrableOn f (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := fun T : ℝ => T) (l := atTop) K 0 (fun T => ?_) tendsto_id ?_
    · rcases le_total 0 T with hT | hT
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 (hii le_rfl hT)
      · rw [Ioc_eq_empty (not_lt.2 hT)]; exact integrableOn_empty
    · filter_upwards [eventually_ge_atTop 0] with T hT
      refine le_of_eq_of_le (intervalIntegral.integral_congr fun t ht => ?_) (hK T hT)
      rw [uIcc_of_le hT] at ht
      exact Real.norm_of_nonneg (h0 t ht.1)
  have hlim := intervalIntegral_tendsto_integral_Ioi (b := fun T : ℝ => T) (l := atTop) 0 hint tendsto_id
  have hle {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : (b - a) * f b ≤ ∫ t in a..b, f t := by
    have h1 := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := f b)) (hii ha hab)
      fun t ht => hf (mem_Ici.2 (ha.trans ht.1)) (mem_Ici.2 (ha.trans hab)) ht.2
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 hint, ?_, fun t ht => ?_, ?_⟩
  · rw [integral_Ici_eq_integral_Ioi]
    exact le_of_tendsto hlim ((eventually_ge_atTop 0).mono fun T hT => hK T hT)
  · have := (hle le_rfl ht.le).trans (hK t ht.le)
    rwa [sub_zero] at this
  · have h1 : Tendsto (fun T : ℝ => 2 * ((∫ t in (0 : ℝ)..T, f t) - ∫ t in (0 : ℝ)..(T / 2), f t)) atTop (𝓝 0) := by
      have h2 := (hlim.sub (hlim.comp (tendsto_id.atTop_div_const two_pos))).const_mul 2
      simpa using h2
    refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht h
      exact absurd h (inv_pos.2 ht).ne'
    · refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [eventually_gt_atTop 0] with t ht
        exact div_nonneg (h0 t ht.le) (inv_pos.2 ht).le
      · filter_upwards [eventually_gt_atTop 0] with t ht
        rw [div_inv_eq_mul, intervalIntegral.integral_interval_sub_left (hii le_rfl ht.le) (hii le_rfl (by linarith))]
        have := hle (by linarith : 0 ≤ t / 2) (by linarith : t / 2 ≤ t)
        linarith

variable {d : ℕ} [NeZero d] {ε : Coeff} {γ : PTwo (E d)}

/-- **the bound of the time integral**, for a centered target with diagonal covariance -/
theorem IsFlow.integral_sinkhornDiv_diagonal_le {β ρ : Fin d → ℝ} (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {βs ρs : ℝ} (hβs : IsGreatest (range β) βs) (hρs : IsGreatest (range ρ) ρs)
    {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) γ q) (hKL : InformationTheory.klDiv (q 0).meas γ.meas ≠ ⊤)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, sinkhornDiv ε (q t) γ ≤
      βs / ε.1 * (ε.1 + ρs * βs) * (InformationTheory.klDiv (q 0).meas γ.meas).toReal := by
  have hβ : ∀ i, 0 < β i := fun i => (hρ i).var_pos
  have hβs0 : 0 < βs := by obtain ⟨i, rfl⟩ := hβs.1; exact hβ i
  have hS : (Matrix.diagonal β).PosDef := Matrix.PosDef.diagonal hβ
  obtain ⟨m, hm, hmγ⟩ := exists_isStronglyLogConcave_gaussian hS hγ
  have hp := hmγ.hasGaussianMoment hm
  obtain ⟨Φ, hΦ0, hΦ, -⟩ := (characteristic_flow.{0} continuous_const hp hq).2
  have hKT := (entropy_flow continuous_const hp hq hS hγ hKL hΦ0 hΦ hT).2.2.1
  obtain ⟨hi, -, he⟩ := hq.integral_defect hγ hρ hKL hT
  have h1 := (entFunctional_coercive hγ hρ hβs hρs hKL).2
  have h2 := (entFunctional_coercive hγ hρ hβs hρs hKT).1
  have h3 : 0 ≤ ε.1 / 2 * (InformationTheory.klDiv (q T).meas γ.meas).toReal :=
    mul_nonneg (by linarith [ε.2]) ENNReal.toReal_nonneg
  have hS : IntervalIntegrable (fun t => sinkhornDiv ε (q t) γ) volume 0 T :=
    AntitoneOn.intervalIntegrable (hq.antitoneOn_sinkhornDiv.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self))
  calc ∫ t in (0 : ℝ)..T, sinkhornDiv ε (q t) γ
      ≤ ∫ t in (0 : ℝ)..T, βs / ε.1 * defect ε (q t) γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0 :=
        intervalIntegral.integral_mono_on hT hS (hi.const_mul _) fun t _ => by
          obtain ⟨-, -, h4, h5⟩ := gaussian_comparison ε hβ hρ hγ (q t)
          exact h4.trans (h5 βs hβs)
    _ = βs / ε.1 * (entFunctional ε ρ γ (q 0) - entFunctional ε ρ γ (q T)) := by
        rw [intervalIntegral.integral_const_mul, he]
    _ ≤ βs / ε.1 * ((ε.1 + ρs * βs) * (InformationTheory.klDiv (q 0).meas γ.meas).toReal) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hβs0.le ε.2.le)
    _ = _ := by ring

/-- the bound of the time integral up to a finite time -/
theorem IsFlow.integral_sinkhornDiv_gaussian_le {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) {β ρ : ℝ} (hβ : IsGreatest (spectrum ℝ S) β) (hρ : IsCorrelation ε β ρ)
    {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) γ q) (hKL : InformationTheory.klDiv (q 0).meas γ.meas ≠ ⊤)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, sinkhornDiv ε (q t) γ ≤
      β / ε.1 * (ε.1 + ρ * β) * (InformationTheory.klDiv (q 0).meas γ.meas).toReal := by
  obtain ⟨T', β', hβ', hr, hT'⟩ := exists_mapIso_gaussian_eq_diagonal hS hγ
  obtain ⟨m, hm, hmγ⟩ := exists_isStronglyLogConcave_gaussian hS hγ
  obtain ⟨ρ', hρ'⟩ := exists_isCorrelation ε hβ'
  rw [← hr] at hβ
  obtain ⟨⟨i, hi⟩, hmax⟩ := hβ
  have hρi : ρ' i = ρ := (existsUnique_isCorrelation ε (hρ.var_pos)).unique (hi ▸ hρ' i) hρ
  have hρs : IsGreatest (range ρ') ρ := ⟨⟨i, hρi⟩, by
    rintro _ ⟨j, rfl⟩
    exact ((hρ' j).le_iff hρ).2 (hmax (mem_range_self j))⟩
  have h := (hq.mapIso T').integral_sinkhornDiv_diagonal_le hT' hρ' ⟨⟨i, hi⟩, hmax⟩ hρs
    (by rw [klDiv_mapIso]; exact hKL) hT
  simpa only [sinkhornDiv_mapIso, klDiv_mapIso] using h

/-- **(s2:int), the second part of Theorem 2.3** -/
theorem gaussian_time_integral {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) {β ρ : ℝ} (hβ : IsGreatest (spectrum ℝ S) β) (hρ : IsCorrelation ε β ρ)
    {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) γ q) (hKL : InformationTheory.klDiv (q 0).meas γ.meas ≠ ⊤) :
    IntegrableOn (fun t => sinkhornDiv ε (q t) γ) (Ici 0) ∧
    ∫ t in Ici (0 : ℝ), sinkhornDiv ε (q t) γ ≤
      β / ε.1 * (ε.1 + ρ * β) * (InformationTheory.klDiv (q 0).meas γ.meas).toReal ∧
    (∀ t > 0, t * sinkhornDiv ε (q t) γ ≤
      β / ε.1 * (ε.1 + ρ * β) * (InformationTheory.klDiv (q 0).meas γ.meas).toReal) ∧
    (fun t => sinkhornDiv ε (q t) γ) =o[atTop] fun t : ℝ => t⁻¹ :=
  AntitoneOn.integral_Ici_le hq.antitoneOn_sinkhornDiv (fun _ _ => sinkhornDiv_nonneg _ _ _)
    fun _ hT => hq.integral_sinkhornDiv_gaussian_le hS hγ hβ hρ hKL hT

end SGF
