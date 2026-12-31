module
public import SinkhornGradientFlow.Independent.LooseRow
public import SinkhornGradientFlow.RankEstimate.CrossMean
public import SinkhornGradientFlow.RankEstimate.CrossLemma
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Plans.DualPair
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Stationary.LineWeight

/-! # N300, l. 13493: the comparison for the cross mean in the wider class

Manuscript, Lemma B.1 (`sc:crosslemma`), lines 13286–13362. The proofs of the file RankEstimate/CrossLemma.lean, which use the target only through a
Gaussian moment and a density that is positive everywhere. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section

namespace SGF.LimitText
variable {q P : PTwo ℝ} {f g : ℝ → ℝ}

section
variable (h : IsDualPair unitCoeff q P f g) (hP : HasGaussianMoment P.meas) {W : ℝ → ℝ} (hW : HasPotential P W) {x s l : ℝ} (hs : q.meas.real (Iio x) ≤ s)
  (hl : 0 < l) (hl1 : l ≤ 1 - s)
include h hP hs hl hl1

/-- the average of the target quantile against the row and `ω`, for any level `T` -/
theorem level_sub_mean_le (T : ℝ) :
    l * T - l * rankMean P.meas s (s + l) ≤ l * ∫ u, max (T - u) 0 ∂rowLaw unitCoeff P g x + ∫ u, max (T - u) 0 ∂upperRows q P g (s + l) := by
  have hG : HasGaussianMoment P.meas ∨ P = q := .inl hP
  have hs0 : 0 ≤ s := measureReal_nonneg.trans hs
  have hp := h.isProbabilityMeasure_rowLaw hG x
  have iP : Integrable (fun y : ℝ => y) P.meas := P.memLp_id.integrable (by norm_num)
  have iY : IntegrableOn P.meas.quantile (Ioo s (s + l)) :=
    ((Measure.integrableOn_quantile_iff P.meas).2 iP).mono_set (Ioo_subset_Ioo hs0 (by linarith))
  have iω : Integrable (fun y : ℝ => y) (upperRows q P g (s + l)) := iP.mono_measure (upperRows_le h (by linarith))
  have iL : Integrable (fun y : ℝ => y) (rowLaw unitCoeff P g x) := (h.hasDerivAt_row hG x).1.integrable (by norm_num)
  have fω : IsFiniteMeasure (upperRows q P g (s + l)) := ⟨by rw [upperRows_univ h hG hs hl hl1]; exact ENNReal.ofReal_lt_top⟩
  have e {α : Type} [MeasurableSpace α] (κ : Measure α) [IsFiniteMeasure κ] (φ : α → ℝ) (hφ : Integrable φ κ) :
      ENNReal.ofReal (∫ u, max (T - φ u) 0 ∂κ) = ∫⁻ u, ENNReal.ofReal (T - φ u) ∂κ := by
    have i : Integrable (fun u => max (T - φ u) 0) κ := ((integrable_const T).sub hφ).pos_part
    rw [ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => le_max_right _ _)]
    refine lintegral_congr fun u => ?_
    rcases le_total (T - φ u) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  have n1 : 0 ≤ ∫ u, max (T - u) 0 ∂rowLaw unitCoeff P g x := integral_nonneg fun _ => le_max_right _ _
  have n2 : 0 ≤ ∫ u, max (T - u) 0 ∂upperRows q P g (s + l) := integral_nonneg fun _ => le_max_right _ _
  have k := lintegral_quantile_le h hG hs hl hl1 T
  rw [← e _ _ iY, ← e _ _ iL, ← e _ _ iω, ← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_add (by positivity) n2,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at k
  refine le_trans ?_ k
  have e2 : l * T - l * rankMean P.meas s (s + l) = ∫ w in Ioo s (s + l), (T - P.meas.quantile w) := by
    rw [integral_sub (integrable_const _) iY, setIntegral_const, rankMean, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      add_sub_cancel_left, mul_inv_cancel_left₀ hl.ne', Measure.real, Real.volume_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal hl.le, smul_eq_mul]
  rw [e2]
  exact integral_mono ((integrable_const _).sub iY) ((integrable_const T).sub iY).pos_part fun w => le_max_left _ _

/-- the case `m = 1 - s` -/
theorem condMean_le_rankMean (hlt : l = 1 - s) : condMean unitCoeff q P x ≤ rankMean P.meas s (s + l) := by
  have hG : HasGaussianMoment P.meas ∨ P = q := .inl hP
  have hp := h.isProbabilityMeasure_rowLaw hG x
  have iL : Integrable (fun y : ℝ => y) (rowLaw unitCoeff P g x) := (h.hasDerivAt_row hG x).1.integrable (by norm_num)
  have h0 : upperRows q P g (s + l) = 0 := by
    rw [← Measure.measure_univ_eq_zero, upperRows_univ h hG hs hl hl1, hlt]; simp
  have k (T : ℝ) : condMean unitCoeff q P x - ∫ u, max (u - T) 0 ∂rowLaw unitCoeff P g x ≤ rankMean P.meas s (s + l) := by
    have k1 := level_sub_mean_le h hP hs hl hl1 T
    rw [h0, integral_zero_measure, add_zero, ← mul_sub] at k1
    have k2 := le_of_mul_le_mul_left k1 hl
    have i1 : Integrable (fun u => max (u - T) 0) (rowLaw unitCoeff P g x) := (iL.sub (integrable_const T)).pos_part
    have i2 : Integrable (fun u => T - u) (rowLaw unitCoeff P g x) := (integrable_const T).sub iL
    have e : ∫ u, max (T - u) 0 ∂rowLaw unitCoeff P g x = ∫ u, ((T - u) + max (u - T) 0) ∂rowLaw unitCoeff P g x := by
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only
      rcases le_total u T with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [e, integral_add i2 i1, integral_sub (integrable_const _) iL, ← h.condMean_eq] at k2
    simp only [integral_const, probReal_univ, one_smul] at k2
    linarith
  have lim : Tendsto (fun T : ℝ => ∫ u, max (u - T) 0 ∂rowLaw unitCoeff P g x) atTop (𝓝 (∫ _, (0 : ℝ) ∂rowLaw unitCoeff P g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => |u|) (Eventually.of_forall fun T => by fun_prop) ?_ iL.abs
      (ae_of_all _ fun u => ?_)
    · filter_upwards [eventually_ge_atTop 0] with T hT
      refine ae_of_all _ fun u => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self u]) (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop u] with T hT
      rw [max_eq_right (by linarith)]
  rw [integral_zero] at lim
  have := (lim.const_sub (condMean unitCoeff q P x))
  rw [sub_zero] at this
  exact le_of_tendsto' this k

/-- the exchange (sc:swap) integrated over the ranks above `s + m` -/
theorem row_mul_upperRows_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (hx : q.meas.real (Iic (x + Δ)) ≤ s + l) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {b : ℝ} (hAb : A ⊆ Ici b) (hBb : B ⊆ Iic b) :
    rowLaw unitCoeff P g x A * upperRows q P g (s + l) B ≤ ∫⁻ u in A, ENNReal.ofReal (Real.exp (-Δ * (u - b))) ∂P.meas := by
  have hG : HasGaussianMoment P.meas ∨ P = q := .inl hP
  have hs0 : 0 ≤ s := measureReal_nonneg.trans hs
  have hF : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp (-Δ * (u - b))) := by fun_prop
  calc _ = ∫⁻ w in Ioo (s + l) 1, rowLaw unitCoeff P g x A * rowLaw unitCoeff P g (q.meas.quantile w) B := by
        rw [upperRows_apply h _ hB, lintegral_const_mul]
        exact (Measure.measurable_coe hB).comp ((measurable_rowLaw _ _ h.measurable_right).comp (Measure.measurable_quantile _))
    _ ≤ ∫⁻ w in Ioo (s + l) 1, ∫⁻ u, A.indicator (fun u => ENNReal.ofReal (Real.exp (-Δ * (u - b)))) u ∂rowLaw unitCoeff P g (q.meas.quantile w) := by
        refine setLIntegral_mono' measurableSet_Ioo fun w hw => ?_
        rw [lintegral_indicator hA]
        exact h.swap_sets hG (lt_quantile_of_lt hx hw.1 hw.2).le hA hB hAb hBb hΔ
    _ = ∫⁻ u, A.indicator (fun u => ENNReal.ofReal (Real.exp (-Δ * (u - b)))) u ∂upperRows q P g (s + l) :=
        (lintegral_upperRows h _ (hF.indicator hA)).symm
    _ ≤ _ := by
        rw [← lintegral_indicator hA]
        exact lintegral_mono' (upperRows_le h (by linarith)) le_rfl

include hW in
/-- the cut of mass `m` for `m λ + ω` -/
theorem exists_cut (hlt : l < 1 - s) : ∃ t : ℝ, t ≤ P.meas.quantile (s + l) ∧
    (upperRows q P g (s + l)).real (Iic t) = l * (rowLaw unitCoeff P g x).real (Ici t) := by
  have hG : HasGaussianMoment P.meas ∨ P = q := .inl hP
  have hs0 : 0 ≤ s := measureReal_nonneg.trans hs
  have hp := h.isProbabilityMeasure_rowLaw hG x
  have hPv : P.meas ≪ volume := by
    rw [show P.meas = _ from hW]; exact tilted_absolutelyContinuous _ _
  have hac : rowLaw unitCoeff P g x ≪ volume := (tilted_absolutelyContinuous _ _).trans hPv
  have hu := upperRows_univ h hG hs hl hl1
  have hle := upperRows_le (P := P) h (r := s + l) (by linarith)
  have h1 (D : Set ℝ) (hD : IsUpperSet D) (hDm : MeasurableSet D) := row_add_upperRows_le h hG hs hl hl1 hD hDm
  set ω := upperRows q P g (s + l) with hω
  set lam := rowLaw unitCoeff P g x with hlam
  have hωf : IsFiniteMeasure ω := ⟨by rw [hu]; exact ENNReal.ofReal_lt_top⟩
  have h1s : 0 < 1 - s := by linarith
  set N := ENNReal.ofReal l • lam + ω with hN
  have hNf : IsFiniteMeasure N := ⟨by simp [hN]⟩
  have hNu : N univ = ENNReal.ofReal (1 - s) := by
    simp only [hN, add_apply, smul_apply, measure_univ, hu, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hl.le (by linarith)]; congr 1; ring
  have h0 : ENNReal.ofReal (1 - s) ≠ 0 := (ENNReal.ofReal_pos.2 h1s).ne'
  set M := (ENNReal.ofReal (1 - s))⁻¹ • N with hM
  have hMp : IsProbabilityMeasure M := ⟨by
    rw [hM, smul_apply, hNu, smul_eq_mul, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top]⟩
  have hNv : N ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    simp only [hN, add_apply, smul_apply, hac h0, smul_zero, zero_add]
    exact nonpos_iff_eq_zero.1 ((hle A).trans_eq (hPv h0))
  have hMs (t : ℝ) : M {t} = 0 := by rw [hM, smul_apply, hNv Real.volume_singleton, smul_zero]
  have hMr (A : Set ℝ) : M.real A = (1 - s)⁻¹ * N.real A := by
    rw [hM, measureReal_ennreal_smul_apply, ENNReal.toReal_inv, ENNReal.toReal_ofReal h1s.le]
  set t := M.quantile (l / (1 - s)) with ht
  have hc := Measure.cdf_quantile' M (t := l / (1 - s)) (by positivity) ((div_lt_one h1s).2 hlt) (hMs _)
  rw [← ht, cdf_eq_real, hMr] at hc
  have hNt : N.real (Iic t) = l := by field_simp at hc; exact hc
  have hNr (A : Set ℝ) : N.real A = l * lam.real A + ω.real A := by
    have : IsFiniteMeasure (ENNReal.ofReal l • lam) := ⟨by simp⟩
    rw [hN, measureReal_add_apply, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hl.le]
  refine ⟨t, ?_, ?_⟩
  · have h2 : N.real (Ioi t) ≤ P.meas.real (Ioi t) := ENNReal.toReal_mono (measure_ne_top _ _) (by
      simpa [hN] using h1 _ (IsUpperSet.Ioi t) measurableSet_Ioi)
    have h3 : N.real (Ioi t) = 1 - s - l := by
      rw [← compl_Iic, measureReal_compl measurableSet_Iic, hNt, Measure.real, hNu, ENNReal.toReal_ofReal h1s.le]
    have h4 : P.meas.real (Iic t) = 1 - P.meas.real (Ioi t) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]; ring
    -- the target charges every interval
    refine le_of_forall_lt fun y hy => ?_
    rw [Measure.lt_quantile_iff _ (by linarith) (by linarith), cdf_eq_real]
    have h5 : 0 < P.meas.real (Ioc y t) := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      refine ⟨pos_iff_ne_zero.2 fun h6 => ?_, measure_lt_top _ _⟩
      have := hW.volume_absolutelyContinuous_line h6
      rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
      linarith
    have h6 : P.meas.real (Iic t) = P.meas.real (Iic y) + P.meas.real (Ioc y t) := by
      have hdis : Disjoint (Iic y) (Ioc y t) := disjoint_left.2 fun z hz hz' => not_lt.2 hz hz'.1
      rw [← measureReal_union hdis measurableSet_Ioc, Iic_union_Ioc_eq_Iic hy.le]
    linarith
  · have h2 := hNr (Iic t)
    have h3 : lam.real (Ici t) = 1 - lam.real (Iic t) := by
      have e1 : lam.real (Ici t) = lam.real (Ioi t) := measureReal_congr ((Ioi_ae_eq_Ici' (hac Real.volume_singleton)).symm)
      rw [e1, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    rw [h3]; linarith

include hW in
/-- **Lemma B.1**, the second case, for a target with a potential and a Gaussian moment -/
theorem cross_mean_cases {c₀ : ℝ} (hc : c₀ ≤ (rowLaw unitCoeff P g x).real (Ici (condMean unitCoeff q P x))) (hc0 : 0 < c₀)
    {Δ : ℝ} (hΔ : 0 < Δ) (hx : q.meas.real (Iic (x + Δ)) - s ≤ l) (hlt : l < 1 - s)
    (ha : rankMean P.meas s (s + l) < condMean unitCoeff q P x) :
    c₀ ^ 2 * l ≤ expTail P.meas Δ (rankMean P.meas s (s + l)) ∨
      ∃ t ∈ Icc (rankMean P.meas s (s + l)) (P.meas.quantile (s + l)),
        condMean unitCoeff q P x - rankMean P.meas s (s + l) ≤ 8 / Δ * √(expTail P.meas (Δ / 2) t / l) := by
  have hG : HasGaussianMoment P.meas ∨ P = q := .inl hP
  have hs0 : 0 ≤ s := measureReal_nonneg.trans hs
  have hp := h.isProbabilityMeasure_rowLaw hG x
  have hx' : q.meas.real (Iic (x + Δ)) ≤ s + l := by linarith
  have hu := upperRows_univ h hG hs hl hl1
  have hle := upperRows_le (P := P) h (r := s + l) (by linarith)
  have hωf : IsFiniteMeasure (upperRows q P g (s + l)) := ⟨by rw [hu]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨t, ht1, ht2⟩ := exists_cut h hP hW hs hl hl1 hlt
  have iL : Integrable (fun y : ℝ => y) (rowLaw unitCoeff P g x) := (h.hasDerivAt_row hG x).1.integrable (by norm_num)
  have iω : Integrable (fun y : ℝ => y) (upperRows q P g (s + l)) :=
    (P.memLp_id.integrable (by norm_num) : Integrable (fun y : ℝ => y) P.meas).mono_measure hle
  have hlev := level_sub_mean_le h hP hs hl hl1 t
  have hBeq := h.condMean_eq x
  -- the exchange with an exponential weight at a level `t` below the outputs
  have sw (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) (b δ t' K : ℝ) (hAb : A ⊆ Ici b) (hBb : B ⊆ Iic b) (hδ : 0 ≤ δ)
      (hK : 0 ≤ K) (hAt : A ⊆ Ici t') (hw : ∀ u ∈ A, Real.exp (-Δ * (u - b)) ≤ K * Real.exp (-δ * (u - t'))) :
      (rowLaw unitCoeff P g x).real A * (upperRows q P g (s + l)).real B ≤ K * expTail P.meas δ t' := by
    have k := row_mul_upperRows_le h hP hs hl hl1 hΔ.le hx' hA hB hAb hBb
    have k2 : ∫⁻ u in A, ENNReal.ofReal (Real.exp (-Δ * (u - b))) ∂P.meas ≤ ENNReal.ofReal (K * expTail P.meas δ t') := by
      rw [ENNReal.ofReal_mul hK, ofReal_expTail _ hδ, ← lintegral_const_mul _ (by fun_prop)]
      refine (setLIntegral_mono' hA fun u hu => ?_).trans (lintegral_mono_set hAt)
      rw [← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (hw u hu)
    have k3 := k.trans k2
    rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (expTail_nonneg _ _ _))] at k3
    exact k3
  set a := rankMean P.meas s (s + l) with hadef
  set B := condMean unitCoeff q P x with hBdef
  set lam := rowLaw unitCoeff P g x with hlam
  set ω := upperRows q P g (s + l) with hω
  rcases lt_or_ge t a with hta | hta
  · left
    have k := sw (Ici a) (Iic t) measurableSet_Ici measurableSet_Iic t Δ a 1 (Ici_subset_Ici.2 hta.le) le_rfl hΔ.le zero_le_one le_rfl
      fun u (hu : a ≤ u) => by
        rw [one_mul, Real.exp_le_exp]; nlinarith
    rw [ht2, one_mul] at k
    have k1 : c₀ ≤ lam.real (Ici a) := hc.trans (measureReal_mono (Ici_subset_Ici.2 ha.le))
    have k2 : c₀ ≤ lam.real (Ici t) := k1.trans (measureReal_mono (Ici_subset_Ici.2 hta.le))
    calc c₀ ^ 2 * l = c₀ * (l * c₀) := by ring
      _ ≤ lam.real (Ici a) * (l * lam.real (Ici t)) := by gcongr
      _ ≤ _ := k
  · right
    refine ⟨t, ⟨hta, ht1⟩, ?_⟩
    set j := expTail P.meas (Δ / 2) t with hj
    have hj0 : 0 ≤ j := expTail_nonneg _ _ _
    set r := √(j / l) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = j / l := Real.sq_sqrt (by positivity)
    have hexp (D : ℝ) : Real.exp (-(Δ / 4) * D) ^ 2 = Real.exp (-(Δ / 2) * D) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have t1 (D : ℝ) (hD : 0 < D) : lam.real {u | D ≤ u - t} ≤ r * Real.exp (-(Δ / 4) * D) := by
      have e : {u | D ≤ u - t} = Ici (t + D) := by ext u; simp only [mem_ofPred_eq, mem_Ici]; constructor <;> intro h <;> linarith
      rw [e]
      have k := sw (Ici (t + D)) (Iic t) measurableSet_Ici measurableSet_Iic t (Δ / 2) t (Real.exp (-(Δ / 2) * D))
        (Ici_subset_Ici.2 (by linarith)) le_rfl (by positivity) (Real.exp_pos _).le (Ici_subset_Ici.2 (by linarith)) fun u (hu : t + D ≤ u) => by
          rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      rw [ht2, ← hj] at k
      have k1 : lam.real (Ici (t + D)) ≤ lam.real (Ici t) := measureReal_mono (Ici_subset_Ici.2 (by linarith))
      have k2 : l * lam.real (Ici (t + D)) ^ 2 ≤ Real.exp (-(Δ / 2) * D) * j := by
        refine le_trans ?_ k
        have : 0 ≤ lam.real (Ici (t + D)) := measureReal_nonneg
        calc _ = lam.real (Ici (t + D)) * (l * lam.real (Ici (t + D))) := by ring
          _ ≤ _ := by gcongr
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, hr2, hexp, div_mul_eq_mul_div, le_div_iff₀ hl]
      linarith
    have t2 (D : ℝ) (hD : 0 < D) : ω.real {u | D ≤ t - u} ≤ l * r * Real.exp (-(Δ / 4) * D) := by
      have e : {u | D ≤ t - u} = Iic (t - D) := by ext u; simp only [mem_ofPred_eq, mem_Iic]; constructor <;> intro h <;> linarith
      rw [e]
      have k := sw (Ici t) (Iic (t - D)) measurableSet_Ici measurableSet_Iic (t - D) (Δ / 2) t (Real.exp (-(Δ / 2) * D))
        (Ici_subset_Ici.2 (by linarith)) le_rfl (by positivity) (Real.exp_pos _).le le_rfl fun u (hu : t ≤ u) => by
          rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      rw [← hj] at k
      have k1 : ω.real (Iic (t - D)) ≤ l * lam.real (Ici t) := ht2 ▸ measureReal_mono (Iic_subset_Iic.2 (by linarith))
      have k0 : 0 ≤ ω.real (Iic (t - D)) := measureReal_nonneg
      have k2 : ω.real (Iic (t - D)) ^ 2 ≤ l * (Real.exp (-(Δ / 2) * D) * j) := by
        calc _ = ω.real (Iic (t - D)) * ω.real (Iic (t - D)) := by ring
          _ ≤ l * lam.real (Ici t) * ω.real (Iic (t - D)) := by gcongr
          _ = l * (lam.real (Ici t) * ω.real (Iic (t - D))) := by ring
          _ ≤ _ := by gcongr
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, mul_pow, hr2, hexp]
      refine k2.trans (le_of_eq ?_)
      field_simp
    have pos {κ : Measure ℝ} [IsFiniteMeasure κ] {φ : ℝ → ℝ} (hφ : Integrable φ κ) {K : ℝ} (hK : 0 ≤ K)
        (hb : ∫⁻ u, ENNReal.ofReal (φ u) ∂κ ≤ ENNReal.ofReal K) : ∫ u, max (φ u) 0 ∂κ ≤ K := by
      rw [← ENNReal.ofReal_le_ofReal_iff hK, ofReal_integral_eq_lintegral_ofReal hφ.pos_part (ae_of_all _ fun _ => le_max_right _ _)]
      refine (lintegral_congr fun u => ?_).trans_le hb
      rcases le_total (φ u) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
      · rw [max_eq_left h]
    have i1 : Integrable (fun u => u - t) lam := iL.sub (integrable_const t)
    have i2 : Integrable (fun u => t - u) ω := (integrable_const t).sub iω
    have i3 : Integrable (fun u => t - u) lam := (integrable_const t).sub iL
    have b1 := pos i1 (by positivity) (lintegral_le_of_exp_tail i1.aemeasurable hr0 (by positivity : 0 < Δ / 4) t1)
    have b2 := pos i2 (by positivity) (lintegral_le_of_exp_tail i2.aemeasurable (by positivity) (by positivity : 0 < Δ / 4) t2)
    have e : ∫ u, max (t - u) 0 ∂lam = t - B + ∫ u, max (u - t) 0 ∂lam := by
      have e1 : ∫ u, max (t - u) 0 ∂lam = ∫ u, ((t - u) + max (u - t) 0) ∂lam := by
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        simp only
        rcases le_total u t with h | h
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [e1, integral_add i3 i1.pos_part, integral_sub (integrable_const _) iL, ← hBeq]
      simp
    rw [e] at hlev
    have e3 : l * r / (Δ / 4) = l * (4 / Δ * r) := by field_simp
    have e4 : r / (Δ / 4) = 4 / Δ * r := by field_simp
    rw [e3] at b2; rw [e4] at b1
    have k : l * (B - a) ≤ l * (8 / Δ * r) := by
      have : l * ∫ u, max (u - t) 0 ∂lam ≤ l * (4 / Δ * r) := by gcongr
      have e5 : 8 / Δ * r = 4 / Δ * r + 4 / Δ * r := by ring
      rw [e5]; linarith
    exact le_of_mul_le_mul_left k hl

end

/-- **Lemma (sc:crosslemma)**, l. 13286–13300, with (sc:halfmass) for the same constant; for the targets of the text: `cross_mean_bound` -/
theorem loose_cross_mean_bound : ∃ c₀ > 0, ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p →
    ∀ τ : ℝ, 0 < τ → τ ^ 2 ≤ min 1 (totalVar p) → ∀ P q : PTwo ℝ, IsRescaled τ p P →
    (∀ f g, IsDualPair unitCoeff q P f g → ∀ x,
      c₀ ≤ (rowLaw unitCoeff P g x).real (Iic (condMean unitCoeff q P x)) ∧
      c₀ ≤ (rowLaw unitCoeff P g x).real (Ici (condMean unitCoeff q P x))) ∧
    ∀ x s Δ m : ℝ, q.meas.real (Iio x) ≤ s → s ≤ q.meas.real (Iic x) → 0 < Δ → 0 < m → m ≤ 1 - s →
      q.meas.real (Iic (x + Δ)) - s ≤ m →
      let a := rankMean P.meas s (s + m)
      let J (δ t : ℝ) : ℝ := ∫ u in Ici t, Real.exp (-δ * (u - t)) ∂P.meas
      (m = 1 - s → condMean unitCoeff q P x ≤ a) ∧
      (m < 1 - s → a < condMean unitCoeff q P x →
        c₀ ^ 2 * m ≤ J Δ a ∨
        ∃ t ∈ Icc a (P.meas.quantile (s + m)),
          condMean unitCoeff q P x - a ≤ 8 / Δ * √(J (Δ / 2) t / m)) := by
  obtain ⟨c₀, c, C, h0, -, -, H⟩ := loose_row
  refine ⟨c₀, h0, fun U p hU τ hτ _ P q hP => ?_⟩
  obtain ⟨hW, -, -⟩ := hU.rescaled hτ hP
  obtain ⟨hG, Hr⟩ := H U p hU τ hτ P hP
  have half (f g : ℝ → ℝ) (h : IsDualPair unitCoeff q P f g) (x : ℝ) := (Hr q f g h x).2.2.2.2.2.2
  refine ⟨half, fun x s Δ m hs _ hΔ hl hl1 hx => ?_⟩
  obtain ⟨f, g, h⟩ := exists_isDualPair unitCoeff q P
  exact ⟨fun e => condMean_le_rankMean h hG hs hl hl1 e, fun hlt ha =>
    cross_mean_cases h hG hW hs hl hl1 (half f g h x).2 h0 hΔ hx hlt ha⟩

end SGF.LimitText
