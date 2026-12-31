module
public import SinkhornGradientFlow.Flow.Support
public import SinkhornGradientFlow.Flow.ChangeTarget

/-! # Continuity of the conditional means in `L²`

(rowL2) of the manuscript (line 2792), for every target of finite second moment and with converging coefficients. The
proof differs from the manuscript, which uses Lemma 3.2 and a Gaussian moment: here the symmetrised entropy identity
bounds the distance of the lifted plans in total variation. The spaces of labels may vary along the filter, so the
statement also covers laws converging in `W₂`, coupled optimally to their limit. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the part of a law outside a ball, in `L²` -/
def tailNorm (ν : PTwo V) (R : ℝ) : ℝ := (eLpNorm ({y : V | R < ‖y‖}.indicator fun y => y) 2 ν.meas).toReal

theorem measurableSet_tail (R : ℝ) : MeasurableSet {y : V | R < ‖y‖} := measurableSet_lt measurable_const measurable_norm

theorem memLp_tail (ν : PTwo V) (R : ℝ) : MemLp ({y : V | R < ‖y‖}.indicator fun y => y) 2 ν.meas :=
  MemLp.indicator (measurableSet_tail R).nullMeasurableSet ν.memLp_id

theorem tendsto_tailNorm (ν : PTwo V) : Tendsto (tailNorm ν) atTop (𝓝 0) := by
  have key : Tendsto (fun R : ℝ => ∫⁻ y, ‖({y : V | R < ‖y‖}.indicator fun y => y) y‖ₑ ^ 2 ∂ν.meas) atTop (𝓝 0) := by
    have h0 : ∫⁻ _ : V, 0 ∂ν.meas = 0 := lintegral_zero
    rw [← h0]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun y => ‖y‖ₑ ^ 2)
      (.of_forall fun R => ((measurable_id.indicator (measurableSet_tail R)).eNorm.pow_const 2))
      (.of_forall fun R => ae_of_all _ fun y => ?_) ?_ (ae_of_all _ fun y => ?_)
    · by_cases hy : y ∈ {y : V | R < ‖y‖}
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]; simp
    · have := ν.memLp_id.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (f := fun y : V => y) aestronglyMeasurable_id] at this
      have h2 := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 this
      simpa using h2.ne
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖y‖] with R hR
      rw [indicator_of_notMem (by simpa using hR)]
      simp
  have h2 : Tendsto (fun R : ℝ => (∫⁻ y, ‖({y : V | R < ‖y‖}.indicator fun y => y) y‖ₑ ^ 2 ∂ν.meas) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have := key.ennrpow_const (1 / 2 : ℝ)
    simpa using this
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  refine h3.congr fun R => ?_
  rw [tailNorm, Function.comp_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (memLp_tail ν R).aestronglyMeasurable]
  simp

section estimate
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂}
  [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂]

/-- the symmetrised entropy of two lifted plans is at most this number -/
def transferBound (ε ε' : Coeff) (X X' : Lp V 2 l₁) (Y Y' : Lp V 2 l₂) : ℝ :=
  2 * (‖ε.1⁻¹ • X - ε'.1⁻¹ • X'‖ * ‖Y‖ + ‖ε'.1⁻¹ • X'‖ * ‖Y - Y'‖)

/-- quantitative dependence of the conditional mean on the positions of both labels and on the coefficient -/
theorem eLpNorm_condMean_sub_le (ε ε' : Coeff) (X X' : Lp V 2 l₁) (Y Y' : Lp V 2 l₂) {R δ : ℝ} (hR : 0 ≤ R)
    (hδ : 0 < δ) :
    eLpNorm (fun w => condMean ε (lawOf X) (lawOf Y) (X w) - condMean ε' (lawOf X') (lawOf Y') (X' w)) 2 l₁ ≤
      ENNReal.ofReal (‖Y - Y'‖ + 2 * tailNorm (lawOf Y) R +
        √(2 * R ^ 2 * (δ + transferBound ε ε' X X' Y Y' / (2 * δ)))) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε (lawOf X) (lawOf Y)
  obtain ⟨f', g', h'⟩ := exists_isDualPair ε' (lawOf X') (lawOf Y')
  have hX := measurePreserving_lawOf X
  have hX' := measurePreserving_lawOf X'
  have hY := measurePreserving_lawOf Y
  have hY' := measurePreserving_lawOf Y'
  have hs := h.measurable_label hX.measurable hY.measurable
  have hs' := h'.measurable_label hX'.measurable hY'.measurable
  have hc := h.isCoupling_label hX hY
  have hc' := h'.isCoupling_label hX' hY'
  set s := labelExp ε f g X Y
  set s' := labelExp ε' f' g' X' Y'
  -- the difference of the scaled dot products, tested against either plan
  have inn {γ : Measure (Ω₁ × Ω₂)} (hγ : IsCoupling γ l₁ l₂) :
      Integrable (fun z : Ω₁ × Ω₂ => ⟪X z.1, Y z.2⟫ / ε.1 - ⟪X' z.1, Y' z.2⟫ / ε'.1) γ ∧
      |∫ z, (⟪X z.1, Y z.2⟫ / ε.1 - ⟪X' z.1, Y' z.2⟫ / ε'.1) ∂γ| ≤ transferBound ε ε' X X' Y Y' / 2 := by
    have w {F : Lp V 2 l₁} {G : Lp V 2 l₂} : Integrable (fun z : Ω₁ × Ω₂ => ⟪F z.1, G z.2⟫) γ :=
      integrable_inner_of_memLp_two ((Lp.memLp F).comp_measurePreserving hγ.measurePreserving_fst)
        ((Lp.memLp G).comp_measurePreserving hγ.measurePreserving_snd)
    refine ⟨(w.div_const _).sub (w.div_const _), ?_⟩
    have e : ∫ z, (⟪X z.1, Y z.2⟫ / ε.1 - ⟪X' z.1, Y' z.2⟫ / ε'.1) ∂γ =
        ∫ z, ⟪(ε.1⁻¹ • X - ε'.1⁻¹ • X' : Lp V 2 l₁) z.1, Y z.2⟫ ∂γ +
          ∫ z, ⟪(ε'.1⁻¹ • X' : Lp V 2 l₁) z.1, (Y - Y' : Lp V 2 l₂) z.2⟫ ∂γ := by
      rw [← integral_add w w]
      refine integral_congr_ae ?_
      filter_upwards [hγ.measurePreserving_fst.quasiMeasurePreserving.ae (Lp.coeFn_sub (ε.1⁻¹ • X) (ε'.1⁻¹ • X')),
        hγ.measurePreserving_fst.quasiMeasurePreserving.ae (Lp.coeFn_smul ε.1⁻¹ X),
        hγ.measurePreserving_fst.quasiMeasurePreserving.ae (Lp.coeFn_smul ε'.1⁻¹ X'),
        hγ.measurePreserving_snd.quasiMeasurePreserving.ae (Lp.coeFn_sub Y Y')] with z w1 w2 w3 w4
      rw [w1, w4, Pi.sub_apply, w2, w3, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left]
      ring
    rw [e, transferBound, mul_div_cancel_left₀ _ two_ne_zero]
    exact (abs_add_le _ _).trans (add_le_add (abs_integral_inner_coupling_le hγ _ _)
      (abs_integral_inner_coupling_le hγ _ _))
  obtain ⟨j1, j2, j3⟩ := h.label_transfer h' hX hY hX' hY' (fun z => rfl) (inn hc).1 (inn hc').1
  have tv : ∫ z, |Real.exp (s z) - Real.exp (s' z)| ∂(l₁.prod l₂) ≤
      δ + transferBound ε ε' X X' Y Y' / (2 * δ) := by
    refine (integral_abs_exp_sub_le hs hc hs' hc' j1 j2 hδ).trans ?_
    rw [j3]
    have c1 := (le_abs_self _).trans (inn hc).2
    have c2 := (neg_le_abs _).trans (inn hc').2
    gcongr
    linarith
  -- split `Y` at the radius `R`
  have hYm := hY.measurable
  set T : V → V := {y : V | R < ‖y‖}.indicator fun y => y with hT
  have hTm : Measurable T := measurable_id.indicator (measurableSet_tail R)
  set B : V → V := fun y => y - T y with hB
  have hBm : Measurable B := measurable_id.sub hTm
  have hBR (y : V) : ‖B y‖ ≤ R := by
    by_cases hy : y ∈ {y : V | R < ‖y‖}
    · simp only [hB, hT]; rw [indicator_of_mem hy]; simpa using hR
    · simp only [hB, hT]; rw [indicator_of_notMem hy]; simpa using hy
  have hT2 : MemLp (T ∘ Y) 2 l₂ := (memLp_tail (lawOf Y) R).comp_measurePreserving hY
  have hTn : eLpNorm (T ∘ Y) 2 l₂ = ENNReal.ofReal (tailNorm (lawOf Y) R) := by
    rw [eLpNorm_comp_measurePreserving hTm.aestronglyMeasurable hY, tailNorm,
      ENNReal.ofReal_toReal (memLp_tail (lawOf Y) R).eLpNorm_ne_top]
  have hBi : Integrable (B ∘ Y) l₂ :=
    Integrable.of_bound (hBm.comp hYm).aestronglyMeasurable R (ae_of_all _ fun v => hBR _)
  have hTi : Integrable (T ∘ Y) l₂ := hT2.integrable (by norm_num)
  -- the four parts of the difference
  have n1 : eLpNorm (rowMean l₂ s (T ∘ Y)) 2 l₁ ≤ ENNReal.ofReal (tailNorm (lawOf Y) R) :=
    hTn ▸ eLpNorm_rowMean_le hs hc (hTm.comp hYm)
  have n2 : eLpNorm (rowMean l₂ s' (T ∘ Y)) 2 l₁ ≤ ENNReal.ofReal (tailNorm (lawOf Y) R) :=
    hTn ▸ eLpNorm_rowMean_le hs' hc' (hTm.comp hYm)
  have n3 : eLpNorm (rowMean l₂ s' (Y - Y' : Lp V 2 l₂)) 2 l₁ ≤ ENNReal.ofReal ‖Y - Y'‖ :=
    eLpNorm_eq_ofReal_norm (Y - Y') ▸ eLpNorm_rowMean_le hs' hc' (Lp.stronglyMeasurable _).measurable
  have n4 : eLpNorm (fun u => rowMean l₂ s (B ∘ Y) u - rowMean l₂ s' (B ∘ Y) u) 2 l₁ ≤
      ENNReal.ofReal √(2 * R ^ 2 * (δ + transferBound ε ε' X X' Y Y' / (2 * δ))) := by
    have hm : Measurable fun u => rowMean l₂ s (B ∘ Y) u - rowMean l₂ s' (B ∘ Y) u :=
      (measurable_rowMean hs (hBm.comp hYm)).sub (measurable_rowMean hs' (hBm.comp hYm))
    have h1 := (lintegral_enorm_rowMean_sub_sq_le hs hc hs' hc' (hBm.comp hYm) (fun v => hBR (Y v))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left tv (by positivity)))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm.aestronglyMeasurable,
      Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg _ (by norm_num)]
    · simpa using ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · have := integral_nonneg (μ := l₁.prod l₂) fun z => abs_nonneg (Real.exp (s z) - Real.exp (s' z))
      exact mul_nonneg (by positivity) (this.trans tv)
  have split : (fun w => condMean ε (lawOf X) (lawOf Y) (X w) - condMean ε' (lawOf X') (lawOf Y') (X' w)) =ᵐ[l₁]
      (rowMean l₂ s' (Y - Y' : Lp V 2 l₂) + (rowMean l₂ s (T ∘ Y) - rowMean l₂ s' (T ∘ Y))) +
        fun u => rowMean l₂ s (B ∘ Y) u - rowMean l₂ s' (B ∘ Y) u := by
    filter_upwards [h.rowMean_label hX hY, h'.rowMean_label hX' hY', ae_integrable_row hs hc (hTm.comp hYm) hTi,
      ae_integrable_row hs' hc' (hTm.comp hYm) hTi, ae_integrable_row hs hc (hBm.comp hYm) hBi,
      ae_integrable_row hs' hc' (hBm.comp hYm) hBi, ae_integrable_row hs' hc' hYm ((Lp.memLp Y).integrable (by norm_num)),
      ae_integrable_row hs' hc' hY'.measurable ((Lp.memLp Y').integrable (by norm_num))]
      with u w1 w2 w3 w4 w5 w6 w7 w8
    have a1 : rowMean l₂ s Y u = rowMean l₂ s (T ∘ Y) u + rowMean l₂ s (B ∘ Y) u := by
      rw [rowMean, rowMean, rowMean, ← integral_add w3 w5]
      exact integral_congr_ae (ae_of_all _ fun v => by simp [hB, ← smul_add])
    have a2 : rowMean l₂ s' Y u = rowMean l₂ s' (T ∘ Y) u + rowMean l₂ s' (B ∘ Y) u := by
      rw [rowMean, rowMean, rowMean, ← integral_add w4 w6]
      exact integral_congr_ae (ae_of_all _ fun v => by simp [hB, ← smul_add])
    have a3 : rowMean l₂ s' (Y - Y' : Lp V 2 l₂) u = rowMean l₂ s' Y u - rowMean l₂ s' Y' u := by
      rw [rowMean, rowMean, rowMean, ← integral_sub w7 w8]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub Y Y'] with v hv
      rw [hv, Pi.sub_apply, smul_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [← w1, ← w2, a3, a1, a2]
    abel
  have ht0 : 0 ≤ tailNorm (lawOf Y) R := ENNReal.toReal_nonneg
  rw [eLpNorm_congr_ae split, ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _),
    ENNReal.ofReal_add (norm_nonneg _) (by positivity), two_mul, ENNReal.ofReal_add ht0 ht0]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ((eLpNorm_add_le (by norm_num)).trans
    (add_le_add n3 ((eLpNorm_sub_le (by norm_num)).trans (add_le_add n1 n2)))) n4)

end estimate

/-- **(rowL2)**: if the positions of both labels converge in `L²` and the coefficients converge, then the conditional
means at the positions converge in `L²`. The spaces of labels may depend on the index. -/
theorem tendsto_eLpNorm_condMean_sub {ι : Type*} {L : Filter ι} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)] {l₁ : ∀ i, Measure (Ω₁ i)} {l₂ : ∀ i, Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (l₁ i)] [∀ i, IsProbabilityMeasure (l₂ i)] {ε : Coeff} {εn : ι → Coeff}
    (hε : Tendsto εn L (𝓝 ε)) {q ν : PTwo V} {X X' : ∀ i, Lp V 2 (l₁ i)} {Y Y' : ∀ i, Lp V 2 (l₂ i)}
    (hX : ∀ i, lawOf (X i) = q) (hY : ∀ i, lawOf (Y i) = ν) (dX : Tendsto (fun i => ‖X i - X' i‖) L (𝓝 0))
    (dY : Tendsto (fun i => ‖Y i - Y' i‖) L (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun w => condMean ε q ν (X i w) -
      condMean (εn i) (lawOf (X' i)) (lawOf (Y' i)) (X' i w)) 2 (l₁ i)) L (𝓝 0) := by
  set cX := √(∫ x, ‖x‖ ^ 2 ∂q.meas)
  set cY := √(∫ x, ‖x‖ ^ 2 ∂ν.meas)
  have nX (i) : ‖X i‖ = cX := by
    rw [← Real.sqrt_sq (norm_nonneg (X i)), norm_sq_eq_integral_lawOf, hX]
  have nY (i) : ‖Y i‖ = cY := by
    rw [← Real.sqrt_sq (norm_nonneg (Y i)), norm_sq_eq_integral_lawOf, hY]
  have hinv : Tendsto (fun i => (εn i).1⁻¹) L (𝓝 ε.1⁻¹) :=
    ((continuous_subtypeVal.tendsto ε).comp hε).inv₀ ε.2.ne'
  -- the entropy bound tends to zero
  set b : ι → ℝ := fun i => 2 * ((|ε.1⁻¹ - (εn i).1⁻¹| * cX + (εn i).1⁻¹ * ‖X i - X' i‖) * cY +
    (εn i).1⁻¹ * (cX + ‖X i - X' i‖) * ‖Y i - Y' i‖) with hb
  have hb0 : Tendsto b L (𝓝 0) := by
    have h1 : Tendsto (fun i => |ε.1⁻¹ - (εn i).1⁻¹|) L (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := ε.1⁻¹)).sub hinv).abs
    have := ((((h1.mul_const cX).add (hinv.mul dX)).mul_const cY).add
      ((hinv.mul (dX.const_add cX)).mul dY)).const_mul 2
    simpa using this
  have hle (i) : transferBound ε (εn i) (X i) (X' i) (Y i) (Y' i) ≤ b i := by
    have hp : 0 < (εn i).1⁻¹ := inv_pos.2 (εn i).2
    have h1 : ‖ε.1⁻¹ • X i - (εn i).1⁻¹ • X' i‖ ≤ |ε.1⁻¹ - (εn i).1⁻¹| * cX + (εn i).1⁻¹ * ‖X i - X' i‖ := by
      have : ε.1⁻¹ • X i - (εn i).1⁻¹ • X' i = (ε.1⁻¹ - (εn i).1⁻¹) • X i + (εn i).1⁻¹ • (X i - X' i) := by
        rw [sub_smul, smul_sub]; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, nX, Real.norm_eq_abs, Real.norm_of_nonneg hp.le]
    have h2 : ‖(εn i).1⁻¹ • X' i‖ ≤ (εn i).1⁻¹ * (cX + ‖X i - X' i‖) := by
      rw [norm_smul, Real.norm_of_nonneg hp.le, ← nX i]
      gcongr
      have := norm_sub_le (X i) (X i - X' i)
      rwa [sub_sub_cancel] at this
    rw [transferBound, nY]
    simp only [hb]
    gcongr
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨η', h0, h1⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' ≤ η := by
    rcases eq_or_ne η ⊤ with rfl | h
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' h, ENNReal.ofReal_toReal_le⟩
  obtain ⟨R, hR1, hR0⟩ := (((tendsto_tailNorm ν).eventually (gt_mem_nhds (by positivity : 0 < η' / 8))).and
    (eventually_ge_atTop 0)).exists
  set δ := (η' / 4) ^ 2 / (4 * R ^ 2 + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hb0.eventually (gt_mem_nhds (by positivity : 0 < 2 * δ ^ 2)),
    dY.eventually (gt_mem_nhds (by positivity : 0 < η' / 4))] with i i1 i2
  refine le_trans ?_ h1
  have key := eLpNorm_condMean_sub_le ε (εn i) (X i) (X' i) (Y i) (Y' i) hR0 hδ0
  simp only [hX, hY] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 : √(2 * R ^ 2 * (δ + transferBound ε (εn i) (X i) (X' i) (Y i) (Y' i) / (2 * δ))) ≤ η' / 4 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 : transferBound ε (εn i) (X i) (X' i) (Y i) (Y' i) / (2 * δ) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hle i]
    calc _ ≤ 2 * R ^ 2 * (δ + δ) := by gcongr
      _ = 4 * R ^ 2 * δ := by ring
      _ ≤ (4 * R ^ 2 + 1) * δ := by nlinarith
      _ = (η' / 4) ^ 2 := by rw [hδ]; field_simp
  linarith

section fixed
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- the cross mean is continuous on the space of labels, for every target of finite second moment -/
theorem continuous_condMeanLp (ε : Coeff) (ν : PTwo V) : Continuous (condMeanLp ε ν : Lp V 2 P → Lp V 2 P) := by
  have hid : MemLp (fun y : V => y) 2 ν.meas := ν.memLp_id
  have hl : lawOf (hid.toLp _) = ν :=
    PTwo.ext_meas ((lawOf_meas _).trans ((Measure.map_congr hid.coeFn_toLp).trans Measure.map_id))
  refine continuous_iff_continuousAt.2 fun X => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h := tendsto_eLpNorm_condMean_sub (L := 𝓝 X) (l₁ := fun _ => P) (l₂ := fun _ => ν.meas) (ε := ε)
    (εn := fun _ => ε) tendsto_const_nhds (X := fun _ => X) (X' := fun Z => Z) (Y := fun _ => hid.toLp _)
    (Y' := fun _ => hid.toLp _) (fun _ => rfl) (fun _ => hl)
    (by simpa using (tendsto_const_nhds (x := X)).sub (tendsto_id (x := 𝓝 X)) |>.norm) (by simp)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h2.congr fun Z => ?_
  rw [Function.comp_apply, norm_sub_rev, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (condMeanLp ε ν X) (condMeanLp ε ν Z), coeFn_condMeanLp ε ν X,
    coeFn_condMeanLp ε ν Z] with w w1 w2 w3
  rw [w1, Pi.sub_apply, w2, w3, hl]

/-- the self mean is continuous on the space of labels -/
theorem continuous_selfMean (ε : Coeff) : Continuous fun X : Lp V 2 P => condMeanLp ε (lawOf X) X := by
  refine continuous_iff_continuousAt.2 fun X => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hd : Tendsto (fun Z : Lp V 2 P => ‖X - Z‖) (𝓝 X) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := X)).sub (tendsto_id (x := 𝓝 X))).norm
  have h := tendsto_eLpNorm_condMean_sub (L := 𝓝 X) (l₁ := fun _ => P) (l₂ := fun _ => P) (ε := ε)
    (εn := fun _ => ε) tendsto_const_nhds (X := fun _ => X) (X' := fun Z => Z) (Y := fun _ => X)
    (Y' := fun Z => Z) (fun _ => rfl) (fun _ => rfl) hd hd
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h2.congr fun Z => ?_
  rw [Function.comp_apply, norm_sub_rev, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (condMeanLp ε (lawOf X) X) (condMeanLp ε (lawOf Z) Z),
    coeFn_condMeanLp ε (lawOf X) X, coeFn_condMeanLp ε (lawOf Z) Z] with w w1 w2 w3
  rw [w1, Pi.sub_apply, w2, w3]

/-- the velocity is a continuous field on the space of labels -/
theorem continuous_drift (ε : Coeff) (p : PTwo V) : Continuous (drift ε p : Lp V 2 P → Lp V 2 P) :=
  (continuous_condMeanLp ε p).sub (continuous_selfMean ε)

end fixed
end SGF
