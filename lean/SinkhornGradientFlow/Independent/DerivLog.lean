module
public import SinkhornGradientFlow.Independent.KarlinMcGregor

/-! # The derivative of the logarithm of the determinant quotient (N243, manuscript l. 11253–11274)

The integrability of `H` comes from the upper bound of `D`, the quadratic
lower bound and the second moments of the bridges -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ}

theorem memLp_eval_free (i : Fin l) (t : I) : MemLp (fun w : Fin l → C(I, ℝ) => w i t) 2 (freeLaw l) := by
  have one : MemLp (fun v : C(I, ℝ) => v t) 2 standardBrownianBridgeMeasure := by
    have h := hasLaw_eval_standardBrownianBridgeMeasure t
    have g := memLp_id_gaussianReal' (μ := 0) (v := unitInterval.toNNReal t * unitInterval.toNNReal (unitInterval.symm t)) 2 (by norm_num)
    rw [← h.map_eq] at g
    exact (memLp_map_measure_iff g.aestronglyMeasurable h.aemeasurable).1 g
  exact one.comp_measurePreserving (measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) i)

theorem integral_sq_eval_free (i : Fin l) (t : I) : ∫ w, (w i t) ^ 2 ∂freeLaw l = t * (1 - t) := by
  have mp := measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) i
  have m : AEStronglyMeasurable (fun v : C(I, ℝ) => (v t) ^ 2) standardBrownianBridgeMeasure :=
    ((ContinuousMap.measurable_eval t).pow_const 2).aestronglyMeasurable
  have a : ∫ w, (w i t) ^ 2 ∂freeLaw l = ∫ v, (v t) ^ 2 ∂standardBrownianBridgeMeasure := by
    rw [← mp.map_eq] at m ⊢
    exact (integral_map mp.measurable.aemeasurable m).symm
  rw [a, ← variance_eval_standardBrownianBridgeMeasure t,
    variance_of_integral_eq_zero (ContinuousMap.measurable_eval t).aemeasurable
      (integral_eval_standardBrownianBridgeMeasure t)]

theorem integrable_sq_prod (i : Fin l) :
    Integrable (fun p : I × (Fin l → C(I, ℝ)) => (p.2 i p.1) ^ 2) (volume.prod (freeLaw l)) := by
  have c : Continuous fun p : I × (Fin l → C(I, ℝ)) => (p.2 i p.1) ^ 2 :=
    (continuous_eval.comp (((continuous_apply i).comp continuous_snd).prodMk continuous_fst)).pow 2
  refine (integrable_prod_iff c.aestronglyMeasurable).2 ⟨.of_forall fun t => (memLp_eval_free i t).integrable_sq, ?_⟩
  have e : (fun t : I => ∫ w, ‖(w i t) ^ 2‖ ∂freeLaw l) = fun t : I => (t : ℝ) * (1 - t) := by
    funext t
    simp only [Real.norm_eq_abs, abs_pow, sq_abs]
    exact integral_sq_eval_free i t
  rw [e]
  exact (by fun_prop : Continuous fun t : I => (t : ℝ) * (1 - t)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integrable_cond {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : μ s ≠ 0) {f : α → ℝ}
    (hf : Integrable f μ) : Integrable f (ProbabilityTheory.cond μ s) :=
  (hf.restrict (s := s)).smul_measure (ENNReal.inv_ne_top.2 hs)

theorem integrable_prod_cond {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} [SFinite ν]
    {μ : Measure β} [SFinite μ] {s : Set β} (hs : μ s ≠ 0) {f : α × β → ℝ} (hf : Integrable f (ν.prod μ)) :
    Integrable f (ν.prod (ProbabilityTheory.cond μ s)) := by
  rw [ProbabilityTheory.cond, Measure.prod_smul_right]
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 hs)
  have e : ν.prod (μ.restrict s) = (ν.prod μ).restrict (univ ×ˢ s) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e]
  exact hf.restrict

theorem IsInsertion.strictMono {X Y : Fin l → ℝ} {X' Y' : Fin (l + 1) → ℝ} (h : IsInsertion X Y X' Y') :
    StrictMono X ∧ StrictMono Y := by
  obtain ⟨hX, hY, ⟨i, ei⟩, j, ej⟩ := h
  exact ⟨ei ▸ hX.comp (Fin.strictMono_succAbove i), ej ▸ hY.comp (Fin.strictMono_succAbove j)⟩

section potential
variable {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y : Fin l → ℝ} (hX : StrictMono X)
  (hY : StrictMono Y)

theorem abs_potential_le (hD : IsBridgePotential C D) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |D τ x| ≤ |C| * (1 + x ^ 2) := by
  have s : (1 : ℝ) ≤ 1 + x ^ 2 := le_add_of_nonneg_right (sq_nonneg x)
  have c : C * (1 + x ^ 2) ≤ |C| * (1 + x ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [hD.ge_sq τ hτ x]
  · refine (hD.le τ hτ x).trans (le_trans ?_ (mul_le_mul_of_nonneg_left s (abs_nonneg C)))
    rw [mul_one]; exact le_abs_self C

theorem abs_potential_pathAt_le (hD : IsBridgePotential C D) (X Y : Fin l → ℝ) (w : Fin l → C(I, ℝ)) (t : I)
    (i : Fin l) : |D t (pathAt X Y w t i)| ≤ |C| * (1 + 2 * (|X i| + |Y i|) ^ 2 + 2 * (w i t) ^ 2) := by
  refine (abs_potential_le hD t.2 _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
  have a : |(1 - (t : ℝ)) * Y i + t * X i| ≤ |X i| + |Y i| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 t.2.2), abs_of_nonneg t.2.1, add_comm]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) t.2.2)
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith [t.2.1]))
  have b := sq_le_sq' (abs_le.1 a).1 (abs_le.1 a).2
  have e : pathAt X Y w t i = ((1 - (t : ℝ)) * Y i + t * X i) + w i t := rfl
  rw [e]
  nlinarith [sq_nonneg ((1 - (t : ℝ)) * Y i + t * X i - w i t)]

theorem continuous_potential_joint (hD : IsBridgePotential C D) (X Y : Fin l → ℝ) (i : Fin l) :
    Continuous fun p : I × (Fin l → C(I, ℝ)) => D p.1 (pathAt X Y p.2 p.1 i) :=
  (continuous_potential_path hD.continuousOn Y i).comp
    (by fun_prop : Continuous fun p : I × (Fin l → C(I, ℝ)) => ((X, p.2), p.1))

theorem integrable_potential_prod (hD : IsBridgePotential C D) (X Y : Fin l → ℝ) (i : Fin l) :
    Integrable (fun p : I × (Fin l → C(I, ℝ)) => D p.1 (pathAt X Y p.2 p.1 i)) (volume.prod (freeLaw l)) := by
  have g : Integrable (fun p : I × (Fin l → C(I, ℝ)) =>
      |C| * (1 + 2 * (|X i| + |Y i|) ^ 2 + 2 * (p.2 i p.1) ^ 2)) (volume.prod (freeLaw l)) :=
    ((integrable_const _).add ((integrable_sq_prod i).const_mul 2)).const_mul _
  refine g.mono' (continuous_potential_joint hD X Y i).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact abs_potential_pathAt_le hD X Y p.2 p.1 i

theorem integrable_potential_eval (hD : IsBridgePotential C D) (X Y : Fin l → ℝ) (i : Fin l) (t : I) :
    Integrable (fun w => D t (pathAt X Y w t i)) (freeLaw l) := by
  have g : Integrable (fun w : Fin l → C(I, ℝ) => |C| * (1 + 2 * (|X i| + |Y i|) ^ 2 + 2 * (w i t) ^ 2))
      (freeLaw l) := ((integrable_const _).add ((memLp_eval_free i t).integrable_sq.const_mul 2)).const_mul _
  refine g.mono' ((continuous_potential_joint hD X Y i).comp
    (continuous_const.prodMk continuous_id : Continuous fun w : Fin l → C(I, ℝ) => (t, w))).aestronglyMeasurable
    (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  exact abs_potential_pathAt_le hD X Y w t i

include hD hX hY

theorem measure_ordered_ne_zero : freeLaw l (ordered X Y) ≠ 0 := (karlin_mcgregor hD hX hY).2.1.ne'

theorem isProbabilityMeasure_orderedLaw : IsProbabilityMeasure (orderedLaw X Y) :=
  cond_isProbabilityMeasure (measure_ordered_ne_zero hD hX hY)

theorem integrable_orderedLaw_eval (i : Fin l) (t : I) :
    Integrable (fun w => D t (pathAt X Y w t i)) (orderedLaw X Y) :=
  integrable_cond (measure_ordered_ne_zero hD hX hY) (integrable_potential_eval hD X Y i t)

theorem integrable_orderedLaw_prod (i : Fin l) :
    Integrable (fun p : I × (Fin l → C(I, ℝ)) => D p.1 (pathAt X Y p.2 p.1 i)) (volume.prod (orderedLaw X Y)) :=
  integrable_prod_cond (measure_ordered_ne_zero hD hX hY) (integrable_potential_prod hD X Y i)

theorem integrable_pathH_orderedLaw : Integrable (pathH D X Y) (orderedLaw X Y) := by
  have := isProbabilityMeasure_orderedLaw hD hX hY
  exact (integrable_finsetSum _ fun i _ => integrable_orderedLaw_prod hD hX hY i).integral_prod_right

omit hX hY in
theorem continuous_pathH_paths (X Y : Fin l → ℝ) : Continuous (pathH D X Y) :=
  (continuous_pathH hD.continuousOn Y).comp
    (continuous_const.prodMk continuous_id : Continuous fun w : Fin l → C(I, ℝ) => (X, w))

omit hX hY in
theorem exp_le_of_mem (X Y : Fin l → ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (w) :
    θ * pathH D X Y w ≤ |(l : ℝ) * C| := by
  refine (mul_le_mul_of_nonneg_left (pathH_le hD.continuousOn hD.le X Y w) hθ.1).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hθ.1).trans (mul_le_of_le_one_left (abs_nonneg _) hθ.2)

theorem integrable_exp_orderedLaw {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun w => Real.exp (θ * pathH D X Y w)) (orderedLaw X Y) := by
  have := isProbabilityMeasure_orderedLaw hD hX hY
  refine (integrable_const (Real.exp |(l : ℝ) * C|)).mono'
    (Real.continuous_exp.comp ((continuous_pathH_paths hD X Y).const_mul θ)).aestronglyMeasurable
    (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 (exp_le_of_mem hD X Y hθ w)

/-- `Z(θ)` -/
theorem detRatio_eq {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    detRatio (scaled θ D) (List.ofFn X) (List.ofFn Y) = ∫ w, Real.exp (θ * pathH D X Y w) ∂orderedLaw X Y :=
  ((karlin_mcgregor hD hX hY).2.2 θ hθ).2.2.2

theorem integral_exp_orderedLaw_pos {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    0 < ∫ w, Real.exp (θ * pathH D X Y w) ∂orderedLaw X Y := by
  have := isProbabilityMeasure_orderedLaw hD hX hY
  exact integral_exp_pos (integrable_exp_orderedLaw hD hX hY hθ)

/-- differentiation of `Z` -/
theorem hasDerivWithinAt_expInt {θ0 : ℝ} (hθ : θ0 ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun θ => ∫ w, Real.exp (θ * pathH D X Y w) ∂orderedLaw X Y)
      (∫ w, pathH D X Y w * Real.exp (θ0 * pathH D X Y w) ∂orderedLaw X Y) (Icc 0 1) θ0 := by
  have := isProbabilityMeasure_orderedLaw hD hX hY
  set μ := orderedLaw X Y with hμ
  set H := pathH D X Y with hH
  set K := Real.exp |(l : ℝ) * C| with hK
  have iH : Integrable H μ := integrable_pathH_orderedLaw hD hX hY
  have ie (θ : ℝ) (h : θ ∈ Icc (0 : ℝ) 1) : Integrable (fun w => Real.exp (θ * H w)) μ :=
    integrable_exp_orderedLaw hD hX hY h
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ev : ∀ᶠ θ in 𝓝[Icc 0 1 \ {θ0}] θ0, θ ∈ Icc (0 : ℝ) 1 :=
    eventually_nhdsWithin_of_forall fun θ h => h.1
  have lim : Tendsto (fun θ => ∫ w, slope (fun θ => Real.exp (θ * H w)) θ0 θ ∂μ) (𝓝[Icc 0 1 \ {θ0}] θ0)
      (𝓝 (∫ w, H w * Real.exp (θ0 * H w) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => |H w| * K) (ev.mono fun θ h => ?_)
      (ev.mono fun θ h => .of_forall fun w => ?_) (iH.abs.mul_const _) (.of_forall fun w => ?_)
    · simp only [slope_def_field]
      exact (((ie θ h).sub (ie θ0 hθ)).div_const _).aestronglyMeasurable
    · have lip := (convex_Iic |(l : ℝ) * C|).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.exp) (f' := Real.exp) (C := K) (x := θ0 * H w) (y := θ * H w)
        (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
        (fun t ht => by rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_exp.2 ht)
        (exp_le_of_mem hD X Y hθ w) (exp_le_of_mem hD X Y h w)
      rw [slope_def_field, norm_div]
      refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) (lip.trans_eq ?_)
      rw [← sub_mul, norm_mul, Real.norm_eq_abs (H w)]
      ring
    · have d : HasDerivAt (fun θ => Real.exp (θ * H w)) (Real.exp (θ0 * H w) * H w) θ0 := by
        have i : HasDerivAt (fun θ => θ * H w) (H w) θ0 := by
          simpa using (hasDerivAt_id θ0).mul_const (H w)
        exact i.exp
      rw [mul_comm (H w)]
      exact (hasDerivAt_iff_tendsto_slope.1 d).mono_left (nhdsWithin_mono _ fun θ h => h.2)
  refine lim.congr' (ev.mono fun θ h => ?_)
  simp only [slope_def_field]
  rw [integral_div, integral_sub (ie θ h) (ie θ0 hθ)]

theorem isProbabilityMeasure_tiltedLaw {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (tiltedLaw D θ X Y) := by
  have := isProbabilityMeasure_orderedLaw hD hX hY
  exact isProbabilityMeasure_tilted (integrable_exp_orderedLaw hD hX hY hθ)

/-- the density of `P_θ` with respect to `P_0` is bounded -/
theorem tilted_density_bound {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : ∃ K : ℝ, ∀ w,
    ‖Real.exp (θ * pathH D X Y w) / ∫ v, Real.exp (θ * pathH D X Y v) ∂orderedLaw X Y‖ ≤ K := by
  have p := integral_exp_orderedLaw_pos hD hX hY hθ
  refine ⟨Real.exp |(l : ℝ) * C| / ∫ v, Real.exp (θ * pathH D X Y v) ∂orderedLaw X Y, fun w => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le p.le)]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (exp_le_of_mem hD X Y hθ w)) p.le

theorem integrable_tiltedLaw {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {g : (Fin l → C(I, ℝ)) → ℝ}
    (hg : Integrable g (orderedLaw X Y)) : Integrable g (tiltedLaw D θ X Y) := by
  rw [tiltedLaw, integrable_tilted_iff (integrable_exp_orderedLaw hD hX hY hθ)]
  refine hg.bdd_mul (c := Real.exp |(l : ℝ) * C|)
    (Real.continuous_exp.comp ((continuous_pathH_paths hD X Y).const_mul θ)).aestronglyMeasurable
    (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 (exp_le_of_mem hD X Y hθ w)

theorem integrable_tiltedLaw_prod {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {g : I × (Fin l → C(I, ℝ)) → ℝ}
    (hg : Integrable g (volume.prod (orderedLaw X Y))) : Integrable g (volume.prod (tiltedLaw D θ X Y)) := by
  have := isProbabilityMeasure_orderedLaw hD hX hY
  obtain ⟨K, hK⟩ := tilted_density_bound hD hX hY hθ
  set d : (Fin l → C(I, ℝ)) → ℝ := fun w =>
    Real.exp (θ * pathH D X Y w) / ∫ v, Real.exp (θ * pathH D X Y v) ∂orderedLaw X Y with hd
  have md : Measurable d :=
    ((Real.continuous_exp.comp ((continuous_pathH_paths hD X Y).const_mul θ)).measurable).div_const _
  have d0 (w) : 0 ≤ d w := div_nonneg (Real.exp_pos _).le (integral_exp_orderedLaw_pos hD hX hY hθ).le
  have e : tiltedLaw D θ X Y = (orderedLaw X Y).withDensity fun w => ENNReal.ofReal (d w) := rfl
  rw [e, prod_withDensity_right md.ennreal_ofReal,
    integrable_withDensity_iff (f := fun p : I × (Fin l → C(I, ℝ)) => ENNReal.ofReal (d p.2))
      (md.comp measurable_snd).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (hg.bdd_mul (c := K) (md.comp measurable_snd).aestronglyMeasurable
    (.of_forall fun p => hK p.2)).congr (.of_forall fun p => ?_)
  change d p.2 * g p = g p * (ENNReal.ofReal (d p.2)).toReal
  rw [ENNReal.toReal_ofReal (d0 p.2), mul_comm]

theorem integrable_pathH_tilted {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : Integrable (pathH D X Y) (tiltedLaw D θ X Y) :=
  integrable_tiltedLaw hD hX hY hθ (integrable_pathH_orderedLaw hD hX hY)

theorem integrable_countLaw {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (τ : I) : Integrable (D τ) (countLaw D θ X Y τ) := by
  have mD : Continuous (D τ) :=
    hD.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨τ.2, mem_univ _⟩
  rw [countLaw]
  refine integrable_finsetSum_measure.2 fun i _ => ?_
  have m : Measurable fun w : Fin l → C(I, ℝ) => pathAt X Y w τ i :=
    (by unfold pathAt; fun_prop : Continuous fun w : Fin l → C(I, ℝ) => pathAt X Y w τ i).measurable
  rw [integrable_map_measure mD.aestronglyMeasurable m.aemeasurable]
  exact integrable_tiltedLaw hD hX hY hθ (integrable_orderedLaw_eval hD hX hY i τ)

theorem integral_countLaw {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (τ : I) :
    ∫ x, D τ x ∂countLaw D θ X Y τ = ∫ w, ∑ i, D τ (pathAt X Y w τ i) ∂tiltedLaw D θ X Y := by
  have mD : Continuous (D τ) :=
    hD.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨τ.2, mem_univ _⟩
  have m (i : Fin l) : Measurable fun w : Fin l → C(I, ℝ) => pathAt X Y w τ i :=
    (by unfold pathAt; fun_prop : Continuous fun w : Fin l → C(I, ℝ) => pathAt X Y w τ i).measurable
  have j (i : Fin l) : Integrable (fun w => D τ (pathAt X Y w τ i)) (tiltedLaw D θ X Y) :=
    integrable_tiltedLaw hD hX hY hθ (integrable_orderedLaw_eval hD hX hY i τ)
  have k (i : Fin l) : Integrable (D τ) ((tiltedLaw D θ X Y).map fun w => pathAt X Y w τ i) :=
    (integrable_map_measure mD.aestronglyMeasurable (m i).aemeasurable).2 (j i)
  rw [countLaw, integral_finsetSum_measure fun i _ => k i, integral_finsetSum _ fun i _ => j i]
  exact Finset.sum_congr rfl fun i _ => integral_map (m i).aemeasurable mD.aestronglyMeasurable

/-- `E_θ H` as the integral in time of the integrals against the counts -/
theorem integral_pathH_tilted {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun τ : I => ∫ x, D τ x ∂countLaw D θ X Y τ) ∧
      ∫ w, pathH D X Y w ∂tiltedLaw D θ X Y = ∫ τ : I, ∫ x, D τ x ∂countLaw D θ X Y τ := by
  have := isProbabilityMeasure_tiltedLaw hD hX hY hθ
  have i : Integrable (Function.uncurry fun (τ : I) (w : Fin l → C(I, ℝ)) => ∑ i, D τ (pathAt X Y w τ i))
      (volume.prod (tiltedLaw D θ X Y)) :=
    integrable_finsetSum _ fun i _ => integrable_tiltedLaw_prod hD hX hY hθ (integrable_orderedLaw_prod hD hX hY i)
  have e : (fun τ : I => ∫ x, D τ x ∂countLaw D θ X Y τ) =
      fun τ : I => ∫ w, ∑ i, D τ (pathAt X Y w τ i) ∂tiltedLaw D θ X Y :=
    funext fun τ => integral_countLaw hD hX hY hθ τ
  rw [e]
  exact ⟨i.integral_prod_left, (integral_integral_swap i).symm⟩

end potential

/-- **N243, l. 11253-11274**: the derivative in `θ` of the logarithm of the quotient, and its form with the
expected number of paths -/
theorem deriv_log_quotient {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y : Fin l → ℝ}
    {X' Y' : Fin (l + 1) → ℝ} (h : IsInsertion X Y X' Y') : ∀ θ ∈ Icc (0 : ℝ) 1,
      Integrable (pathH D X Y) (tiltedLaw D θ X Y) ∧ Integrable (pathH D X' Y') (tiltedLaw D θ X' Y') ∧
      HasDerivWithinAt (fun θ => Real.log (detRatio (scaled θ D) (List.ofFn X') (List.ofFn Y') /
          detRatio (scaled θ D) (List.ofFn X) (List.ofFn Y)))
        (∫ w, pathH D X' Y' w ∂tiltedLaw D θ X' Y' - ∫ w, pathH D X Y w ∂tiltedLaw D θ X Y) (Icc 0 1) θ ∧
      (∀ τ : I, Integrable (D τ) (countLaw D θ X Y τ) ∧ Integrable (D τ) (countLaw D θ X' Y' τ)) ∧
      ∫ w, pathH D X' Y' w ∂tiltedLaw D θ X' Y' - ∫ w, pathH D X Y w ∂tiltedLaw D θ X Y =
        ∫ τ : I, (∫ x, D τ x ∂countLaw D θ X' Y' τ - ∫ x, D τ x ∂countLaw D θ X Y τ) := by
  intro θ hθ
  have hXY := h.strictMono
  have hX := hXY.1
  have hY := hXY.2
  have hX' := h.1
  have hY' := h.2.1
  have d {n : ℕ} {U V : Fin n → ℝ} (hU : StrictMono U) (hV : StrictMono V) :
      HasDerivWithinAt (fun θ => Real.log (∫ w, Real.exp (θ * pathH D U V w) ∂orderedLaw U V))
        (∫ w, pathH D U V w ∂tiltedLaw D θ U V) (Icc 0 1) θ := by
    have a := (hasDerivWithinAt_expInt hD hU hV hθ).log (integral_exp_orderedLaw_pos hD hU hV hθ).ne'
    refine a.congr_deriv ?_
    rw [tiltedLaw, integral_tilted, ← integral_div]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [smul_eq_mul]
    ring
  refine ⟨integrable_pathH_tilted hD hX hY hθ, integrable_pathH_tilted hD hX' hY' hθ, ?_,
    fun τ => ⟨integrable_countLaw hD hX hY hθ τ, integrable_countLaw hD hX' hY' hθ τ⟩, ?_⟩
  · have e (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
        Real.log (detRatio (scaled θ D) (List.ofFn X') (List.ofFn Y') /
          detRatio (scaled θ D) (List.ofFn X) (List.ofFn Y)) =
        Real.log (∫ w, Real.exp (θ * pathH D X' Y' w) ∂orderedLaw X' Y') -
          Real.log (∫ w, Real.exp (θ * pathH D X Y w) ∂orderedLaw X Y) := by
      rw [detRatio_eq hD hX' hY' hθ, detRatio_eq hD hX hY hθ,
        Real.log_div (integral_exp_orderedLaw_pos hD hX' hY' hθ).ne' (integral_exp_orderedLaw_pos hD hX hY hθ).ne']
    exact ((d hX' hY').sub (d hX hY)).congr (fun t ht => e t ht) (e θ hθ)
  · obtain ⟨i1, e1⟩ := integral_pathH_tilted hD hX hY hθ
    obtain ⟨i2, e2⟩ := integral_pathH_tilted hD hX' hY' hθ
    rw [e1, e2, integral_sub i2 i1]

end SGF.BridgeText
