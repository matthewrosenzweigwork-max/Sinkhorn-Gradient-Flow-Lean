module
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-! # Characteristics

Almost every label of a solution in `L²` follows a solution of the ordinary differential equation (lines 3097–3113 of
the manuscript), and starting points of solutions ending in a null set form a null set. The latter replaces the
characteristic map and its Jacobian: only the backward Gronwall inequality on balls is used. -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {v : ℝ → V → V} {T : ℝ}

/-- a continuous curve solving `y' = v(t, y)` on `[0,T]` -/
def IsPath (v : ℝ → V → V) (T : ℝ) (y : ℝ → V) : Prop :=
  Continuous y ∧ ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, v s (y s)

theorem isPath_iff {y : ℝ → V} :
    IsPath v T y ↔ Continuous y ∧ ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, v s (y s) := Iff.rfl

/-- a path solves the differential equation -/
theorem IsPath.hasDerivWithinAt (hv : Continuous (Function.uncurry v)) {y : ℝ → V} (hy : IsPath v T y) {t : ℝ}
    (ht : t ∈ Icc 0 T) : HasDerivWithinAt y (v t (y t)) (Icc 0 T) t := by
  have hc : Continuous fun s => v s (y s) := hv.comp (continuous_id.prodMk hy.1)
  have h1 : HasDerivAt (fun s => y 0 + ∫ r in (0 : ℝ)..s, v r (y r)) (v t (y t)) t :=
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  exact h1.hasDerivWithinAt.congr (fun s hs => hy.2 s hs) (hy.2 t ht)

/-- backward Gronwall inequality for paths in a ball -/
theorem IsPath.dist_zero_le (hv : Continuous (Function.uncurry v)) (hT : 0 ≤ T) {R : ℝ} {K : ℝ≥0}
    (hK : ∀ t ∈ Icc 0 T, LipschitzOnWith K (v t) (Metric.closedBall 0 R)) {y z : ℝ → V} (hy : IsPath v T y)
    (hz : IsPath v T z) (hyR : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R) (hzR : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ R) :
    dist (y 0) (z 0) ≤ dist (y T) (z T) * Real.exp (K * T) := by
  have hd {y : ℝ → V} (hy : IsPath v T y) : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s => y (T - s)) (-(v (T - t) (y (T - t)))) (Ici t) t := by
    intro t ht
    have hc : Continuous fun s => v s (y s) := hv.comp (continuous_id.prodMk hy.1)
    have h1 : HasDerivAt (fun s => y 0 + ∫ r in (0 : ℝ)..s, v r (y r)) (v (T - t) (y (T - t))) (T - t) :=
      (hc.integral_hasStrictDerivAt 0 (T - t)).hasDerivAt.const_add _
    have h2 : HasDerivAt (fun s => T - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub T
    have h3 := h1.scomp t h2
    rw [neg_one_smul] at h3
    refine h3.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)] with s hs
      exact hy.2 _ ⟨by linarith [mem_Iio.1 hs.2], by linarith [ht.1, mem_Ici.1 hs.1]⟩
    · exact hy.2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hm {t : ℝ} (ht : t ∈ Ico 0 T) : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have := dist_le_of_trajectories_ODE_of_mem (v := fun t x => -(v (T - t) x)) (s := fun _ => Metric.closedBall 0 R)
    (K := K) (a := 0) (b := T) (δ := dist (y T) (z T)) (f := fun s => y (T - s)) (g := fun s => z (T - s))
    (fun t ht => LipschitzOnWith.of_dist_le_mul fun x hx w hw => by
      rw [dist_neg_neg]; exact (hK _ (hm ht)).dist_le_mul x hx w hw)
    (hy.1.comp (continuous_const.sub continuous_id)).continuousOn (hd hy)
    (fun t ht => by simpa using hyR _ (hm ht)) (hz.1.comp (continuous_const.sub continuous_id)).continuousOn (hd hz)
    (fun t ht => by simpa using hzR _ (hm ht)) (by simp) T ⟨hT, le_rfl⟩
  simpa using this

/-- Lipschitz images of null sets are null sets -/
theorem volume_image_eq_zero {g : V → V} {K : ℝ≥0} {S : Set V} (hg : LipschitzOnWith K g S) (hS : volume S = 0) :
    volume (g '' S) = 0 := by
  have h1 : (μH[(Module.finrank ℝ V : ℝ)] : Measure V) ≪ volume := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have h2 : (volume : Measure V) ≪ μH[(Module.finrank ℝ V : ℝ)] := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  refine h2 (le_antisymm ((hg.hausdorffMeasure_image_le (Nat.cast_nonneg _)).trans ?_) bot_le)
  rw [h1 hS, mul_zero]

/-- the starting points of the paths ending in a null set form a null set -/
theorem volume_setOf_start_eq_zero (hv : Continuous (Function.uncurry v)) (hT : 0 ≤ T)
    (hK : ∀ R : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (v t) (Metric.closedBall 0 R)) {N : Set V}
    (hN : volume N = 0) : volume {x | ∃ y, IsPath v T y ∧ y 0 = x ∧ y T ∈ N} = 0 := by
  -- the paths staying in a ball
  let A : ℕ → Set V := fun n => {x | ∃ y, IsPath v T y ∧ y 0 = x ∧ y T ∈ N ∧ ∀ t ∈ Icc 0 T, ‖y t‖ ≤ n}
  have hsub : {x | ∃ y, IsPath v T y ∧ y 0 = x ∧ y T ∈ N} ⊆ ⋃ n, A n := by
    rintro x ⟨y, hy, h0, h1⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hy.1.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_ge C
    exact mem_iUnion.2 ⟨n, y, hy, h0, h1, fun t ht => (hC t ht).trans hn⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  obtain ⟨K, hK⟩ := hK n
  -- the map from end points to starting points
  let S : Set V := {z | ∃ y, IsPath v T y ∧ y T = z ∧ y T ∈ N ∧ ∀ t ∈ Icc 0 T, ‖y t‖ ≤ n}
  choose! Y hY using fun z (hz : z ∈ S) => hz
  have hS : volume S = 0 := measure_mono_null (fun z ⟨_, _, h, h', _⟩ => h ▸ h') hN
  have hg : LipschitzOnWith (Real.exp (K * T)).toNNReal (fun z => Y z 0) S := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
    have := (hY z hz).1.dist_zero_le hv hT hK (hY z' hz').1 (hY z hz).2.2.2 (hY z' hz').2.2.2
    rw [(hY z hz).2.1, (hY z' hz').2.1, mul_comm] at this
    rwa [Real.coe_toNNReal _ (Real.exp_pos _).le]
  refine measure_mono_null ?_ (volume_image_eq_zero hg hS)
  rintro x ⟨y, hy, h0, h1, h2⟩
  have hz : y T ∈ S := ⟨y, hy, rfl, h1, h2⟩
  refine ⟨y T, hz, ?_⟩
  have := (hY _ hz).1.dist_zero_le hv hT hK hy (hY _ hz).2.2.2 h2
  rw [(hY _ hz).2.1, dist_self, zero_mul] at this
  rw [← h0]
  exact dist_le_zero.1 this

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **almost every label follows a path**: a solution in `L²` of `X' = v(t, X)` has a version with this property -/
theorem exists_isPath_version (hv : Continuous (Function.uncurry v)) {X D : ℝ → Lp V 2 P}
    (hD : ContinuousOn D (Icc 0 T)) (hX : ∀ t ∈ Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, D s)
    (hDv : ∀ s ∈ Icc 0 T, D s =ᵐ[P] fun w => v s (X s w)) :
    ∃ Y : Ω → ℝ → V, (∀ t ∈ Icc 0 T, X t =ᵐ[P] fun w => Y w t) ∧ (∀ w, Y w 0 = X 0 w) ∧ ∀ᵐ w ∂P, IsPath v T (Y w) := by
  have hDi : IntegrableOn D (Icc 0 T) := hD.integrableOn_Icc
  obtain ⟨W₀, hW₀, hWD₀, hWi₀⟩ := hDi.exists_integral_Lp_representative (Or.inl ENNReal.ofNat_ne_top)
  -- cut the representative off outside the interval of times
  set W : ℝ → Ω → V := fun s w => (Icc 0 T).indicator (fun s => W₀ s w) s with hW
  have hWm : StronglyMeasurable (Function.uncurry W) := by
    have : Function.uncurry W = (Icc 0 T ×ˢ univ).indicator (Function.uncurry W₀) := by
      ext ⟨s, w⟩
      simp only [hW, Function.uncurry_apply_pair]
      by_cases hs : s ∈ Icc 0 T
      · rw [indicator_of_mem hs, indicator_of_mem (show (s, w) ∈ Icc 0 T ×ˢ (univ : Set Ω) from ⟨hs, mem_univ w⟩)]
        rfl
      · rw [indicator_of_notMem hs, indicator_of_notMem fun h : (s, w) ∈ Icc 0 T ×ˢ (univ : Set Ω) => hs h.1]
    rw [this]
    exact hW₀.indicator (measurableSet_Icc.prod .univ)
  have hWD : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), D s =ᵐ[P] W s := by
    filter_upwards [hWD₀, ae_restrict_mem measurableSet_Icc] with s h1 h2
    filter_upwards [h1] with w hw
    rw [hw, hW]; simp only [indicator_of_mem h2]
  have hWi : ∀ᵐ w ∂P, Integrable (fun s => W s w) := by
    filter_upwards [hWi₀] with w hw
    exact (integrable_indicator_iff measurableSet_Icc).2 hw.1
  set Y : Ω → ℝ → V := fun w t => X 0 w + ∫ s in (0 : ℝ)..t, W s w with hY
  have hXY : ∀ t ∈ Icc 0 T, X t =ᵐ[P] fun w => Y w t := by
    intro t ht
    have hsub : Ioc 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
    have h1 := (hDi.mono_set hsub).coeFn_integral_Lp (P := P) (X := W) hWm.aestronglyMeasurable
      (ae_restrict_of_ae_restrict_of_subset hsub hWD)
    rw [hX t ht, intervalIntegral.integral_of_le ht.1]
    filter_upwards [Lp.coeFn_add (X 0) (∫ s in Ioc 0 t, D s), h1] with w h2 h3
    rw [h2, Pi.add_apply, h3, hY]
    simp only [intervalIntegral.integral_of_le ht.1]
  refine ⟨Y, hXY, fun w => by simp [hY], ?_⟩
  -- a jointly measurable form of `Y`
  set J : ℝ × Ω → V := fun z => X 0 z.2 + ∫ r, (Ioc 0 z.1).indicator (fun r => W r z.2) r with hJ
  have hJY (s : ℝ) (hs : 0 ≤ s) (w : Ω) : J (s, w) = Y w s := by
    simp only [hJ, hY, intervalIntegral.integral_of_le hs, integral_indicator measurableSet_Ioc]
  have hJm : StronglyMeasurable J := by
    refine ((Lp.stronglyMeasurable (X 0)).comp_measurable measurable_snd).add ?_
    refine StronglyMeasurable.integral_prod_right (f := fun (z : ℝ × Ω) r => (Ioc 0 z.1).indicator (fun r => W r z.2) r) ?_
    have hS : MeasurableSet {u : (ℝ × Ω) × ℝ | 0 < u.2 ∧ u.2 ≤ u.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    have e : (Function.uncurry fun (z : ℝ × Ω) r => (Ioc 0 z.1).indicator (fun r => W r z.2) r) =
        {u : (ℝ × Ω) × ℝ | 0 < u.2 ∧ u.2 ≤ u.1.1}.indicator fun u => Function.uncurry W (u.2, u.1.2) := by
      ext ⟨⟨s, w⟩, r⟩
      by_cases h : 0 < r ∧ r ≤ s
      · simp [Function.uncurry, indicator, h]
      · simp [Function.uncurry, indicator, h]
    rw [e]
    exact (hWm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hS
  have hset : MeasurableSet {z : ℝ × Ω | W z.1 z.2 = v z.1 (J z)} :=
    StronglyMeasurable.measurableSet_eq_fun hWm
      (hv.comp_stronglyMeasurable (stronglyMeasurable_id.comp_measurable measurable_fst |>.prodMk hJm))
  have hae : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), ∀ᵐ w ∂P, W s w = v s (J (s, w)) := by
    filter_upwards [hWD, ae_restrict_mem measurableSet_Icc] with s h1 h2
    filter_upwards [h1, hDv s h2, hXY s h2] with w w1 w2 w3
    rw [← w1, w2, hJY s h2.1, w3]
  have hae' := (Measure.ae_ae_comm hset).1 hae
  filter_upwards [hae', hWi] with w h1 h2
  refine ⟨continuous_const.add (intervalIntegral.continuous_primitive (fun a b => h2.intervalIntegrable) 0),
    fun t ht => ?_⟩
  have h3 : Y w 0 = X 0 w := by simp [hY]
  rw [h3]
  simp only [hY]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have h4 := (ae_restrict_iff' measurableSet_Icc).1 h1
  filter_upwards [h4] with s hs hst
  rw [uIoc_of_le ht.1] at hst
  rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩, hJY s hst.1.le]

end SGF
