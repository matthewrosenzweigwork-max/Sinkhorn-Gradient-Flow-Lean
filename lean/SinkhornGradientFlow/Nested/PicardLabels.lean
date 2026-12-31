module

public import SinkhornGradientFlow.Flow.Realize
import SinkhornGradientFlow.Slow.TimeMeas

/-! # Picard iteration on the labels (l. 17602–17621)

The integral equation `X(u) = X₀ + ∫₀ᵘ (F(Law X(v), X(v)) + e(v)) dv` for a bounded field that is Lipschitz in the position and in the
law, in the supremum norm. The iterates are jointly measurable functions of the time and the label; the limit is taken pointwise. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace SGF.PicardLabels

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open Classical in
/-- the law of a square integrable position -/
def law (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → V) : PTwo V := if h : MemLp Y 2 P then lawOf (h.toLp Y) else lawOf (0 : Lp V 2 P)

theorem law_meas {Y : Ω → V} (h : MemLp Y 2 P) : (law P Y).meas = P.map Y := by
  rw [law, dite_eq_left h, lawOf_meas]; exact Measure.map_congr h.coeFn_toLp

theorem memLp_of_bound {Y : Ω → V} (m : Measurable Y) {R : ℝ} (h : ∀ᵐ w ∂P, ‖Y w‖ ≤ R) : MemLp Y 2 P :=
  (memLp_top_of_bound m.aestronglyMeasurable R h).mono_exponent le_top

theorem ae_law {Y : Ω → V} (m : Measurable Y) {R : ℝ} (h : ∀ᵐ w ∂P, ‖Y w‖ ≤ R) {q : PTwo V} (hq : q.meas = P.map Y) : ∀ᵐ x ∂q.meas, ‖x‖ ≤ R := by
  rw [hq]; exact (ae_map_iff m.aemeasurable (measurableSet_le measurable_norm measurable_const)).2 h

theorem dist_law_le {Y Z : Ω → V} (mY : Measurable Y) (mZ : Measurable Z) {R r : ℝ} (hY : ∀ᵐ w ∂P, ‖Y w‖ ≤ R) (hZ : ∀ᵐ w ∂P, ‖Z w‖ ≤ R) (r0 : 0 ≤ r)
    (h : ∀ᵐ w ∂P, ‖Y w - Z w‖ ≤ r) : dist (law P Y) (law P Z) ≤ r := by
  have m1 := memLp_of_bound mY hY
  have m2 := memLp_of_bound mZ hZ
  rw [law, law, dite_eq_left m1, dite_eq_left m2]
  refine (dist_lawOf_le _ _).trans ?_
  rw [← MemLp.toLp_sub, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal r0 ((eLpNorm_le_of_ae_bound (mY.sub mZ).aestronglyMeasurable h).trans ?_)
  simp

/-- the hypotheses on the field: joint continuity, the bound and the Lipschitz bound on the ball of radius `R` -/
def IsField (P : Measure Ω) (F : PTwo V → V → V) (R K : ℝ) : Prop :=
  Continuous (Function.uncurry F) ∧ (∀ q : PTwo V, (∀ᵐ x ∂q.meas, ‖x‖ ≤ R) → ∀ x, ‖x‖ ≤ R → ‖F q x‖ ≤ K) ∧
    ∀ (Y Y' : Ω → V) (q q' : PTwo V), Measurable Y → Measurable Y' → q.meas = P.map Y → q'.meas = P.map Y' → (∀ᵐ w ∂P, ‖Y w‖ ≤ R) →
      (∀ᵐ w ∂P, ‖Y' w‖ ≤ R) → ∀ r, (∀ᵐ w ∂P, ‖Y w - Y' w‖ ≤ r) → ∀ x x', ‖x‖ ≤ R → ‖x'‖ ≤ R → ‖F q x - F q' x'‖ ≤ K * (‖x - x'‖ + r)

/-- the two drifts of positions at distance `D` differ after integration by at most `2KDa` -/
theorem integral_close {F : PTwo V → V → V} {R K a D : ℝ} (hF : IsField P F R K) (K0 : 0 ≤ K) {X X' : ℝ → Ω → V} (mX : Measurable (Function.uncurry X))
    (mX' : Measurable (Function.uncurry X')) {q q' : ℝ → PTwo V} (hq : ∀ u ∈ Icc 0 a, (q u).meas = P.map (X u)) (hq' : ∀ u ∈ Icc 0 a, (q' u).meas = P.map (X' u))
    (b : ∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖X u w‖ ≤ R) (b' : ∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖X' u w‖ ≤ R) (hD : ∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖X u w - X' u w‖ ≤ D) (e : ℝ → Ω → V) :
    ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, IntervalIntegrable (fun v => F (q v) (X v w) + e v w) volume 0 u → IntervalIntegrable (fun v => F (q' v) (X' v w) + e v w) volume 0 u →
      ‖(∫ v in (0 : ℝ)..u, (F (q v) (X v w) + e v w)) - ∫ v in (0 : ℝ)..u, (F (q' v) (X' v w) + e v w)‖ ≤ 2 * K * a * D := by
  have mS : MeasurableSet {z : ℝ × Ω | (‖X z.1 z.2‖ ≤ R ∧ ‖X' z.1 z.2‖ ≤ R) ∧ ‖X z.1 z.2 - X' z.1 z.2‖ ≤ D} :=
    ((measurableSet_le mX.norm measurable_const).inter (measurableSet_le mX'.norm measurable_const)).inter (measurableSet_le (mX.sub mX').norm measurable_const)
  filter_upwards [SlowText.ae_swap_of mS fun u hu => ((b u hu).and (b' u hu)).and (hD u hu)] with w hw u hu i i'
  rw [← intervalIntegral.integral_sub i i']
  have h1 : ‖∫ v in (0 : ℝ)..u, ((F (q v) (X v w) + e v w) - (F (q' v) (X' v w) + e v w))‖ ≤ 2 * K * D * |u - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [hw] with v hv hv'
    rw [uIoc_of_le hu.1] at hv'
    have hv0 : v ∈ Icc 0 a := ⟨hv'.1.le, hv'.2.trans hu.2⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv hv0
    rw [add_sub_add_right_eq_sub]
    refine (hF.2.2 _ _ _ _ (mX.comp measurable_prodMk_left) (mX'.comp measurable_prodMk_left) (hq v hv0) (hq' v hv0) (b v hv0) (b' v hv0) D (hD v hv0) _ _ h1 h2).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h3 K0]
  refine h1.trans ?_
  rw [sub_zero, abs_of_nonneg hu.1]
  obtain ⟨w', hw'⟩ := (hD u hu).exists
  have D0 : 0 ≤ D := (norm_nonneg _).trans hw'
  calc 2 * K * D * u ≤ 2 * K * D * a := mul_le_mul_of_nonneg_left hu.2 (by positivity)
    _ = _ := by ring

/-- the clamped time -/
def cl (a u : ℝ) : ℝ := max 0 (min a u)

theorem cl_mem {a : ℝ} (a0 : 0 ≤ a) (u : ℝ) : cl a u ∈ Icc 0 a := ⟨le_max_left _ _, max_le a0 (min_le_left _ _)⟩
theorem cl_eq {a u : ℝ} (hu : u ∈ Icc 0 a) : cl a u = u := by rw [cl, min_eq_right hu.2, max_eq_right hu.1]
theorem continuous_cl (a : ℝ) : Continuous (cl a) := continuous_const.max (continuous_const.min continuous_id)

/-- one step of the iteration -/
def step (P : Measure Ω) [IsProbabilityMeasure P] (F : PTwo V → V → V) (X₀ : Ω → V) (e : ℝ → Ω → V) (a : ℝ) (X : ℝ → Ω → V) (u : ℝ) (w : Ω) : V :=
  X₀ w + ∫ v in (0 : ℝ)..cl a u, (F (law P (X (cl a v))) (X (cl a v) w) + e v w)

/-- the positions of the iteration -/
def Good (P : Measure Ω) (R C a : ℝ) (X : ℝ → Ω → V) : Prop := Measurable (Function.uncurry X) ∧ (∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, ‖X u w‖ ≤ R) ∧
  ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, ∀ u' ∈ Icc 0 a, ‖X u w - X u' w‖ ≤ C * |u - u'|

theorem Good.at {R C a : ℝ} {X : ℝ → Ω → V} (h : Good P R C a X) {u : ℝ} (hu : u ∈ Icc 0 a) : ∀ᵐ w ∂P, ‖X u w‖ ≤ R := h.2.1.mono fun _ hw => hw u hu

theorem Good.meas {R C a : ℝ} {X : ℝ → Ω → V} (h : Good P R C a X) (u : ℝ) : Measurable (X u) := h.1.comp measurable_prodMk_left

theorem Good.law {R C a : ℝ} {X : ℝ → Ω → V} (h : Good P R C a X) {u : ℝ} (hu : u ∈ Icc 0 a) : (law P (X u)).meas = P.map (X u) := law_meas (memLp_of_bound (h.meas u) (h.at hu))

theorem Good.continuous {R C a : ℝ} (a0 : 0 ≤ a) (C0 : 0 ≤ C) {X : ℝ → Ω → V} (h : Good P R C a X) : Continuous fun v => PicardLabels.law P (X (cl a v)) := by
  have h1 : ContinuousOn (fun v => PicardLabels.law P (X v)) (Icc 0 a) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := C.toNNReal) fun s hs s' hs' => ?_).continuousOn
    rw [Real.coe_toNNReal _ C0, Real.dist_eq]
    exact dist_law_le (h.meas s) (h.meas s') (h.at hs) (h.at hs') (by positivity) (h.2.2.mono fun w hw => hw s hs s' hs')
  exact h1.comp_continuous (continuous_cl a) (cl_mem a0)

/-- the drift of a good position: measurable, and bounded for almost every label and time -/
theorem Good.drift {F : PTwo V → V → V} {R K C a E : ℝ} (hF : IsField P F R K) (a0 : 0 ≤ a) (C0 : 0 ≤ C) {X e : ℝ → Ω → V} (h : Good P R C a X)
    (me : Measurable (Function.uncurry e)) (he : ∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖e u w‖ ≤ E) :
    Measurable (Function.uncurry fun v w => F (PicardLabels.law P (X (cl a v))) (X (cl a v) w) + e v w) ∧
      ∀ᵐ w ∂P, ∀ᵐ v, v ∈ Icc 0 a → ‖F (PicardLabels.law P (X (cl a v))) (X (cl a v) w) + e v w‖ ≤ K + E := by
  have c1 : Continuous fun z : ℝ × V => F (PicardLabels.law P (X (cl a z.1))) z.2 := hF.1.comp (((h.continuous a0 C0).comp continuous_fst).prodMk continuous_snd)
  have mXc : Measurable fun z : ℝ × Ω => X (cl a z.1) z.2 := h.1.comp (((continuous_cl a).measurable.comp measurable_fst).prodMk measurable_snd)
  refine ⟨(c1.measurable.comp (measurable_fst.prodMk mXc)).add me, ?_⟩
  filter_upwards [SlowText.ae_swap_of (measurableSet_le me.norm measurable_const) he, h.2.1] with w h1 h2
  filter_upwards [h1] with v hv hv0
  exact (norm_add_le _ _).trans (add_le_add (hF.2.1 _ (ae_law (h.meas _) (h.at (cl_mem a0 v)) (h.law (cl_mem a0 v))) _ (h2 _ (cl_mem a0 v))) (hv hv0))

theorem intervalIntegrable_of_ae {g : ℝ → V} (mg : Measurable g) {a M : ℝ} (hg : ∀ᵐ v, v ∈ Icc 0 a → ‖g v‖ ≤ M) {x y : ℝ} (hx : x ∈ Icc 0 a) (hy : y ∈ Icc 0 a) : IntervalIntegrable g volume x y := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := M) (by simp [uIoc]) mg.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hg] with v hv hv'
  exact hv ((uIcc_subset_Icc hx hy) (uIoc_subset_uIcc hv'))

/-- a step of the iteration stays among the good positions -/
theorem Good.step {F : PTwo V → V → V} {R K a E R₀ : ℝ} (hF : IsField P F R K) (K0 : 0 ≤ K) (E0 : 0 ≤ E) (a0 : 0 ≤ a) {X e : ℝ → Ω → V} (h : Good P R (K + E) a X)
    (me : Measurable (Function.uncurry e)) (he : ∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖e u w‖ ≤ E) {X₀ : Ω → V} (m₀ : Measurable X₀) (h₀ : ∀ᵐ w ∂P, ‖X₀ w‖ ≤ R₀)
    (small : R₀ + (K + E) * a ≤ R) : Good P R (K + E) a (step P F X₀ e a X) := by
  obtain ⟨mG, bG⟩ := h.drift hF a0 (add_nonneg K0 E0) me he
  set G : ℝ → Ω → V := fun v w => F (PicardLabels.law P (X (cl a v))) (X (cl a v) w) + e v w with hG
  have mGw : ∀ w, Measurable fun v => G v w := fun w => mG.comp measurable_prodMk_right
  have z0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, a0⟩
  have L : ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, ∀ u' ∈ Icc 0 a, ‖PicardLabels.step P F X₀ e a X u w - PicardLabels.step P F X₀ e a X u' w‖ ≤ (K + E) * |u - u'| := by
    filter_upwards [bG] with w hw u hu u' hu'
    rw [PicardLabels.step, PicardLabels.step, cl_eq hu, cl_eq hu', add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (intervalIntegrable_of_ae (mGw w) hw z0 hu) (intervalIntegrable_of_ae (mGw w) hw z0 hu')]
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [hw] with v hv hv'
    exact hv ((uIcc_subset_Icc hu' hu) (uIoc_subset_uIcc hv'))
  refine ⟨?_, ?_, L⟩
  · have e1 : Function.uncurry (PicardLabels.step P F X₀ e a X) = fun z => X₀ z.2 + ∫ v, ({y : (ℝ × Ω) × ℝ | 0 < y.2 ∧ y.2 ≤ cl a y.1.1}.indicator (fun y => G y.2 y.1.2)) (z, v) := by
      funext ⟨u, w⟩
      simp only [Function.uncurry, PicardLabels.step]
      rw [intervalIntegral.integral_of_le (cl_mem a0 u).1, ← integral_indicator measurableSet_Ioc]
      rfl
    rw [e1]
    have mS : MeasurableSet {y : (ℝ × Ω) × ℝ | 0 < y.2 ∧ y.2 ≤ cl a y.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd ((continuous_cl a).measurable.comp (measurable_fst.comp measurable_fst)))
    have mI : Measurable ({y : (ℝ × Ω) × ℝ | 0 < y.2 ∧ y.2 ≤ cl a y.1.1}.indicator (fun y => G y.2 y.1.2)) :=
      (mG.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator mS
    exact (m₀.comp measurable_snd).add (mI.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  · filter_upwards [L, h₀] with w hw h0 u hu
    have h1 := hw u hu 0 z0
    have h2 : PicardLabels.step P F X₀ e a X 0 w = X₀ w := by rw [PicardLabels.step, cl_eq z0, intervalIntegral.integral_same, add_zero]
    rw [h2, sub_zero, abs_of_nonneg hu.1] at h1
    have h3 := mul_le_mul_of_nonneg_left hu.2 (add_nonneg K0 E0)
    calc ‖PicardLabels.step P F X₀ e a X u w‖ = ‖(PicardLabels.step P F X₀ e a X u w - X₀ w) + X₀ w‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- the integral in a step, on the interval -/
theorem Good.step_eq {F : PTwo V → V → V} {R K C a E : ℝ} (hF : IsField P F R K) (a0 : 0 ≤ a) (C0 : 0 ≤ C) {X e : ℝ → Ω → V} (h : Good P R C a X)
    (me : Measurable (Function.uncurry e)) (he : ∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖e u w‖ ≤ E) (X₀ : Ω → V) : ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a,
    IntervalIntegrable (fun v => F (PicardLabels.law P (X v)) (X v w) + e v w) volume 0 u ∧
      PicardLabels.step P F X₀ e a X u w = X₀ w + ∫ v in (0 : ℝ)..u, (F (PicardLabels.law P (X v)) (X v w) + e v w) := by
  obtain ⟨mG, bG⟩ := h.drift hF a0 C0 me he
  filter_upwards [bG] with w hw u hu
  have eq : EqOn (fun v => F (PicardLabels.law P (X (cl a v))) (X (cl a v) w) + e v w) (fun v => F (PicardLabels.law P (X v)) (X v w) + e v w) (uIcc 0 u) := fun v hv => by
    rw [uIcc_of_le hu.1] at hv
    simp only [cl_eq ⟨hv.1, hv.2.trans hu.2⟩]
  refine ⟨(intervalIntegrable_of_ae (mG.comp measurable_prodMk_right) hw ⟨le_rfl, a0⟩ hu).congr (eq.mono uIoc_subset_uIcc), ?_⟩
  rw [PicardLabels.step, cl_eq hu, intervalIntegral.integral_congr eq]

/-- the equation of l. 17611–17614 on the interval `[0,a]` with positions in the ball of radius `R` -/
def Sol (P : Measure Ω) (F : PTwo V → V → V) (X₀ : Ω → V) (e : ℝ → Ω → V) (R a : ℝ) (X : ℝ → Ω → V) : Prop := Measurable (Function.uncurry X) ∧
  (∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖X u w‖ ≤ R) ∧ ∃ q : ℝ → PTwo V, (∀ u ∈ Icc 0 a, (q u).meas = P.map (X u)) ∧ ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a,
    IntervalIntegrable (fun u => F (q u) (X u w) + e u w) volume 0 u ∧ X u w = X₀ w + ∫ u' in (0 : ℝ)..u, (F (q u') (X u' w) + e u' w)

/-- **uniqueness** -/
theorem unique {F : PTwo V → V → V} {R K a : ℝ} (hF : IsField P F R K) (K0 : 0 ≤ K) (small : K * a ≤ 1 / 4) {X₀ : Ω → V} {e X X' : ℝ → Ω → V}
    (h : Sol P F X₀ e R a X) (h' : Sol P F X₀ e R a X') : ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, X u w = X' u w := by
  obtain ⟨mX, b, q, hq, eq⟩ := h
  obtain ⟨mX', b', q', hq', eq'⟩ := h'
  have key : ∀ D, (∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖X u w - X' u w‖ ≤ D) → ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, ‖X u w - X' u w‖ ≤ 2 * K * a * D := fun D hD => by
    filter_upwards [integral_close hF K0 mX mX' hq hq' b b' hD e, eq, eq'] with w h1 h2 h3 u hu
    rw [(h2 u hu).2, (h3 u hu).2, add_sub_add_left_eq_sub]
    exact h1 u hu (h2 u hu).1 (h3 u hu).1
  have half : ∀ {D : ℝ}, 0 ≤ D → 2 * K * a * D ≤ D * (1 / 2) := fun hD => by nlinarith
  have all : ∀ n : ℕ, ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, ‖X u w - X' u w‖ ≤ (2 * |R|) * (1 / 2) ^ (n + 1) := fun n => by
    induction n with
    | zero =>
      refine (key (2 * |R|) fun u hu => ?_).mono fun w hw u hu => (hw u hu).trans ((half (by positivity)).trans_eq (by ring))
      filter_upwards [b u hu, b' u hu] with w h1 h2
      exact (norm_sub_le _ _).trans (by linarith [le_abs_self R])
    | succ n ih =>
      refine (key _ fun u hu => ih.mono fun w hw => hw u hu).mono fun w hw u hu => (hw u hu).trans ((half (by positivity)).trans_eq (by ring))
  filter_upwards [ae_all_iff.2 all] with w hw u hu
  have h1 : Tendsto (fun n : ℕ => (2 * |R|) * (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).const_mul (2 * |R|)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' h1 fun n => hw n u hu))

/-- **existence** -/
theorem exists_sol {F : PTwo V → V → V} {R K a E R₀ : ℝ} (hF : IsField P F R K) (K0 : 0 ≤ K) (E0 : 0 ≤ E) (a0 : 0 ≤ a) {e : ℝ → Ω → V}
    (me : Measurable (Function.uncurry e)) (he : ∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖e u w‖ ≤ E) {X₀ : Ω → V} (m₀ : Measurable X₀) (h₀ : ∀ᵐ w ∂P, ‖X₀ w‖ ≤ R₀)
    (small : R₀ + (K + E) * a ≤ R) (small' : K * a ≤ 1 / 4) : ∃ X, Sol P F X₀ e R a X := by
  have KE := add_nonneg K0 E0
  set x : ℕ → ℝ → Ω → V := fun n => (step P F X₀ e a)^[n] fun _ => X₀ with hx
  have xs : ∀ n, x (n + 1) = step P F X₀ e a (x n) := fun n => Function.iterate_succ_apply' _ _ _
  have R0 : 0 ≤ R := by
    obtain ⟨w, hw⟩ := h₀.exists
    have := mul_nonneg KE a0
    linarith [norm_nonneg (X₀ w)]
  have good : ∀ n, Good P R (K + E) a (x n) := fun n => by
    induction n with
    | zero => exact ⟨m₀.comp measurable_snd, h₀.mono fun w hw u _ => hw.trans (by linarith [mul_nonneg KE a0]), ae_of_all _ fun w u _ u' _ => by simp only [hx, Function.iterate_zero, id, sub_self, norm_zero]; positivity⟩
    | succ n ih => rw [xs]; exact ih.step hF K0 E0 a0 me he m₀ h₀ small
  have contr : ∀ {Y Z : ℝ → Ω → V}, Good P R (K + E) a Y → Good P R (K + E) a Z → ∀ D, 0 ≤ D → (∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, ‖Y u w - Z u w‖ ≤ D) →
      ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, ‖step P F X₀ e a Y u w - step P F X₀ e a Z u w‖ ≤ D * (1 / 2) := fun gY gZ D D0 hD => by
    filter_upwards [integral_close hF K0 gY.1 gZ.1 (fun u hu => gY.law hu) (fun u hu => gZ.law hu) (fun u hu => gY.at hu) (fun u hu => gZ.at hu) (fun u hu => hD.mono fun w hw => hw u hu) e,
      gY.step_eq hF a0 KE me he X₀, gZ.step_eq hF a0 KE me he X₀] with w h1 h2 h3 u hu
    rw [(h2 u hu).2, (h3 u hu).2, add_sub_add_left_eq_sub]
    refine (h1 u hu (h2 u hu).1 (h3 u hu).1).trans ?_
    nlinarith
  have diff : ∀ n, ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, ‖x n u w - x (n + 1) u w‖ ≤ (4 * R) / 2 / 2 ^ n := fun n => by
    induction n with
    | zero =>
      filter_upwards [(good 0).2.1, (good 1).2.1] with w h1 h2 u hu
      exact (norm_sub_le _ _).trans (by have := h1 u hu; have := h2 u hu; simp only [zero_add, pow_zero, div_one]; linarith)
    | succ n ih =>
      have h1 := contr (good n) (good (n + 1)) _ (by positivity) ih
      rw [xs (n + 1)]
      nth_rewrite 1 [xs n]
      refine h1.mono fun w hw u hu => (hw u hu).trans_eq (by rw [pow_succ]; field_simp)
  set X : ℝ → Ω → V := fun u w => limUnder atTop fun n => x n u w with hX
  have mX : Measurable (Function.uncurry X) := by
    have h1 : StronglyMeasurable fun z : ℝ × Ω => limUnder atTop fun n => x n z.1 z.2 := StronglyMeasurable.limUnder fun n => (good n).1.stronglyMeasurable
    exact h1.measurable
  have lim : ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, Tendsto (fun n => x n u w) atTop (𝓝 (X u w)) ∧ ∀ n, ‖x n u w - X u w‖ ≤ (4 * R) / 2 ^ n := by
    filter_upwards [ae_all_iff.2 diff] with w hw u hu
    have h1 : ∀ n, dist (x n u w) (x (n + 1) u w) ≤ (4 * R) / 2 / 2 ^ n := fun n => by rw [dist_eq_norm]; exact hw n u hu
    have h2 : Tendsto (fun n => x n u w) atTop (𝓝 (X u w)) := (cauchySeq_of_le_geometric_two h1).tendsto_limUnder
    exact ⟨h2, fun n => by rw [← dist_eq_norm]; exact dist_le_of_le_geometric_two_of_tendsto h1 h2 n⟩
  have gX : Good P R (K + E) a X := by
    refine ⟨mX, ?_, ?_⟩
    · filter_upwards [lim, ae_all_iff.2 fun n => (good n).2.1] with w h1 h2 u hu
      exact le_of_tendsto' (h1 u hu).1.norm fun n => h2 n u hu
    · filter_upwards [lim, ae_all_iff.2 fun n => (good n).2.2] with w h1 h2 u hu u' hu'
      exact le_of_tendsto' ((h1 u hu).1.sub (h1 u' hu').1).norm fun n => h2 n u hu u' hu'
  have fix : ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, X u w = step P F X₀ e a X u w := by
    have h1 : ∀ n, ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, ‖x (n + 1) u w - step P F X₀ e a X u w‖ ≤ (4 * R) / 2 ^ n * (1 / 2) := fun n => by
      rw [xs]; exact contr (good n) gX _ (by positivity) (lim.mono fun w hw u hu => (hw u hu).2 n)
    filter_upwards [lim, ae_all_iff.2 h1] with w h2 h3 u hu
    have h4 : Tendsto (fun n : ℕ => (4 * R) / 2 ^ n * (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (4 * R * (1 / 2))
      rw [mul_zero] at this
      exact this.congr fun n => by rw [one_div, inv_pow]; ring
    have h5 := (((h2 u hu).1.comp (tendsto_add_atTop_nat 1)).sub_const (step P F X₀ e a X u w)).norm
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' h5 h4 fun n => h3 n u hu))
  refine ⟨X, mX, fun u hu => gX.at hu, fun u => law P (X u), fun u hu => gX.law hu, ?_⟩
  filter_upwards [fix, gX.step_eq hF a0 KE me he X₀] with w h1 h2 u hu
  exact ⟨(h2 u hu).1, (h1 u hu).trans (h2 u hu).2⟩

end SGF.PicardLabels
