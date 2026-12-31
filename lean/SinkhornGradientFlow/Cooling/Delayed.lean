module
public import SinkhornGradientFlow.Cooling.Coefficient
public import SinkhornGradientFlow.Cooling.Grid
public import SinkhornGradientFlow.Empirical.ConditionalGrowth
public import SinkhornGradientFlow.Flow.CharacteristicFlow
public import TauCeti.MeasureTheory.Measure.Tight.Moment

/-! # The delayed curves (l. 10434–10454)

The curves with positions frozen on the intervals of length `a` exist; their bounds in `L²` and along almost every
path do not depend on `a`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- the scheme of l. 10434–10439: the positions are frozen on the intervals of length `a`, the coefficient is not -/
def IsDelayed (e : ℝ → Coeff) (p : PTwo V) (a : ℝ) (X : ℝ → Lp V 2 P) : Prop :=
  ∀ t ≥ 0, IntervalIntegrable (fun s => drift (e s) p (X (gridTime a s))) volume 0 t ∧
    X t = X 0 + ∫ s in (0 : ℝ)..t, drift (e s) p (X (gridTime a s))

variable {e : ℝ → Coeff} {p : PTwo V} {a T : ℝ}

/-- linear growth of the velocity, uniform for coefficients in a compact interval and laws with bounded second moment -/
theorem exists_growth_of_moment (hp : HasGaussianMoment p.meas) (e₀ : Coeff) (E M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : Coeff, e₀ ≤ c → c.1 ≤ E → ∀ q : PTwo V, ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ M →
      ∀ x, ‖velocity c q p x‖ ≤ C * (1 + ‖x‖) := by
  obtain ⟨b, hb, hG⟩ := hp
  have ht : IsTightMeasureSet ((fun q : PTwo V => q.meas) '' {q : PTwo V | ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ M}) := by
    refine isTightMeasureSet_of_lintegral_edist_rpow_le (0 : V) (p := 2) (by norm_num) (C := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_
    rintro _ ⟨q, hq, rfl⟩
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hq)
    rw [ofReal_integral_eq_lintegral_ofReal q.memLp_id.integrable_norm_pow' (ae_of_all _ fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [edist_dist, dist_zero_right, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  obtain ⟨C, hC⟩ := exists_rowLaw_moment_le ht hb ((integrable_iff_lintegral_ne_top b).1 hG) (e₀ := e₀.1) (e₁ := E) e₀.2 1
  refine ⟨2 * |C|, by positivity, fun c h0 h1 q hq x => ?_⟩
  obtain ⟨h1, h2⟩ := hC c ⟨h0, h1⟩ q hq
  obtain ⟨f, g, hd⟩ := exists_isDualPair c q p
  obtain ⟨f', hd'⟩ := exists_isDualPair_self c q
  have h3 := (h1 p le_rfl f g hd x).2
  have h4 := (h2 f' f' hd' x).2
  simp only [pow_one] at h3 h4
  have h5 : C * (1 + ‖x‖) ≤ |C| * (1 + ‖x‖) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  rw [velocity, hd.condMean_eq, hd'.condMean_eq]
  calc _ ≤ _ := _root_.norm_sub_le _ _
    _ ≤ _ := add_le_add ((norm_integral_le_integral_norm _).trans (h3.trans h5)) ((norm_integral_le_integral_norm _).trans (h4.trans h5))
    _ = _ := by ring

theorem continuous_velocity_triple (hp : HasGaussianMoment p.meas) :
    Continuous fun z : (Coeff × PTwo V) × V => velocity z.1.1 z.1.2 p z.2 :=
  continuous_uncurry_velocity (T := Coeff × PTwo V) (ε := Prod.fst) (q := Prod.snd) continuous_fst continuous_snd hp

/-- the bound of the delayed curves in `L²` -/
theorem IsDelayed.norm_le {X : ℝ → Lp V 2 P} (hX : IsDelayed e p a X) (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖X t‖ ≤ (1 + ‖X 0‖) * Real.exp (max 1 √(∫ y, ‖y‖ ^ 2 ∂p.meas) * T) ∧
      ‖drift (e t) p (X (gridTime a t))‖ ≤ max 1 √(∫ y, ‖y‖ ^ 2 ∂p.meas) *
        (1 + (1 + ‖X 0‖) * Real.exp (max 1 √(∫ y, ‖y‖ ^ 2 ∂p.meas) * T)) := by
  set K := max 1 √(∫ y, ‖y‖ ^ 2 ∂p.meas) with hK
  have hd (s : ℝ) : ‖drift (e s) p (X (gridTime a s))‖ ≤ K * (1 + ‖X (gridTime a s)‖) := by
    have h1 := norm_drift_le (e s) p (X (gridTime a s))
    have h2 : 1 ≤ K := le_max_left _ _
    have h3 : √(∫ y, ‖y‖ ^ 2 ∂p.meas) ≤ K := le_max_right _ _
    nlinarith [norm_nonneg (X (gridTime a s))]
  have hb {t : ℝ} (ht : t ∈ Icc 0 T) := (delay_bound ha (by positivity : 0 ≤ K) (fun t ht => hX t ht.1) (fun s _ => hd s) t ht).1
  refine ⟨hb ht, (hd t).trans ?_⟩
  have := hb (t := gridTime a t) ⟨gridTime_nonneg ha ht.1, (gridTime_le ha t).trans ht.2⟩
  gcongr

/-- the field along a delayed curve is measurable -/
theorem stronglyMeasurable_delayField (hp : HasGaussianMoment p.meas) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (X : ℝ → Lp V 2 P) :
    StronglyMeasurable fun z : ℝ × V => velocity (cut e z.1) (lawOf (X (gridTime a z.1))) p z.2 := by
  have h1 : StronglyMeasurable fun s : ℝ => lawOf (X (gridTime a s)) :=
    (StronglyMeasurable.of_discrete (f := fun n : ℤ => lawOf (X (a * n)))).comp_measurable
      (Int.measurable_floor.comp (measurable_id.div_const a))
  exact (continuous_velocity_triple hp).comp_stronglyMeasurable
    ((((measurable_cut he).stronglyMeasurable.prodMk h1).comp_measurable measurable_fst).prodMk
      (stronglyMeasurable_id.comp_measurable measurable_snd))

/-- in a cell of the grid the curve in `L²` is the curve of the paths -/
theorem IsDelayed.ae_eq_path (hp : HasGaussianMoment p.meas) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X : ℝ → Lp V 2 P}
    (hX : IsDelayed e p a X) (ha : 0 < a) {Y : ℝ → Ω → V} (h0 : Y 0 = X 0)
    (hY : ∀ w, ∀ t ≥ 0, IntervalIntegrable (fun s => velocity (cut e s) (lawOf (X (gridTime a s))) p (Y (gridTime a s) w)) volume 0 t ∧
      Y t w = Y 0 w + ∫ s in (0 : ℝ)..t, velocity (cut e s) (lawOf (X (gridTime a s))) p (Y (gridTime a s) w)) {t : ℝ} (ht : 0 ≤ t) :
    Y t =ᵐ[P] X t := by
  have cell (k : ℕ) (hk : Y (a * k) =ᵐ[P] X (a * k)) {t : ℝ} (h1 : a * k ≤ t) (h2 : t ≤ a * (k + 1)) : Y t =ᵐ[P] X t := by
    have hk0 : (0 : ℝ) ≤ a * k := by positivity
    have e1 := hX t (hk0.trans h1)
    have e2 := hX (a * k) hk0
    have hi := e2.1.symm.trans e1.1
    have eX : X t = X (a * k) + ∫ s in Ioc (a * k) t, drift (e s) p (X (gridTime a s)) := by
      rw [e1.2, e2.2, ← intervalIntegral.integral_of_le h1, add_assoc, intervalIntegral.integral_add_adjacent_intervals e2.1 hi]
    have hgrid : ∀ᵐ s ∂volume.restrict (Ioc (a * k) t), s ∈ Ioc (a * k) t ∧ gridTime a s = a * k := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton t))] with s hs hst
      exact ⟨hs, gridTime_eq ha hs.1.le ((lt_of_le_of_ne hs.2 hst).trans_le h2)⟩
    have h3 := Integrable.coeFn_integral_Lp (P := P) ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).1 hi)
      (X := fun s w => velocity (cut e s) (lawOf (X (gridTime a s))) p (X (a * k) w))
      ((stronglyMeasurable_delayField hp he X).comp_measurable
        (measurable_fst.prodMk ((Lp.stronglyMeasurable (X (a * k))).measurable.comp measurable_snd))).aestronglyMeasurable (by
        filter_upwards [hgrid] with s hs
        filter_upwards [coeFn_drift (e s) p (X (gridTime a s))] with w hw
        rw [hw, cut_of_nonneg e (hk0.trans hs.1.1.le), hs.2])
    rw [eX]
    filter_upwards [hk, h3, Lp.coeFn_add (X (a * k)) (∫ s in Ioc (a * k) t, drift (e s) p (X (gridTime a s)))] with w w1 w2 w3
    have d1 := hY w t (hk0.trans h1)
    have d2 := hY w (a * k) hk0
    rw [w3, Pi.add_apply, w2, d1.2, ← w1, d2.2, add_assoc, ← intervalIntegral.integral_add_adjacent_intervals d2.1 (d2.1.symm.trans d1.1),
      intervalIntegral.integral_of_le h1]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [hgrid] with s hs
    simp only [hs.2, d2.2]
  have key (k : ℕ) : Y (a * k) =ᵐ[P] X (a * k) := by
    induction k with
    | zero => simp [h0]
    | succ k ih => push_cast; exact cell k ih (by nlinarith) le_rfl
  obtain ⟨k, -, h1, h2⟩ := exists_cell ha ht
  exact cell k (key k) h1 h2.le

/-- growth of the fields along all delayed curves from the same initial variable -/
theorem exists_growth_delayed (hp : HasGaussianMoment p.meas) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (X₀ : Lp V 2 P) (S : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ X : ℝ → Lp V 2 P, X 0 = X₀ → IsDelayed e p a X → ∀ s ∈ Icc 0 S, ∀ x,
      ‖velocity (cut e s) (lawOf (X (gridTime a s))) p x‖ ≤ C * (1 + ‖x‖) := by
  set B := (1 + ‖X₀‖) * Real.exp (max 1 √(∫ y, ‖y‖ ^ 2 ∂p.meas) * S)
  obtain ⟨C, hC, h⟩ := exists_growth_of_moment hp (cut e S) (cut e 0).1 (B ^ 2)
  refine ⟨C, hC, fun a ha X h0 hX s hs x => h _ (cut_mem he hs.2).1 (cut_mem he hs.2).2 _ ?_ x⟩
  rw [← norm_sq_eq_integral_lawOf]
  have := (hX.norm_le ha (t := gridTime a s) ⟨gridTime_nonneg ha hs.1, (gridTime_le ha s).trans hs.2⟩).1
  rw [h0] at this
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

/-- **the paths of a delayed curve** solve the scheme at every label -/
theorem IsDelayed.exists_paths (hp : HasGaussianMoment p.meas) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X : ℝ → Lp V 2 P}
    (hX : IsDelayed e p a X) (ha : 0 < a) : ∃ Y : ℝ → Ω → V, (∀ w, Y 0 w = X 0 w) ∧ (∀ t ≥ 0, Y t =ᵐ[P] X t) ∧
      ∀ w, ∀ t ≥ 0, IntervalIntegrable (fun s => velocity (cut e s) (lawOf (X (gridTime a s))) p (Y (gridTime a s) w)) volume 0 t ∧
        Y t w = Y 0 w + ∫ s in (0 : ℝ)..t, velocity (cut e s) (lawOf (X (gridTime a s))) p (Y (gridTime a s) w) := by
  have hF : ∀ x : V, ∀ t ≥ 0, IntervalIntegrable (fun s => velocity (cut e s) (lawOf (X (gridTime a s))) p x) volume 0 t := by
    intro x t ht
    obtain ⟨D, -, hD⟩ := exists_growth_delayed hp he (X 0) t
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    refine Integrable.of_bound ((stronglyMeasurable_delayField hp he X).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (D * (1 + ‖x‖)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hD a ha X rfl hX s hs x
  choose Z hZ0 hZ using fun x : V => exists_delay_curve hF x ha
  exact ⟨fun t w => Z (X 0 w) t, fun w => hZ0 _, fun t ht => hX.ae_eq_path hp he ha (Y := fun t w => Z (X 0 w) t)
    (by funext w; rw [hZ0]) (fun w t ht => hZ (X 0 w) t ht) ht, fun w t ht => hZ (X 0 w) t ht⟩

/-- **l. 10434–10454**: the delayed curves exist, with bounds uniform in the delay in `L²` and along almost every path -/
theorem delayed_curves {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (X₀ : Lp V 2 P) :
    (∀ a : ℝ, 0 < a → a ≤ 1 → ∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsDelayed e p a X) ∧
    ∀ T ≥ 0, ∃ C : ℝ, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ X : ℝ → Lp V 2 P, X 0 = X₀ → IsDelayed e p a X →
      (∀ t ∈ Icc 0 T, ‖X t‖ ≤ C ∧ ‖drift (e t) p (X (gridTime a t))‖ ≤ C) ∧
      ∃ Y : ℝ → Ω → V, (∀ t ∈ Icc 0 T, Y t =ᵐ[P] X t) ∧
        ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, ‖Y t w‖ + a⁻¹ * ‖Y t w - Y (gridTime a t) w‖ ≤ C * (1 + ‖X₀ w‖) := by
  constructor
  · intro a ha _
    exact exists_delay_curve (F := fun s x => drift (e s) p x) (fun x t ht => intervalIntegrable_drift he p continuousOn_const le_rfl ht) X₀ ha
  intro T hT
  set K := max 1 √(∫ y, ‖y‖ ^ 2 ∂p.meas) with hK
  set B := (1 + ‖X₀‖) * Real.exp (K * T) with hB
  obtain ⟨C, hC, hCb⟩ := exists_growth_delayed hp he X₀ T
  have hB0 : 0 ≤ B := by positivity
  have hK1 : 1 ≤ K := le_max_left _ _
  refine ⟨max (K * (1 + B)) ((1 + C) * Real.exp (C * T)), fun a ha _ X h0 hX => ⟨fun t ht => ?_, ?_⟩⟩
  · have h := hX.norm_le ha ht
    rw [h0] at h
    exact ⟨h.1.trans (le_trans (by nlinarith) (le_max_left _ _)), h.2.trans (le_max_left _ _)⟩
  obtain ⟨Y, y0, y1, y2⟩ := hX.exists_paths hp he ha
  refine ⟨Y, fun t ht => y1 t ht.1, ae_of_all _ fun w t ht => ?_⟩
  have h := delay_bound (X := fun t => Y t w) ha hC (fun t ht => y2 w t ht.1) (fun s hs => hCb a ha X h0 hX s hs _) t ht
  simp only [y0, h0] at h
  have h3 : a⁻¹ * ‖Y t w - Y (gridTime a t) w‖ ≤ C * ((1 + ‖X₀ w‖) * Real.exp (C * T)) := by
    rw [inv_mul_le_iff₀ ha]; linarith [h.2]
  calc _ ≤ (1 + ‖X₀ w‖) * Real.exp (C * T) + C * ((1 + ‖X₀ w‖) * Real.exp (C * T)) := add_le_add h.1 h3
    _ = (1 + C) * Real.exp (C * T) * (1 + ‖X₀ w‖) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end SGF.CoolStart
