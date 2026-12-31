module
public import TauCeti.Analysis.ODE.NonlinearCaratheodory.Basic
public import TauCeti.Analysis.ODE.Gronwall.Integrable
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Characteristics of a field that is only measurable in time (l. 10469–10470)

The field has linear growth and is Lipschitz on balls, uniformly on bounded intervals of times. The integral equation has
one solution from every point; the solution depends continuously on time and position, and different points stay apart.
The local theorem of TauCeti on a ball asks for a smallness condition that involves the Lipschitz constant of this ball;
here linear growth keeps the solutions in a ball, so the global theorem is applied to the retracted field. -/

@[expose] public section
open MeasureTheory TauCeti Filter Topology Set
open scoped NNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the integral equation on `[0,T]` -/
def Solves (v : ℝ → V → V) (T : ℝ) (y : ℝ → V) : Prop :=
  ContinuousOn y (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, v s (y s)

theorem Solves.mono {v : ℝ → V → V} {S T : ℝ} {y : ℝ → V} (h : Solves v T y) (hS : S ≤ T) : Solves v S y :=
  ⟨h.1.mono (Icc_subset_Icc_right hS), fun t ht => h.2 t ⟨ht.1, ht.2.trans hS⟩⟩

variable {v : ℝ → V → V} {C : ℝ → ℝ} {K : ℝ → ℝ → ℝ≥0} (hm : StronglyMeasurable (Function.uncurry v))
  (hg : ∀ T, ∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ C T * (1 + ‖x‖))
  (hL : ∀ T R, ∀ t ∈ Icc 0 T, LipschitzOnWith (K T R) (v t) (Metric.closedBall 0 R))
include hg

theorem growth_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ C T := by
  have := (norm_nonneg _).trans (hg T 0 ⟨le_rfl, hT⟩ 0)
  simpa using this

include hm

/-- the field along a continuous curve is integrable -/
theorem integrableOn_field {T : ℝ} {y : ℝ → V} (hy : ContinuousOn y (Icc 0 T)) :
    IntegrableOn (fun s => v s (y s)) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have h1 : AEStronglyMeasurable (fun s => v s (y s)) (volume.restrict (Icc 0 T)) :=
    (hm.measurable.comp_aemeasurable (aemeasurable_id.prodMk
      (hy.aestronglyMeasurable measurableSet_Icc).aemeasurable)).aestronglyMeasurable
  refine Integrable.of_bound h1 (C T * (1 + B)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have := growth_nonneg hg hT
  exact (hg T s hs _).trans (by gcongr; exact hB s hs)

theorem intervalIntegrable_field {T : ℝ} {y : ℝ → V} (hy : ContinuousOn y (Icc 0 T)) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) : IntervalIntegrable (fun s => v s (y s)) volume s t :=
  ((integrableOn_field hm hg hy).mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable

theorem Solves.sub_eq {T : ℝ} {y : ℝ → V} (h : Solves v T y) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    y t - y s = ∫ r in s..t, v r (y r) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
  rw [h.2 t ht, h.2 s hs, ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_field hm hg h.1 h0 hs)
    (intervalIntegrable_field hm hg h.1 hs ht)]
  abel

/-- the growth of a solution, in both directions of time -/
theorem Solves.one_add_norm_le {T : ℝ} {y : ℝ → V} (h : Solves v T y) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    1 + ‖y t‖ ≤ (1 + ‖y s‖) * Real.exp (C T * T) := by
  have hC := growth_nonneg hg (hs.1.trans hs.2)
  have hsub := uIcc_subset_Icc hs ht
  have hc : ContinuousOn (fun r => 1 + ‖y r‖) (uIcc s t) := continuousOn_const.add (h.1.mono hsub).norm
  have h1 := le_mul_exp_abs_integral_of_le_add_abs_integral_mul (u := fun r => 1 + ‖y r‖) (β := fun _ => C T) (α := 1 + ‖y s‖)
    (t₀ := s) (t := t) (integrableOn_const isCompact_uIcc.measure_lt_top.ne) (ae_of_all _ fun _ => hC)
    ((hc.const_smul (C T)).integrableOn_compact isCompact_uIcc) (fun _ _ => by positivity) (fun r hr => by
      have e := h.sub_eq hm hg hs (hsub hr)
      have h2 : ‖y r - y s‖ ≤ |∫ x in s..r, C T * (1 + ‖y x‖)| := by
        rw [e]
        refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ ?_
        · exact (ae_restrict_mem measurableSet_uIoc).mono fun x hx =>
            hg T x (hsub (uIcc_subset_uIcc_left hr (uIoc_subset_uIcc hx))) _
        · exact ((hc.const_smul (C T)).mono (uIcc_subset_uIcc_left hr)).intervalIntegrable
      linarith [norm_le_norm_add_norm_sub' (y r) (y s)])
  refine h1.trans ?_
  gcongr
  rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul, abs_of_nonneg hC, mul_comm]
  gcongr
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

include hL

/-- the distance of two solutions in a ball, in both directions of time -/
theorem Solves.norm_sub_le {T R : ℝ} {y z : ℝ → V} (hy : Solves v T y) (hz : Solves v T z)
    (hyR : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R) (hzR : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ R) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖y t - z t‖ ≤ ‖y s - z s‖ * Real.exp (K T R * T) := by
  have hsub := uIcc_subset_Icc hs ht
  have hc : ContinuousOn (fun r => ‖y r - z r‖) (uIcc s t) := ((hy.1.mono hsub).sub (hz.1.mono hsub)).norm
  have h1 := le_mul_exp_abs_integral_of_le_add_abs_integral_mul (u := fun r => ‖y r - z r‖) (β := fun _ => (K T R : ℝ))
    (α := ‖y s - z s‖) (t₀ := s) (t := t) (integrableOn_const isCompact_uIcc.measure_lt_top.ne)
    (ae_of_all _ fun _ => (K T R).coe_nonneg)
    ((hc.const_smul (K T R : ℝ)).integrableOn_compact isCompact_uIcc) (fun _ _ => norm_nonneg _) (fun r hr => by
      have hr' := hsub hr
      have e : (y r - z r) - (y s - z s) = ∫ x in s..r, (v x (y x) - v x (z x)) := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_field hm hg hy.1 hs hr') (intervalIntegrable_field hm hg hz.1 hs hr'),
          ← hy.sub_eq hm hg hs hr', ← hz.sub_eq hm hg hs hr']
        abel
      have h2 : ‖(y r - z r) - (y s - z s)‖ ≤ |∫ x in s..r, (K T R : ℝ) * ‖y x - z x‖| := by
        rw [e]
        refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ ?_
        · refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
          have hx' := hsub (uIcc_subset_uIcc_left hr (uIoc_subset_uIcc hx))
          exact (hL T R x hx').norm_sub_le (mem_closedBall_zero_iff.2 (hyR x hx')) (mem_closedBall_zero_iff.2 (hzR x hx'))
        · exact ((hc.const_smul (K T R : ℝ)).mono (uIcc_subset_uIcc_left hr)).intervalIntegrable
      linarith [norm_le_norm_add_norm_sub' (y r - z r) (y s - z s)])
  refine h1.trans ?_
  gcongr
  rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul, abs_of_nonneg (K T R).coe_nonneg, mul_comm]
  gcongr
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- **uniqueness** -/
theorem Solves.eqOn {T : ℝ} {y z : ℝ → V} (hy : Solves v T y) (hz : Solves v T z) (h0 : y 0 = z 0) : EqOn y z (Icc 0 T) := by
  intro t ht
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hz.1
  have := hy.norm_sub_le hm hg hL hz (fun t ht => (hA t ht).trans (le_max_left A B)) (fun t ht => (hB t ht).trans (le_max_right A B))
    ⟨le_rfl, ht.1.trans ht.2⟩ ht
  rw [h0, sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- **existence** on `[0,T]`: the theorem of Carathéodory for the field composed with the retraction onto a ball -/
theorem exists_solves {T : ℝ} (hT : 0 ≤ T) (x : V) : ∃ y, Solves v T y ∧ y 0 = x := by
  set R := (1 + ‖x‖) * Real.exp (C T * T) with hR
  have hR0 : 0 ≤ R := by positivity
  set π : V → V := centeredRadialRetraction 0 R with hπ
  have hπR (z : V) : ‖π z‖ ≤ R := mem_closedBall_zero_iff.1 (centeredRadialRetraction_mem_closedBall hR0 z)
  have hπz (z : V) : ‖π z‖ ≤ ‖z‖ := by
    have := dist_centeredRadialRetraction (x₀ := (0 : V)) hR0 z
    rw [dist_zero_right, dist_zero_right] at this
    exact this.trans_le (min_le_left _ _)
  have hπc : Continuous π := (lipschitzWith_centeredRadialRetraction (x₀ := (0 : V)) hR0).continuous
  have hwm : StronglyMeasurable (Function.uncurry fun t z => v t (π z)) :=
    hm.comp_measurable (measurable_fst.prodMk (hπc.measurable.comp measurable_snd))
  have hwg : ∀ S, ∀ t ∈ Icc 0 S, ∀ z, ‖v t (π z)‖ ≤ C S * (1 + ‖z‖) := fun S t ht z =>
    (hg S t ht _).trans (by have := growth_nonneg hg (ht.1.trans ht.2); gcongr; exact hπz z)
  obtain ⟨y, hy, he⟩ := exists_continuousOn_forall_mem_Icc_eq_picard_of_lipschitzWith (F := fun t z => v t (π z))
    (L := fun _ => K T R * 2) (fun z => integrableOn_field hwm hwg continuousOn_const)
    (integrableOn_const measure_Icc_lt_top.ne)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (hL T R t ht).comp_centeredRadialRetraction hR0)
    (⟨le_rfl, hT⟩ : (0 : ℝ) ∈ Icc 0 T) x
  have h0 : y 0 = x := by rw [he 0 ⟨le_rfl, hT⟩, ODE.picard_apply]; simp
  have hs : Solves (fun t z => v t (π z)) T y := ⟨hy, fun t ht => by rw [h0]; exact he t ht⟩
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) : π (y t) = y t := by
    refine centeredRadialRetraction_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    have := hs.one_add_norm_le hwm hwg ⟨le_rfl, hT⟩ ht
    rw [h0] at this
    linarith
  refine ⟨y, ⟨hy, fun t ht => (hs.2 t ht).trans ?_⟩, h0⟩
  congr 1
  refine intervalIntegral.integral_congr fun s hs' => ?_
  rw [uIcc_of_le ht.1] at hs'
  simp only [hb s ⟨hs'.1, hs'.2.trans ht.2⟩]

/-- **the characteristics** -/
theorem exists_characteristics : ∃ Φ : ℝ → V → V, (∀ x, Φ 0 x = x) ∧ (∀ T ≥ 0, ∀ x, Solves v T fun t => Φ t x) ∧
    (∀ T ≥ 0, ∀ y, Solves v T y → ∀ t ∈ Icc 0 T, y t = Φ t (y 0)) ∧ ContinuousOn (Function.uncurry Φ) (Ici 0 ×ˢ univ) ∧
    ∀ t ≥ 0, Function.Injective (Φ t) := by
  choose y hy hy0 using fun (n : ℕ) (x : V) => exists_solves hm hg hL (Nat.cast_nonneg n) x
  set Φ : ℝ → V → V := fun t x => y ⌈t⌉₊ x t with hΦ
  have hΦy {T : ℝ} (n : ℕ) (hn : T ≤ n) (x : V) {t : ℝ} (ht : t ∈ Icc 0 T) : Φ t x = y n x t := by
    have h1 : t ≤ ⌈t⌉₊ := Nat.le_ceil t
    have h2 : ((⌈t⌉₊ : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (Nat.ceil_le.2 (ht.2.trans hn))
    exact (hy _ x).eqOn hm hg hL ((hy n x).mono h2) (by rw [hy0, hy0]) ⟨ht.1, h1⟩
  have h0 (x : V) : Φ 0 x = x := by simp only [hΦ, hy0]
  have hsol (T : ℝ) (hT : T ≥ 0) (x : V) : Solves v T fun t => Φ t x := by
    obtain ⟨n, hn⟩ := exists_nat_ge T
    have h1 := (hy n x).mono hn
    refine ⟨h1.1.congr fun t ht => hΦy n hn x ht, fun t ht => ?_⟩
    beta_reduce
    rw [hΦy n hn x ht, h0, h1.2 t ht, hy0]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [hΦy n hn x ⟨hs.1, hs.2.trans ht.2⟩]
  have hbd {T : ℝ} {x : V} {R : ℝ} (hx : ‖x‖ ≤ R) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖Φ t x‖ ≤ (1 + R) * Real.exp (C T * T) := by
    have hT := ht.1.trans ht.2
    have h1 := (hsol T hT x).one_add_norm_le hm hg ⟨le_rfl, hT⟩ ht
    rw [h0] at h1
    have : (1 + ‖x‖) * Real.exp (C T * T) ≤ (1 + R) * Real.exp (C T * T) := by gcongr
    linarith
  refine ⟨Φ, h0, hsol, fun T hT z hz t ht => hz.eqOn hm hg hL (hsol T hT (z 0)) (h0 _).symm ht, ?_, fun t ht x x' hx => ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, -⟩
    set T := t + 1
    have hT : 0 ≤ T := by have := mem_Ici.1 ht; simp only [T]; linarith
    set R := (1 + (‖x‖ + 1)) * Real.exp (C T * T)
    have h1 : ContinuousWithinAt (fun z : ℝ × V => Φ z.1 x) (Ici 0 ×ˢ univ) (t, x) := by
      have h2 : ContinuousWithinAt (fun s => Φ s x) (Ici 0) t :=
        ((hsol T hT x).1 t ⟨ht, by simp [T]⟩).mono_of_mem_nhdsWithin (by
          filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one t))] with s hs
          exact ⟨hs.1, (mem_Iio.1 hs.2).le⟩)
      have h2' : ContinuousWithinAt (fun s => Φ s x) (Ici 0) (Prod.fst (t, x)) := h2
      exact h2'.comp (f := Prod.fst) (s := Ici 0 ×ˢ univ) continuous_fst.continuousWithinAt fun z hz => (mem_prod.1 hz).1
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h3 : Tendsto (fun z : ℝ × V => ‖z.2 - x‖ * Real.exp (K T R * T) + ‖Φ z.1 x - Φ t x‖) (𝓝[Ici 0 ×ˢ univ] (t, x)) (𝓝 0) := by
      have h4 : Tendsto (fun z : ℝ × V => ‖z.2 - x‖) (𝓝[Ici 0 ×ˢ univ] (t, x)) (𝓝 0) := by
        have : Continuous fun z : ℝ × V => ‖z.2 - x‖ := by fun_prop
        simpa using (this.tendsto (t, x)).mono_left nhdsWithin_le_nhds
      simpa using (h4.mul_const (Real.exp (K T R * T))).add (tendsto_iff_norm_sub_tendsto_zero.1 h1)
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h3
    have h5 : {z : ℝ × V | z.1 < T ∧ ‖z.2 - x‖ < 1} ∈ 𝓝 (t, x) := by
      have hc : Continuous fun z : ℝ × V => ‖z.2 - x‖ := by fun_prop
      exact ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt hc continuous_const)).mem_nhds
        ⟨lt_add_one t, by simp⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h5] with z hz hz'
    have hzT : z.1 ∈ Icc 0 T := ⟨hz.1, hz'.1.le⟩
    have hzx : ‖z.2‖ ≤ ‖x‖ + 1 := by linarith [norm_le_norm_add_norm_sub' z.2 x, hz'.2]
    have h6 := (hsol T hT z.2).norm_sub_le hm hg hL (hsol T hT x) (R := R) (hbd hzx) (hbd (by linarith)) ⟨le_rfl, hT⟩ hzT
    rw [h0, h0] at h6
    calc ‖Function.uncurry Φ z - Function.uncurry Φ (t, x)‖ ≤ ‖Φ z.1 z.2 - Φ z.1 x‖ + ‖Φ z.1 x - Φ t x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by gcongr
  · have h1 := (hsol t ht x).norm_sub_le hm hg hL (hsol t ht x') (R := (1 + max ‖x‖ ‖x'‖) * Real.exp (C t * t))
      (hbd (le_max_left _ _)) (hbd (le_max_right _ _)) ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
    rw [h0, h0, hx, sub_self, norm_zero, zero_mul] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

end SGF.CoolStart
