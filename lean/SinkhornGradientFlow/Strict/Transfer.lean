module
public import SinkhornGradientFlow.Strict.Basin
public import SinkhornGradientFlow.Strict.Cutoff
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Flow.Tracking

/-! # Iterates and particles in the basin of a strict equilibrium

The unforced consequences of `exists_basin` for the population iteration, for labelled particles and for the flow;
manuscript l. 5815–5886 and 5937–5953. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {n : ℕ} {a : Weights n} {z : Fin n → V} {κ : ℝ}

/-- the composition of the maps `id + h_j V` along the population iteration -/
def iterateMap (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) (q₀ : PTwo V) : ℕ → V → V
  | 0 => id
  | k + 1 => fun x => iterateMap ε p h q₀ k x + h k • velocity ε (iterate ε p h q₀ k) p (iterateMap ε p h q₀ k x)

theorem measurePreserving_iterateMap (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) (q₀ : PTwo V) (k : ℕ) :
    MeasurePreserving (iterateMap ε p h q₀ k) q₀.meas (iterate ε p h q₀ k).meas := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    have h1 : Measurable fun x : V => x + h k • velocity ε (iterate ε p h q₀ k) p x :=
      measurable_id.add ((measurable_velocity ε _ p).const_smul (h k))
    have h2 : MeasurePreserving (fun x : V => x + h k • velocity ε (iterate ε p h q₀ k) p x) (iterate ε p h q₀ k).meas
        (iterate ε p h q₀ (k + 1)).meas := ⟨h1, (step_meas ε p (h k) _).symm⟩
    exact h2.comp ih

theorem measurePreserving_label {N : ℕ} [NeZero N] (x : Fin N → V) :
    MeasurePreserving x (labelLaw N) (empirical x).meas := by
  have h := measurePreserving_lawOf (toLabel x)
  rwa [lawOf_toLabel, show (toLabel x : Fin N → V) = x from funext (toLabel_apply x)] at h

/-- population laws and labelled particles near a strict equilibrium -/
theorem exists_transfer_core (hp : HasGaussianMoment p.meas) (hs : IsStrictEquilibrium ε p z a.1 (discrete a z) κ) {hs' : ℝ}
    (hh : 0 < hs') (hh2 : hs' < 2 / forceBound ε p a z) {r : ℝ} (hr : 0 < r) (hdis : ∀ i j, i ≠ j → r ≤ ‖z i - z j‖)
    {lam : ℝ} (hl : 0 < lam) (K : ℝ≥0) :
    ∃ δ c c₀ : ℝ, 0 < δ ∧ 0 < c ∧ 0 < c₀ ∧ c₀ ≤ r / 4 ∧ Pairwise (Function.onFun Disjoint fun i => Metric.closedBall (z i) c₀) ∧
      ∀ (ε' : Coeff) (p' : PTwo V), |ε'.1 - ε.1| ≤ δ → dist p' p ≤ δ →
        ∫⁻ y, ENNReal.ofReal (Real.exp (lam * ‖y‖ ^ 2)) ∂p'.meas ≤ K →
      ∀ h : ℕ → ℝ, (∀ k, 0 < h k ∧ h k ≤ hs') →
      (∀ (q₀ : PTwo V) (β : ℝ), β ≤ δ → (∀ i, a.1 i - β ≤ q₀.meas.real (Metric.closedBall (z i) c₀)) →
        ∃ C : ℕ → Fin n → V, ∀ k, (∀ i, ‖C k i - z i‖ ≤ r / 2) ∧
          1 - n * β ≤ (iterate ε' p' h q₀ k).meas.real (⋃ i, Metric.closedBall (C k i) (c₀ * Real.exp (-c * time h k)))) ∧
      ∀ (N : ℕ) [NeZero N] (x : Fin N → V), (∀ i, a.1 i - δ ≤ (empirical x).meas.real (Metric.closedBall (z i) c₀)) →
        ∀ k i j j', x j ∈ Metric.closedBall (z i) c₀ → x j' ∈ Metric.closedBall (z i) c₀ →
          dist (particles ε' p' h x k j) (particles ε' p' h x k j') ≤ 2 * c₀ * Real.exp (-c * time h k) := by
  obtain ⟨δ, c, c₀, hδ, hc, hc₀, hsum, H⟩ := exists_basin hp hs hh hh2 hr hl K
  have hcr : c₀ ≤ r / 4 := (le_add_of_nonneg_right (by positivity)).trans hsum
  have hD : Pairwise (Function.onFun Disjoint fun i => Metric.closedBall (z i) c₀) := fun i j hij => by
    refine Metric.closedBall_disjoint_closedBall ?_
    rw [dist_eq_norm]
    linarith [hdis i j hij]
  have hB : ∀ i, MeasurableSet (Metric.closedBall (z i) c₀) := fun i => Metric.isClosed_closedBall.measurableSet
  refine ⟨δ, c, c₀, hδ, hc, hc₀, hcr, hD, fun ε' p' hε' hp' hmom h hh' => ⟨fun q₀ β hβ hm => ?_, fun N _ x hm k i j j' hj hj' => ?_⟩⟩
  · obtain ⟨C, hC⟩ := H V q₀.meas (fun i => Metric.closedBall (z i) c₀) hB hD (fun i => by linarith [hm i]) ε' p' hε' hp' hmom
      (iterateMap ε' p' h q₀) (iterate ε' p' h q₀) (fun _ _ => 0) h univ 0 (measurePreserving_iterateMap ε' p' h q₀) hh'
      le_rfl hδ.le (ae_of_all _ fun _ => mem_univ _) (fun i w _ hw => mem_closedBall_iff_norm.1 hw)
      (fun i k w _ _ => ⟨norm_zero.le, by rw [add_zero]; rfl⟩)
    simp only [zero_div, add_zero] at hC
    refine ⟨C, fun k => ⟨fun i => (hC k i).1, ?_⟩⟩
    have h1 : 1 - n * β ≤ q₀.meas.real (⋃ i, Metric.closedBall (z i) c₀) := by
      rw [measureReal_def, measure_iUnion hD hB, tsum_fintype, ENNReal.toReal_sum fun i _ => measure_ne_top _ _]
      calc 1 - n * β = ∑ i, (a.1 i - β) := by rw [Finset.sum_sub_distrib, a.2.2]; simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => hm i
    refine h1.trans ?_
    have hU : MeasurableSet (⋃ i, Metric.closedBall (C k i) (c₀ * Real.exp (-c * time h k))) :=
      MeasurableSet.iUnion fun i => Metric.isClosed_closedBall.measurableSet
    rw [measureReal_def, measureReal_def, ← (measurePreserving_iterateMap ε' p' h q₀ k).measure_preimage hU.nullMeasurableSet]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun w hw => ?_)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    exact mem_iUnion.2 ⟨i, mem_closedBall_iff_norm.2 ((hC k i).2 w (mem_univ w) hi)⟩
  · have hx : ∀ i, MeasurableSet (x ⁻¹' Metric.closedBall (z i) c₀) := fun i => (measurable_of_finite x) (hB i)
    obtain ⟨C, hC⟩ := H (Fin N) (labelLaw N) (fun i => x ⁻¹' Metric.closedBall (z i) c₀) hx
      (fun i j hij => (hD hij).preimage x) (fun i => by
        rw [measureReal_def, (measurePreserving_label x).measure_preimage (hB i).nullMeasurableSet]; exact hm i)
      ε' p' hε' hp' hmom (particles ε' p' h x) (fun k => empirical (particles ε' p' h x k)) (fun _ _ => 0) h univ 0
      (fun k => measurePreserving_label _) hh' le_rfl hδ.le (ae_of_all _ fun _ => mem_univ _)
      (fun i w _ hw => mem_closedBall_iff_norm.1 hw) (fun i k w _ _ => ⟨norm_zero.le, by rw [add_zero]; rfl⟩)
    simp only [zero_div, add_zero] at hC
    have h1 := (hC k i).2 j (mem_univ _) hj
    have h2 := (hC k i).2 j' (mem_univ _) hj'
    rw [← dist_eq_norm] at h1 h2
    calc _ ≤ _ := dist_triangle_right _ _ (C k i)
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring

/-- mass near the points gives a large mean of the cutoff function -/
theorem le_integral_siteCutoff {r ρ θ : ℝ} (hr : 0 < r) (hρ : ρ ≤ r) {q : PTwo V} {C : Fin n → V} (hC : ∀ i, ‖C i - z i‖ ≤ r / 2)
    (h : 1 - θ ≤ q.meas.real (⋃ i, Metric.closedBall (C i) ρ)) : 1 - θ ≤ ∫ x, siteCutoff z r x ∂q.meas := by
  have hU : MeasurableSet (⋃ i, Metric.closedBall (C i) ρ) := MeasurableSet.iUnion fun i => Metric.isClosed_closedBall.measurableSet
  refine h.trans ?_
  calc _ = ∫ x, (⋃ i, Metric.closedBall (C i) ρ).indicator (fun _ => (1 : ℝ)) x ∂q.meas := by
        rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ _ := by
        refine integral_mono ((integrable_const _).indicator hU) (integrable_siteCutoff z hr q) fun x => ?_
        by_cases hx : x ∈ ⋃ i, Metric.closedBall (C i) ρ
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
          rw [indicator_of_mem hx, siteCutoff_eq_one hr (i := i)]
          refine (norm_sub_le_norm_sub_add_norm_sub _ (C i) _).trans ?_
          linarith [mem_closedBall_iff_norm.1 hi, hC i]
        · rw [indicator_of_notMem hx]; exact (siteCutoff_mem z r x).1

/-- the Euler iterates with equal steps converge to the flow -/
theorem IsFlow.tendsto_iterate {m : ℝ} (hm : 0 < m) (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j : ℕ => iterate ε p (fun _ => t / (j + 1)) (q 0) (j + 1)) atTop (𝓝 (q t)) := by
  obtain ⟨C, hC, h1⟩ := hq.exists_local_tracking hm hp t
  have h0 : Tendsto (fun j : ℕ => t / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
  have ht' : ∀ j : ℕ, time (fun _ => t / ((j : ℝ) + 1)) (j + 1) = t := fun j => by
    simp only [time, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
  rw [tendsto_iff_dist_tendsto_zero]
  have h2 : Tendsto (fun j : ℕ => √(C * (t / ((j : ℝ) + 1)))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (h0.const_mul C)
    rw [mul_zero, Real.sqrt_zero] at this
    exact this
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2
  filter_upwards [h0.eventually (gt_mem_nhds one_pos)] with j hj
  have h3 := h1 (q 0) p (by simp) (by simp) (t / ((j : ℝ) + 1)) (by positivity) hj.le (fun _ => t / ((j : ℝ) + 1))
    (fun _ => ⟨by positivity, le_rfl⟩) (j + 1) (ht' j).le
  rw [ht', dist_self, dist_self] at h3
  exact Real.le_sqrt_of_sq_le (h3.trans (le_of_eq (by ring)))

end SGF
