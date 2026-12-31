module
public import SinkhornGradientFlow.Strict.Transfer
public import SinkhornGradientFlow.Empirical.SelfSystem

/-! # Passage to the flow in Theorem 5.2 (l. 5937–5953) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {n : ℕ} {z : Fin n → V}

/-- limits of laws with mass near centers in a fixed ball have mass near some centers -/
theorem exists_centers_of_tendsto {qn : ℕ → PTwo V} {q : PTwo V} (hq : Tendsto qn atTop (𝓝 q)) {Cn : ℕ → Fin n → V} {R ρ ρ' m : ℝ}
    (hC : ∀ j i, ‖Cn j i - z i‖ ≤ R) (hρ : ρ < ρ') (hm : ∀ j, m ≤ (qn j).meas.real (⋃ i, Metric.closedBall (Cn j i) ρ)) :
    ∃ x : Fin n → V, (∀ i, ‖x i - z i‖ ≤ R) ∧ m ≤ q.meas.real (⋃ i, Metric.closedBall (x i) ρ') := by
  have hb : ∀ j, Cn j ∈ {u : Fin n → V | ∀ i, ‖u i - z i‖ ≤ R} := hC
  have hbd : Bornology.IsBounded {u : Fin n → V | ∀ i, ‖u i - z i‖ ≤ R} := by
    refine (Metric.isBounded_closedBall (x := z) (r := max R 0)).subset fun u hu => ?_
    rw [Metric.mem_closedBall, dist_pi_le_iff (le_max_right _ _)]
    exact fun i => (dist_eq_norm _ _).trans_le ((hu i).trans (le_max_left _ _))
  obtain ⟨x, -, σ, hσ, hx⟩ := tendsto_subseq_of_bounded hbd hb
  refine ⟨x, fun i => le_of_tendsto (((tendsto_pi_nhds.1 hx i).sub_const (z i)).norm) (Eventually.of_forall fun j => hC (σ j) i), ?_⟩
  have hw : Tendsto (fun j => ((qn (σ j) : PTwo V) : ProbabilityMeasure V)) atTop (𝓝 q) :=
    ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).tendsto q).comp (hq.comp hσ.tendsto_atTop)
  have hcl : IsClosed (⋃ i, Metric.closedBall (x i) ρ') := isClosed_iUnion_of_finite fun i => Metric.isClosed_closedBall
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw hcl
  have h2 : ∀ᶠ j in atTop, ENNReal.ofReal m ≤ ((qn (σ j) : ProbabilityMeasure V) : Measure V) (⋃ i, Metric.closedBall (x i) ρ') := by
    have h3 : ∀ᶠ j in atTop, dist (Cn (σ j)) x < ρ' - ρ := (tendsto_iff_dist_tendsto_zero.1 hx).eventually (gt_mem_nhds (sub_pos.2 hρ))
    filter_upwards [h3] with j hj
    refine (ENNReal.ofReal_le_ofReal (hm (σ j))).trans ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    refine measure_mono (iUnion_mono fun i => Metric.closedBall_subset_closedBall' ?_)
    linarith [(dist_le_pi_dist (Cn (σ j)) x i)]
  have h4 : ENNReal.ofReal m ≤ q.meas (⋃ i, Metric.closedBall (x i) ρ') :=
    (le_limsup_of_frequently_le h2.frequently).trans h1
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h4

/-- the flow inherits the bounds of the population iterates with small steps -/
theorem IsFlow.mass_near_centers {m₀ : ℝ} (hm₀ : 0 < m₀) (hp : IsStronglyLogConcave m₀ p) {q : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) {hs' c c₀ r θ : ℝ} (hh : 0 < hs') (hc₀ : 0 < c₀)
    (H : ∀ h : ℕ → ℝ, (∀ k, 0 < h k ∧ h k ≤ hs') → ∃ C : ℕ → Fin n → V, ∀ k, (∀ i, ‖C k i - z i‖ ≤ r / 2) ∧
      1 - θ ≤ (iterate ε p h (q 0) k).meas.real (⋃ i, Metric.closedBall (C k i) (c₀ * Real.exp (-c * time h k)))) {t : ℝ} (ht : 0 ≤ t) :
    ∃ x : Fin n → V, (∀ i, ‖x i - z i‖ ≤ r / 2) ∧ 1 - θ ≤ (q t).meas.real (⋃ i, Metric.closedBall (x i) (2 * c₀ * Real.exp (-c * t))) := by
  rcases ht.eq_or_lt with rfl | ht0
  · obtain ⟨C, hC⟩ := H (fun _ => hs') fun _ => ⟨hh, le_rfl⟩
    have h0 : time (fun _ => hs') 0 = 0 := by simp [time]
    refine ⟨C 0, (hC 0).1, (hC 0).2.trans ?_⟩
    rw [h0]
    refine measureReal_mono (iUnion_mono fun i => Metric.closedBall_subset_closedBall ?_) (measure_ne_top _ _)
    rw [mul_zero, Real.exp_zero]
    linarith
  · have h0 : Tendsto (fun j : ℕ => t / ((j : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds hh))
    have h1 : ∀ j : ℕ, ∃ C : ℕ → Fin n → V, ∀ k, (∀ i, ‖C k i - z i‖ ≤ r / 2) ∧
        1 - θ ≤ (iterate ε p (fun _ => t / (((j + J : ℕ) : ℝ) + 1)) (q 0) k).meas.real
          (⋃ i, Metric.closedBall (C k i) (c₀ * Real.exp (-c * time (fun _ => t / (((j + J : ℕ) : ℝ) + 1)) k))) := fun j =>
      H _ fun _ => ⟨by positivity, (hJ (j + J) (Nat.le_add_left _ _)).le⟩
    choose C hC using h1
    have ht' : ∀ j : ℕ, time (fun _ => t / ((j : ℝ) + 1)) (j + 1) = t := fun j => by
      simp only [time, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
    have hlim := (hq.tendsto_iterate hm₀ hp ht0).comp (tendsto_add_atTop_nat J)
    have he := Real.exp_pos (-c * t)
    obtain ⟨x, hx1, hx2⟩ := exists_centers_of_tendsto (z := z) (R := r / 2) (ρ := c₀ * Real.exp (-c * t)) (ρ' := 2 * c₀ * Real.exp (-c * t))
      (m := 1 - θ) hlim (Cn := fun j => C j (j + J + 1)) (fun j i => (hC j _).1 i) (by nlinarith [mul_pos hc₀ he]) fun j => by
        have h2 := (hC j (j + J + 1)).2
        rw [ht' (j + J)] at h2
        exact h2
    exact ⟨x, hx1, hx2⟩

/-- distinct points are separated -/
theorem exists_separation {z : Fin n → V} (hz : Function.Injective z) : ∃ R > 0, ∀ i j, i ≠ j → R ≤ ‖z i - z j‖ := by
  classical
  by_cases h : (Finset.univ.filter fun w : Fin n × Fin n => w.1 ≠ w.2).Nonempty
  · obtain ⟨w, hw, h1⟩ := Finset.exists_min_image _ (fun w : Fin n × Fin n => ‖z w.1 - z w.2‖) h
    refine ⟨‖z w.1 - z w.2‖, norm_pos_iff.2 (sub_ne_zero.2 fun e => (Finset.mem_filter.1 hw).2 (hz e)), fun i j hij => ?_⟩
    exact h1 (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)
  · refine ⟨1, one_pos, fun i j hij => absurd ?_ h⟩
    exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩

/-- most labels start in one of the balls -/
theorem exists_large_group [NeZero n] {a : Weights n} {c₀ β : ℝ}
    (hD : Pairwise (Function.onFun Disjoint fun i => Metric.closedBall (z i) c₀)) {N : ℕ} [NeZero N] (x : Fin N → V)
    (hm : ∀ i, a.1 i - β ≤ (empirical x).meas.real (Metric.closedBall (z i) c₀)) :
    ∃ (S : Finset (Fin N)) (grp : Fin N → Fin n), (1 - n * β) * N ≤ S.card ∧ ∀ j ∈ S, x j ∈ Metric.closedBall (z (grp j)) c₀ := by
  classical
  have hB : ∀ i, MeasurableSet (Metric.closedBall (z i) c₀) := fun i => Metric.isClosed_closedBall.measurableSet
  have hU : MeasurableSet (⋃ i, Metric.closedBall (z i) c₀) := MeasurableSet.iUnion hB
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 : 1 - n * β ≤ (empirical x).meas.real (⋃ i, Metric.closedBall (z i) c₀) := by
    rw [measureReal_def, measure_iUnion hD hB, tsum_fintype, ENNReal.toReal_sum fun i _ => measure_ne_top _ _]
    calc 1 - n * β = ∑ i, (a.1 i - β) := by rw [Finset.sum_sub_distrib, a.2.2]; simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hm i
  have h2 : (empirical x).meas.real (⋃ i, Metric.closedBall (z i) c₀) =
      (N : ℝ)⁻¹ * ((Finset.univ.filter fun j => ∃ i, x j ∈ Metric.closedBall (z i) c₀).card : ℝ) := by
    have h3 : (empirical x).meas.real (⋃ i, Metric.closedBall (z i) c₀) =
        ∫ y, (⋃ i, Metric.closedBall (z i) c₀).indicator (fun _ => (1 : ℝ)) y ∂(empirical x).meas := by
      rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one]
    rw [h3, integral_empirical, Finset.card_filter]
    simp [Set.indicator_apply]
  refine ⟨Finset.univ.filter fun j => ∃ i, x j ∈ Metric.closedBall (z i) c₀,
    fun j => if h : ∃ i, x j ∈ Metric.closedBall (z i) c₀ then h.choose else 0, ?_, fun j hj => ?_⟩
  · rw [h2, inv_mul_eq_div, le_div_iff₀ hN] at h1
    exact h1
  · have h := (Finset.mem_filter.1 hj).2
    have e : (if h : ∃ i, x j ∈ Metric.closedBall (z i) c₀ then h.choose else 0) = h.choose := dite_eq_left h
    change x j ∈ Metric.closedBall (z (if h : ∃ i, x j ∈ Metric.closedBall (z i) c₀ then h.choose else 0)) c₀
    rw [e]
    exact h.choose_spec

end SGF
