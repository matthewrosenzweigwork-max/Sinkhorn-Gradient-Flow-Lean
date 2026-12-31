module

public import SinkhornGradientFlow.Slow.IntegralEq
public import SinkhornGradientFlow.Slow.MakeRun
public import SinkhornGradientFlow.Slow.DampedCalc

/-! # Proposition C.11: a comparison in the supremum norm with a barrier (used for l. 18312–18326) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

/-- Gronwall's inequality in the supremum norm up to a possible first exit, in the form of a barrier `B e^{Cv}` -/
theorem barrier_sup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {X G : ℝ → Ω → ℝ} (mG : Measurable (Function.uncurry G)) {S A ε C B : ℝ} (S0 : 0 ≤ S) (C0 : 0 ≤ C) (ε0 : 0 ≤ ε) (hB : A + ε * S < B)
    (h1 : ∀ᵐ w ∂P, ∀ v ∈ Icc 0 S, |X v w| ≤ A + |∫ u in (0 : ℝ)..v, G u w|)
    (h2 : ∀ v ∈ Icc 0 S, (∀ᵐ w ∂P, |X v w| ≤ B * Real.exp (C * v)) → ∀ᵐ w ∂P, |G v w| ≤ ε + C * (B * Real.exp (C * v)))
    (h3 : ∀ u ∈ Ico 0 S, ∀ η > 0, ∀ᶠ r in 𝓝[>] u, ∀ᵐ w ∂P, |X r w - X u w| ≤ η) (B0 : 0 ≤ B) :
    ∀ v ∈ Icc 0 S, ∀ᵐ w ∂P, |X v w| ≤ B * Real.exp (C * v) := by
  have cE : Continuous fun u => ε + C * (B * Real.exp (C * u)) := by fun_prop
  -- the gain
  have gain : ∀ v ∈ Icc 0 S, (∀ r ∈ Ico 0 v, ∀ᵐ w ∂P, |X r w| ≤ B * Real.exp (C * r)) → ∀ᵐ w ∂P, |X v w| ≤ B * Real.exp (C * v) - (B - (A + ε * S)) := fun v hv hr => by
    have hS : MeasurableSet {p : ℝ × Ω | v ≤ p.1 ∨ |G p.1 p.2| ≤ ε + C * (B * Real.exp (C * p.1))} :=
      (measurableSet_le measurable_const measurable_fst).union (measurableSet_le mG.abs (cE.measurable.comp measurable_fst))
    have sw := ae_swap_of (P := P) hS (b := 0) (c := v) fun u hu => by
      rcases hu.2.lt_or_eq with h | h
      · exact (h2 u ⟨hu.1, hu.2.trans hv.2⟩ (hr u ⟨hu.1, h⟩)).mono fun w hw => .inr hw
      · exact .of_forall fun w => .inl h.ge
    filter_upwards [h1, sw] with w a1 a2
    have a3 : |∫ u in (0 : ℝ)..v, G u w| ≤ ∫ u in (0 : ℝ)..v, (ε + C * (B * Real.exp (C * u))) := by
      have ne : ∀ᵐ u : ℝ, u ≠ v := by simp [ae_iff, measure_singleton]
      refine intervalIntegral.norm_integral_le_of_norm_le (f := fun u => G u w) hv.1 ?_ (cE.intervalIntegrable _ _)
      filter_upwards [a2, ne] with u b1 b2 hu
      exact (b1 ⟨hu.1.le, hu.2⟩).resolve_left fun h => b2 (le_antisymm hu.2 h)
    have ftc : ∫ u in (0 : ℝ)..v, (ε + C * (B * Real.exp (C * u))) = (ε * v + B * Real.exp (C * v)) - (ε * 0 + B * Real.exp (C * 0)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => ε * u + B * Real.exp (C * u)) (fun u _ => ?_) (cE.intervalIntegrable _ _)
      have d1 : HasDerivAt (fun u : ℝ => C * u) C u := by simpa using (hasDerivAt_id u).const_mul C
      have d2 : HasDerivAt (fun u : ℝ => ε * u) ε u := by simpa using (hasDerivAt_id u).const_mul ε
      exact (d2.fun_add (d1.exp.const_mul B)).congr_deriv (by ring)
    rw [ftc, mul_zero, mul_zero, Real.exp_zero] at a3
    have a4 : ε * v ≤ ε * S := mul_le_mul_of_nonneg_left hv.2 ε0
    linarith [a1 v hv]
  refine time_induction (A := fun v => ∀ᵐ w ∂P, |X v w| ≤ B * Real.exp (C * v)) ?_ ?_ ?_
  · exact (gain 0 ⟨le_rfl, S0⟩ fun r hr => absurd hr.2 (not_lt.2 hr.1)).mono fun w hw => by linarith
  · intro u hu hr
    have hg := gain u ⟨hu.1, hu.2.le⟩ fun r h => hr r ⟨h.1, h.2.le⟩
    filter_upwards [h3 u hu (B - (A + ε * S)) (by linarith), self_mem_nhdsWithin] with r a1 a2
    filter_upwards [hg, a1] with w b1 b2
    have b3 : B * Real.exp (C * u) ≤ B * Real.exp (C * r) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt a2) C0)) B0
    have b4 : |X r w| ≤ |X u w| + |X r w - X u w| := by
      calc |X r w| = |X u w + (X r w - X u w)| := by rw [add_sub_cancel]
        _ ≤ _ := abs_add_le _ _
    linarith
  · intro u hu hr
    exact (gain u ⟨hu.1.le, hu.2⟩ hr).mono fun w hw => by linarith

namespace Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the damped field along a path agrees with a function that is measurable in time and label -/
theorem Space.exists_g (Λ : D.Space) (s : D.Selection) {H : ℝ → Λ.Ω → ℝ} (mH : Measurable (Function.uncurry H)) (hH : ∀ u, MemLp (H u) 400 Λ.P) :
    ∃ x : ℝ × Λ.Ω → ℝ, Measurable x ∧ ∀ᵐ w ∂Λ.P, ∀ u, Λ.g s (H u) w = x (u, w) := by
  obtain ⟨x, mx, ex⟩ := Λ.exists_col mH
  have mθ : ∀ γ, Measurable fun u => Λ.theta s (H u) γ := fun γ => by
    classical
    have := Λ.meas_solve s mH (y := fun u => Λ.colAdj s (H u) (Λ.U (H u)) + D.kappa • Λ.m s (H u)) (fun γ => (Λ.meas_colAdj_U s mH hH γ).add ((Λ.meas_dAt mH γ).const_mul D.kappa)) γ
    simp only [Space.theta]
    convert this
  have m1 := measurable_comb (Ω := Λ.Ω) (orders J e e' 49 49) (fun α => Λ.meas_coefU mH α) mx
  have m2 := measurable_comb (Ω := Λ.Ω) (Finset.univ : Finset s.idxR) mθ fun γ => mx γ
  refine ⟨_, m1.sub m2, ex.mono fun w hw u => ?_⟩
  rw [Λ.g_eq, Space.U, Space.colMap]
  simp only [hw]
  rfl

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- the bounds of (ng:eq:vertical) along an evolution -/
theorem vertical_run : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ) (R : Run s cs Ccut t Λ T), ∀ u ∈ Icc 0 T,
    0 ≤ cP Ccut t C ∧ (∀ᵐ w ∂Λ.P, |lastCoord ((R.st u).V w)| ≤ cP Ccut t C * (1 + (R.st u).v)) ∧ ∀ γ, |Λ.m s (R.st u).H γ| ≤ cP Ccut t C * t ^ (1 / 2 : ℝ) := by
  obtain ⟨Cc, h0⟩ := speed s hcs
  obtain ⟨Cc', h0'⟩ := block_confined s hcs
  refine ⟨max Cc (max Cc' 1), fun Ccut hC => ?_⟩
  have C0 : 0 < Ccut := one_pos.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans hC))
  obtain ⟨K₀, K, t₁, t10, h1⟩ := h0 Ccut ((le_max_left _ _).trans hC)
  obtain ⟨C₂, t₂, t20, h2⟩ := h0' Ccut ((le_max_left _ _).trans ((le_max_right _ _).trans hC))
  obtain ⟨C₂', -, hP⟩ : Pl Ccut fun t => 1 + |cP Ccut t C₂| := (Pl.const _).add ((Pl.self C₂).mono fun t _ => (abs_abs _).le)
  obtain ⟨C₃, t₃, t30, h3⟩ := vertical s hcs Ccut K₀ C₂'
  obtain ⟨C₄, -, h4⟩ := common_factor [C₃]
  obtain ⟨t₄, t40, t41, h5⟩ := cut_large C0 0
  refine ⟨C₄, min (min t₁ t₂) (min t₃ t₄), lt_min (lt_min t10 t20) (lt_min t30 t40), fun t ht ht₁ Λ T R u hu => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, ⟨g1, g2⟩, g3, g4⟩ := ht
  have hL := h5 t ⟨t0, g4⟩
  have t1 : t ≤ 1 := (g4.trans_le t41).le
  obtain ⟨q1, hq⟩ := h4 Ccut t hL
  have hq := (hq C₃ (List.mem_singleton.2 rfl)).1
  have t9 : 0 ≤ t ^ (9 / 2 : ℝ) := Real.rpow_nonneg t0.le _
  have vert := h3 t ⟨t0, g3⟩ ht₁ Λ (R.st u) ((h1 t ⟨t0, g1⟩ ht₁ Λ T R).1 u hu) (by
    filter_upwards [(h2 t ⟨t0, g2⟩ ht₁ Λ T R).2 u hu] with w hw
    refine hw.trans ?_
    have a1 : t ^ 26 ≤ t ^ (9 / 2 : ℝ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge t0 t1 (by norm_num)
    have a2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hP t hL)) t9
    have a3 := mul_le_mul_of_nonneg_right (le_abs_self (cP Ccut t C₂)) t9
    dsimp only at a2
    linarith)
  exact ⟨by linarith, vert.2.2.1.mono fun w hw => hw.trans (mul_le_mul_of_nonneg_right hq (add_nonneg zero_le_one (R.st u).v_nonneg)),
    fun γ => (vert.2.2.2 γ).trans (mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg t0.le _))⟩

end Data

end SGF.SlowText
