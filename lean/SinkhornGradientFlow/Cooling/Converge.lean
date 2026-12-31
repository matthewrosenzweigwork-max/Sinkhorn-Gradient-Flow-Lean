module
public import SinkhornGradientFlow.Cooling.DelayedLimit
public import SinkhornGradientFlow.Cooling.Perturbed

/-! # The delayed curves follow the characteristics of the limiting laws (l. 10459–10482) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {e : ℝ → Coeff} {p : PTwo V}

/-- uniform convergence of the laws gives uniform convergence of the paths from a ball -/
theorem eventually_path_close {L : Filter ℕ} (hp : HasGaussianMoment p.meas) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X₀ : Lp V 2 P}
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha0 : Tendsto a L (𝓝 0)) {X : ℕ → ℝ → Lp V 2 P} (hX₀ : ∀ n, X n 0 = X₀) (hX : ∀ n, IsDelayed e p (a n) (X n))
    {Y : ℕ → ℝ → Ω → V} (y0 : ∀ n w, Y n 0 w = X n 0 w)
    (hY : ∀ n w, ∀ t ≥ 0, IntervalIntegrable (fun s => velocity (cut e s) (lawOf (X n (gridTime (a n) s))) p (Y n (gridTime (a n) s) w)) volume 0 t ∧
      Y n t w = Y n 0 w + ∫ s in (0 : ℝ)..t, velocity (cut e s) (lawOf (X n (gridTime (a n) s))) p (Y n (gridTime (a n) s) w))
    {r : ℝ → PTwo V} (hr : ContinuousOn r (Ici 0)) {T : ℝ} (hT : 0 ≤ T)
    (hlaw : ∀ η > 0, ∀ᶠ n in L, ∀ t ∈ Icc 0 T, dist (lawOf (X n (gridTime (a n) t))) (r t) ≤ η)
    {Φ : ℝ → V → V} (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, Solves (curveVel e r p) T fun t => Φ t x) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in L, ∀ t ∈ Icc 0 T, ∀ w, ‖X₀ w‖ ≤ M → ‖Y n t w - Φ t (X₀ w)‖ ≤ η := by
  obtain ⟨C, K, hCK⟩ := exists_field_constants hp e hr
  have hm := stronglyMeasurable_curveVel hp he hr
  have hg : ∀ T, ∀ t ∈ Icc 0 T, ∀ x, ‖curveVel e r p t x‖ ≤ C T * (1 + ‖x‖) := fun T t ht => (hCK T t ht _ (cut_mem he ht.2)).1
  obtain ⟨D, hD, hDb⟩ := exists_path_bounds hp he X₀ T
  rcases lt_or_ge M 0 with hM | hM
  · exact .of_forall fun n t _ w hw => absurd ((norm_nonneg _).trans hw) (not_le.2 hM)
  set R := max (D * (1 + M)) ((1 + M) * Real.exp (C T * T)) with hR
  set E := Real.exp (K T R * T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  obtain ⟨S, hS, hmem⟩ := exists_compact_params (e := e) hr T
  set δ := η / (2 * (T + 1) * E) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨η₁, hη₁, hclose⟩ := exists_field_close hp hS R hδ0
  have h1 : ∀ᶠ n in L, (T + 1) * (K T R * (D * (1 + M) * a n)) * E < η / 2 := by
    have : Tendsto (fun n => (T + 1) * (K T R * (D * (1 + M) * a n)) * E) L (𝓝 0) := by
      simpa using ((((ha0.const_mul (D * (1 + M))).const_mul (K T R : ℝ)).const_mul (T + 1)).mul_const E)
    exact this.eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [h1, hlaw (η₁ / 2) (half_pos hη₁)] with n h2 h3 t ht w hw
  have hpath := hDb (a n) (ha n) (X n) (hX₀ n) (hX n) (fun t => Y n t w) (X₀ w) (by rw [y0, hX₀]) (hY n w)
  have hM' : D * (1 + ‖X₀ w‖) ≤ D * (1 + M) := by gcongr
  have ha' := (ha n).le
  have hgr {s : ℝ} (hs : s ∈ Icc 0 T) : gridTime (a n) s ∈ Icc 0 T := ⟨gridTime_nonneg (ha n) hs.1, (gridTime_le (ha n) s).trans hs.2⟩
  have hsol := hΦ (X₀ w)
  have key := norm_sub_le_of_perturbed (v := curveVel e r p) (w := fun s => velocity (cut e s) (lawOf (X n (gridTime (a n) s))) p)
    (y := fun t => Y n t w) (z := fun t => Φ t (X₀ w)) (y' := fun s => Y n (gridTime (a n) s) w) (T := T) (R := R) (δ := δ)
    (κ := D * (1 + M) * a n) (K := K T R) hδ0.le (by positivity) (fun t ht => hY n w t ht.1)
    (fun t ht => ⟨intervalIntegrable_field hm hg hsol.1 ⟨le_rfl, hT⟩ ht, hsol.2 t ht⟩) (by simp only [y0, hX₀, h0])
    (fun s hs => ((hpath _ (hgr hs)).1.trans hM').trans (le_max_left _ _))
    (fun s hs => by
      have := hsol.one_add_norm_le hm hg ⟨le_rfl, hT⟩ hs
      simp only [h0] at this
      have h4 : (1 + ‖X₀ w‖) * Real.exp (C T * T) ≤ (1 + M) * Real.exp (C T * T) := by gcongr
      exact (by linarith : ‖Φ s (X₀ w)‖ ≤ (1 + M) * Real.exp (C T * T)).trans (le_max_right _ _))
    (fun s hs => ((hCK T s hs _ (cut_mem he hs.2)).2 R).1)
    (fun s hs => by
      have h5 := hmem s hs _ (cut_mem he hs.2)
      rw [max_eq_left hs.1] at h5
      simp only [curveVel, max_eq_left hs.1]
      refine hclose _ _ _ h5 ?_ _ (((hpath _ (hgr hs)).1.trans hM').trans (le_max_left _ _))
      rw [dist_comm]
      linarith [h3 s hs])
    (fun s hs => by
      rw [norm_sub_rev]
      exact (hpath s hs).2.trans (mul_le_mul_of_nonneg_right hM' ha')) t ht
  refine key.trans ?_
  have h6 : (T + 1) * δ * E = η / 2 := by rw [hδ]; field_simp
  have h7 : 0 ≤ (δ + K T R * (D * (1 + M) * a n)) * E := by positivity
  calc T * (δ + K T R * (D * (1 + M) * a n)) * E ≤ (T + 1) * (δ + K T R * (D * (1 + M) * a n)) * E := by nlinarith
    _ = (T + 1) * δ * E + (T + 1) * (K T R * (D * (1 + M) * a n)) * E := by ring
    _ ≤ η := by linarith

end SGF.CoolStart
