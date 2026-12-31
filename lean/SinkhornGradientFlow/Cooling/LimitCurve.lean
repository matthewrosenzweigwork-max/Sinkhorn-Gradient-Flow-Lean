module
public import SinkhornGradientFlow.Cooling.Converge

/-! # Limits of the delayed curves (l. 10455–10482) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- along an ultrafilter the delayed curves converge in `L²`, uniformly on bounded intervals -/
theorem exists_ultralimit {p : PTwo V} (hp : HasGaussianMoment p.meas) {e : ℝ → Coeff} (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X₀ : Lp V 2 P}
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0)) {X : ℕ → ℝ → Lp V 2 P} (hX₀ : ∀ n, X n 0 = X₀)
    (hX : ∀ n, IsDelayed e p (a n) (X n)) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ Y : ℝ → Lp V 2 P, ∀ T ≥ 0, ∀ η > 0, ∀ᶠ n in (U : Filter ℕ), ∀ t ∈ Icc 0 T, ‖X n t - Y t‖ ≤ η := by
  have : Nonempty (PTwo V) := ⟨p⟩
  have ha0' := ha0.mono_left hU
  choose y y0 y1 y2 using fun n => (hX n).exists_paths hp he (ha n)
  choose B hB0 hB using exists_delayed_lipschitz (P := P) e p X₀
  choose D hD hDb using exists_path_bounds (P := P) hp he X₀
  have hpath (T : ℝ) (n : ℕ) (w : Ω) := hDb T (a n) (ha n) (X n) (hX₀ n) (hX n) (fun t => y n t w) (X₀ w) (by rw [y0, hX₀]) (y2 n w)
  have hg (c : ℝ) : MemLp (fun w => c * (1 + ‖X₀ w‖)) 2 P :=
    ((memLp_const (1 : ℝ)).add (Lp.memLp X₀).norm).const_mul c
  -- the limits of the laws
  have hr : ∀ t : ℝ, 0 ≤ t → ∃ r : PTwo V, Tendsto (fun n => lawOf (X n t)) U (𝓝 r) := by
    intro t ht
    have hle : ((U.map fun n => lawOf (X n t) : Ultrafilter (PTwo V)) : Filter (PTwo V)) ≤
        𝓟 (closure {q : PTwo V | ∃ Z : Lp V 2 P, lawOf Z = q ∧ ∀ᵐ w ∂P, ‖Z w‖ ≤ D t * (1 + ‖X₀ w‖)}) := by
      rw [le_principal_iff]
      refine Filter.mem_map.2 (Filter.Eventually.of_forall fun n => subset_closure ⟨X n t, rfl, ?_⟩)
      filter_upwards [y1 n t ht] with w hw
      rw [← hw]
      exact (hpath t n w t ⟨ht, le_rfl⟩).1
    obtain ⟨r, -, hr⟩ := (isCompact_closure_dominated (hg (D t))).ultrafilter_le_nhds _ hle
    exact ⟨r, hr⟩
  choose! r hr using hr
  have hrL : ∀ T, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (r s) (r t) ≤ B T * |s - t| := fun T s hs t ht =>
    le_of_tendsto' ((hr s hs.1).dist (hr t ht.1)) fun n =>
      ((dist_lawOf_le _ _).trans_eq (dist_eq_norm _ _).symm).trans ((hB T (a n) (ha n) (X n) (hX₀ n) (hX n)).2.1 s hs t ht)
  have hrc : ContinuousOn r (Ici 0) := continuousOn_of_lipschitz fun T _ => ⟨B T, hB0 T, hrL T⟩
  -- the laws at the times of the grid
  have hlaw : ∀ T ≥ 0, ∀ η > 0, ∀ᶠ n in (U : Filter ℕ), ∀ t ∈ Icc 0 T, dist (lawOf (X n (gridTime (a n) t))) (r t) ≤ η := by
    intro T hT η hη
    have h1 := eventually_forall_dist_le (L := (U : Filter ℕ)) (f := fun n t => lawOf (X n t)) (g := r) (C := B T) (T := T)
      (fun n s hs t ht => ((dist_lawOf_le _ _).trans_eq (dist_eq_norm _ _).symm).trans ((hB T (a n) (ha n) (X n) (hX₀ n) (hX n)).2.1 s hs t ht))
      (hrL T) (fun t ht => hr t ht.1) (half_pos hη)
    have h2 : ∀ᶠ n in (U : Filter ℕ), B T * a n < η / 2 := by
      have : Tendsto (fun n => B T * a n) U (𝓝 0) := by simpa using ha0'.const_mul (B T)
      exact this.eventually (gt_mem_nhds (half_pos hη))
    filter_upwards [h1, h2] with n h3 h4 t ht
    have h5 := ((dist_lawOf_le (X n (gridTime (a n) t)) (X n t)).trans_eq (dist_eq_norm _ _).symm).trans
      ((hB T (a n) (ha n) (X n) (hX₀ n) (hX n)).2.2 t ht)
    linarith [dist_triangle (lawOf (X n (gridTime (a n) t))) (lawOf (X n t)) (r t), h3 t ht]
  -- the characteristics of the limiting laws
  obtain ⟨C, K, hCK⟩ := exists_field_constants hp e hrc
  have hm := stronglyMeasurable_curveVel hp he hrc
  have hgr : ∀ T, ∀ t ∈ Icc 0 T, ∀ x, ‖curveVel e r p t x‖ ≤ C T * (1 + ‖x‖) := fun T t ht => (hCK T t ht _ (cut_mem he ht.2)).1
  obtain ⟨Φ, h0, hsol, -, hcont, -⟩ := exists_characteristics hm hgr fun T R t ht => ((hCK T t ht _ (cut_mem he ht.2)).2 R).1
  have hΦb (T : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : V) : ‖Φ t x‖ ≤ Real.exp (C T * T) * (1 + ‖x‖) := by
    have hT := ht.1.trans ht.2
    have := (hsol T hT x).one_add_norm_le hm hgr ⟨le_rfl, hT⟩ ht
    simp only [h0] at this
    linarith
  have hY : ∀ t : ℝ, ∃ Z : Lp V 2 P, 0 ≤ t → Z =ᵐ[P] fun w => Φ t (X₀ w) := by
    intro t
    by_cases ht : 0 ≤ t
    · have hΦc : Continuous (Φ t) := hcont.comp_continuous (f := fun x => (t, x)) (by fun_prop) fun x => ⟨ht, mem_univ x⟩
      have hmem : MemLp (fun w => Φ t (X₀ w)) 2 P := (hg (Real.exp (C t * t))).mono'
        (hΦc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable X₀)) (ae_of_all _ fun w => hΦb t t ⟨ht, le_rfl⟩ _)
      exact ⟨hmem.toLp _, fun _ => hmem.coeFn_toLp⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose Y hY using hY
  refine ⟨Y, fun T hT η hη => ?_⟩
  set c := D T + Real.exp (C T * T) with hc
  have hc1 : 1 ≤ c := by linarith [hD T, Real.exp_pos (C T * T)]
  obtain ⟨M, hM⟩ := (hg c).eLpNorm_indicator_norm_ge_le (ε := ENNReal.ofReal (η / 2)) (by simpa using hη)
  filter_upwards [eventually_path_close hp he ha ha0' hX₀ hX y0 y2 hrc hT (hlaw T hT) h0 (hsol T hT) M (half_pos hη)] with n hn t ht
  have h2 := norm_le_of_tail (P := P) (half_pos hη).le hM (Z := X n t - Y t) ?_
  · linarith
  filter_upwards [Lp.coeFn_sub (X n t) (Y t), y1 n t ht.1, hY t ht.1] with w w1 w2 w3
  rw [w1, Pi.sub_apply, ← w2, w3]
  have h4 : (c * (1 + ‖X₀ w‖) : ℝ) = ‖c * (1 + ‖X₀ w‖)‖ := by rw [Real.norm_of_nonneg (by positivity)]
  by_cases hw : w ∈ {x | M ≤ ‖c * (1 + ‖X₀ x‖)‖₊}
  · rw [indicator_of_mem hw]
    have h5 := norm_sub_le (y n t w) (Φ t (X₀ w))
    have h6 := (hpath T n w t ht).1
    have h7 := hΦb T t ht (X₀ w)
    have : c * (1 + ‖X₀ w‖) = D T * (1 + ‖X₀ w‖) + Real.exp (C T * T) * (1 + ‖X₀ w‖) := by rw [hc]; ring
    linarith
  · rw [indicator_of_notMem hw, add_zero]
    refine hn t ht w ?_
    have h5 : ‖c * (1 + ‖X₀ w‖)‖ < M := not_le.1 hw
    rw [← h4] at h5
    nlinarith [norm_nonneg (X₀ w)]

/-- **l. 10455–10482**: along a subsequence the laws and the fields of the delayed curves converge, and the curves converge in `L²` to a characteristic curve -/
theorem delayed_limit {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (X₀ : Lp V 2 P)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n ∧ a n ≤ 1) (ha0 : Tendsto a atTop (𝓝 0)) (X : ℕ → ℝ → Lp V 2 P) (hX₀ : ∀ n, X n 0 = X₀)
    (hX : ∀ n, IsDelayed e p (a n) (X n)) :
    ∃ (σ : ℕ → ℕ) (Y : ℝ → Lp V 2 P), StrictMono σ ∧ Y 0 = X₀ ∧ IsCharacteristicCurve e p Y ∧ ContinuousOn (fun t => lawOf (Y t)) (Ici 0) ∧ ∀ T ≥ 0,
      TendstoUniformlyOn (fun n t => lawOf (X (σ n) t)) (fun t => lawOf (Y t)) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n t => lawOf (X (σ n) (gridTime (a (σ n)) t))) (fun t => lawOf (Y t)) atTop (Icc 0 T) ∧
      (∀ R δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ x : V, ‖x‖ ≤ R →
        ‖velocity (e t) (lawOf (X (σ n) (gridTime (a (σ n)) t))) p x - velocity (e t) (lawOf (Y t)) p x‖ ≤ δ) ∧
      TendstoUniformlyOn (fun n t => X (σ n) t) Y atTop (Icc 0 T) := by
  obtain ⟨Y, hY⟩ := exists_ultralimit hp he (fun n => (ha n).1) ha0 hX₀ hX (hyperfilter ℕ) Nat.hyperfilter_le_atTop
  obtain ⟨σ, hσ, hσY⟩ := extraction_forall_of_frequently (P := fun k n => ∀ t ∈ Icc (0 : ℝ) k, ‖X n t - Y t‖ ≤ 1 / ((k : ℝ) + 1))
    fun k => (hY k (Nat.cast_nonneg k) _ (by positivity)).frequently.filter_mono Nat.hyperfilter_le_atTop
  choose B hB0 hB using exists_delayed_lipschitz (P := P) e p X₀
  have hBn (T : ℝ) (n : ℕ) := hB T (a n) (ha n).1 (X n) (hX₀ n) (hX n)
  have haσ : Tendsto (fun n => a (σ n)) atTop (𝓝 0) := ha0.comp hσ.tendsto_atTop
  -- uniform convergence in `L²`
  have hunif : ∀ T : ℝ, ∀ η > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, dist (X (σ n) t) (Y t) < η := by
    intro T η hη
    obtain ⟨N, hN⟩ := exists_nat_ge T
    filter_upwards [eventually_ge_atTop N, (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hη)] with n h1 h2 t ht
    rw [dist_eq_norm]
    exact (hσY n t ⟨ht.1, ht.2.trans (hN.trans (Nat.cast_le.2 h1))⟩).trans_lt h2
  have hunifg : ∀ T : ℝ, ∀ η > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, dist (X (σ n) (gridTime (a (σ n)) t)) (Y t) < η := by
    intro T η hη
    have h2 : ∀ᶠ n in atTop, B T * a (σ n) < η / 2 := by
      have : Tendsto (fun n => B T * a (σ n)) atTop (𝓝 0) := by simpa using haσ.const_mul (B T)
      exact this.eventually (gt_mem_nhds (half_pos hη))
    filter_upwards [hunif T (η / 2) (half_pos hη), h2] with n h3 h4 t ht
    linarith [dist_triangle (X (σ n) (gridTime (a (σ n)) t)) (X (σ n) t) (Y t), h3 t ht, (hBn T (σ n)).2.2 t ht]
  have hpt {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n => X (σ n) t) atTop (𝓝 (Y t)) :=
    Metric.tendsto_nhds.2 fun η hη => (hunif t η hη).mono fun n hn => hn t ⟨ht, le_rfl⟩
  have hptg {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n => X (σ n) (gridTime (a (σ n)) t)) atTop (𝓝 (Y t)) :=
    Metric.tendsto_nhds.2 fun η hη => (hunifg t η hη).mono fun n hn => hn t ⟨ht, le_rfl⟩
  have hYc : ContinuousOn Y (Ici 0) := continuousOn_of_lipschitz fun T _ => ⟨B T, hB0 T, fun s hs t ht =>
    le_of_tendsto' ((hpt hs.1).dist (hpt ht.1)) fun n => (hBn T (σ n)).2.1 s hs t ht⟩
  have hY0 : Y 0 = X₀ := tendsto_nhds_unique (hpt le_rfl) (by simp only [hX₀]; exact tendsto_const_nhds)
  -- the equation
  have heq : ∀ t ≥ 0, Y t = Y 0 + ∫ s in (0 : ℝ)..t, drift (e s) p (Y s) := by
    intro t ht
    have h1 : Tendsto (fun n => X (σ n) t) atTop (𝓝 (X₀ + ∫ s in (0 : ℝ)..t, drift (e s) p (Y s))) := by
      have h2 : Tendsto (fun n => ∫ s in (0 : ℝ)..t, drift (e s) p (X (σ n) (gridTime (a (σ n)) s))) atTop
          (𝓝 (∫ s in (0 : ℝ)..t, drift (e s) p (Y s))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B t) (.of_forall fun n => ?_)
          (.of_forall fun n => ae_of_all _ fun s hs => ?_) intervalIntegrable_const (ae_of_all _ fun s hs => ?_)
        · exact (hX (σ n) t ht).1.aestronglyMeasurable_restrict_uIoc
        · rw [uIoc_of_le ht] at hs
          exact (hBn t (σ n)).1 s ⟨hs.1.le, hs.2⟩
        · rw [uIoc_of_le ht] at hs
          exact ((continuous_drift (e s) p).tendsto _).comp (hptg hs.1.le)
      refine (h2.const_add X₀).congr fun n => ?_
      rw [(hX (σ n) t ht).2, hX₀]
    rw [hY0]
    exact tendsto_nhds_unique (hpt ht) h1
  have hlc : ContinuousOn (fun t => lawOf (Y t)) (Ici 0) := continuous_lawOf.comp_continuousOn hYc
  have hlg : ∀ T : ℝ, ∀ η > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, dist (lawOf (Y t)) (lawOf (X (σ n) (gridTime (a (σ n)) t))) < η :=
    fun T η hη => (hunifg T η hη).mono fun n hn t ht => by
      rw [dist_comm]
      exact ((dist_lawOf_le _ _).trans_eq (dist_eq_norm _ _).symm).trans_lt (hn t ht)
  refine ⟨σ, Y, hσ, hY0, isCharacteristicCurve_of_eq he hYc heq, hlc, fun T hT => ⟨?_, ?_, fun R δ hδ => ?_, ?_⟩⟩
  · refine Metric.tendstoUniformlyOn_iff.2 fun η hη => (hunif T η hη).mono fun n hn t ht => ?_
    rw [dist_comm]
    exact ((dist_lawOf_le _ _).trans_eq (dist_eq_norm _ _).symm).trans_lt (hn t ht)
  · exact Metric.tendstoUniformlyOn_iff.2 fun η hη => hlg T η hη
  · obtain ⟨S, hS, hmem⟩ := exists_compact_params (e := e) hlc T
    obtain ⟨η, hη, h1⟩ := exists_field_close hp hS R hδ
    filter_upwards [hlg T η hη] with n hn t ht x hx
    have h2 := hmem t ht _ (cut_mem he ht.2)
    rw [max_eq_left ht.1, cut_of_nonneg e ht.1] at h2
    exact h1 _ _ _ h2 (hn t ht) x hx
  · exact Metric.tendstoUniformlyOn_iff.2 fun η hη => (hunif T η hη).mono fun n hn t ht => by rw [dist_comm]; exact hn t ht

/-- **existence** of a characteristic curve from every initial variable in `L²` -/
theorem exists_curve {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (X₀ : Lp V 2 P) :
    ∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsCharacteristicCurve e p X := by
  have h (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  choose X hX₀ hX using fun n : ℕ => (delayed_curves hp e he X₀).1 _ (h n).1 (h n).2
  obtain ⟨-, Y, -, hY0, hY, -⟩ := delayed_limit hp e he X₀ _ h tendsto_one_div_add_atTop_nhds_zero_nat X hX₀ hX
  exact ⟨Y, hY0, hY⟩

end SGF.CoolStart
