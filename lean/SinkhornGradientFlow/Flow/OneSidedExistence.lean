module
public import SinkhornGradientFlow.Flow.OneSided

/-! # Existence for a continuous, one-sided Lipschitz field in a Hilbert space

Solutions of the equation with delay `a` converge as `a ↓ 0`, uniformly on bounded intervals. This is the comparison
of two Euler interpolations in the proof of Theorem 2.1 of the manuscript (lines 3035–3057). -/

public section
open MeasureTheory Filter Topology Set
open scoped NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {F : ℝ → H → H} {C : ℝ} {x₀ : H}

/-- the properties of the solutions with delay used below -/
def IsDelaySolution (F : ℝ → H → H) (C : ℝ) (x₀ : H) (a T : ℝ) (Y : ℝ → H) : Prop :=
  Continuous Y ∧ (∀ t ≤ 0, Y t = x₀) ∧ (∀ t, ‖Y t‖ + C ≤ (‖x₀‖ + C) * Real.exp (max t 0)) ∧
    ∀ t ∈ Icc 0 T, Y t = x₀ + ∫ s in (0 : ℝ)..t, F s (Y (s - a))

namespace IsDelaySolution
variable {a b T : ℝ} {Y Z : ℝ → H}

theorem mono (h : IsDelaySolution F C x₀ a T Y) {S : ℝ} (hS : S ≤ T) : IsDelaySolution F C x₀ a S Y :=
  ⟨h.1, h.2.1, h.2.2.1, fun t ht => h.2.2.2 t ⟨ht.1, ht.2.trans hS⟩⟩

theorem norm_field_le (h : IsDelaySolution F C x₀ a T Y) (hC : 0 ≤ C) (hg : ∀ t x, 0 ≤ t → ‖F t x‖ ≤ ‖x‖ + C)
    (ha : 0 ≤ a) {s : ℝ} (hs : s ∈ Icc 0 T) : ‖F s (Y (s - a))‖ ≤ (‖x₀‖ + C) * Real.exp T := by
  refine (hg s _ hs.1).trans ((h.2.2.1 _).trans ?_)
  have : 0 ≤ ‖x₀‖ + C := by positivity
  gcongr
  exact max_le (by linarith [hs.2]) (hs.1.trans hs.2)

theorem continuous_field (h : IsDelaySolution F C x₀ a T Y) (hF : Continuous (Function.uncurry F)) :
    Continuous fun s => F s (Y (s - a)) :=
  hF.comp (continuous_id.prodMk (h.1.comp (continuous_id.sub continuous_const)))

/-- uniform Lipschitz bound in time -/
theorem norm_sub_le (h : IsDelaySolution F C x₀ a T Y) (hC : 0 ≤ C) (hg : ∀ t x, 0 ≤ t → ‖F t x‖ ≤ ‖x‖ + C)
    (hF : Continuous (Function.uncurry F)) (ha : 0 ≤ a) (hT : 0 ≤ T) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) :
    ‖Y t - Y s‖ ≤ (‖x₀‖ + C) * Real.exp T * (t - s) := by
  have hc := h.continuous_field hF
  have e (u : ℝ) (hu : u ≤ T) : Y u = x₀ + ∫ r in (0 : ℝ)..max u 0, F r (Y (r - a)) := by
    rcases le_total u 0 with h0 | h0
    · rw [h.2.1 u h0, max_eq_right h0]; simp
    · rw [max_eq_left h0]; exact h.2.2.2 u ⟨h0, hu⟩
  rw [e t ht, e s (hst.trans ht), add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hm : max s 0 ≤ max t 0 := max_le_max_right 0 hst
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := max s 0) (b := max t 0)
    (f := fun r => F r (Y (r - a))) (C := (‖x₀‖ + C) * Real.exp T) fun r hr => by
      rw [uIoc_of_le hm] at hr
      exact h.norm_field_le hC hg ha ⟨(le_max_right s 0).trans hr.1.le, hr.2.trans (max_le ht hT)⟩
  refine h1.trans ?_
  have h2 : |max t 0 - max s 0| ≤ t - s := by
    rw [abs_of_nonneg (sub_nonneg.2 hm)]
    rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht' | ht'
    · rw [max_eq_right hs, max_eq_right ht']; linarith
    · rw [max_eq_right hs, max_eq_left ht']; linarith
    · rw [max_eq_left hs, max_eq_right ht']; linarith
    · rw [max_eq_left hs, max_eq_left ht']
  have : 0 ≤ (‖x₀‖ + C) * Real.exp T := by positivity
  gcongr

/-- comparison of two delays -/
theorem norm_sub_sq_le [CompleteSpace H] (hY : IsDelaySolution F C x₀ a T Y) (hZ : IsDelaySolution F C x₀ b T Z)
    (hC : 0 ≤ C) (hg : ∀ t x, 0 ≤ t → ‖F t x‖ ≤ ‖x‖ + C) (hF : Continuous (Function.uncurry F)) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hT : 0 ≤ T) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Icc 0 T, ∀ x y, ⟪x - y, F t x - F t y⟫ ≤ K * ‖x - y‖ ^ 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖Y t - Z t‖ ^ 2 ≤ gronwallBound 0 (4 * K)
      (4 * K * ((‖x₀‖ + C) * Real.exp T * (a + b)) ^ 2 + 4 * ((‖x₀‖ + C) * Real.exp T) ^ 2 * (a + b)) t := by
  set M := (‖x₀‖ + C) * Real.exp T
  have hM : 0 ≤ M := by positivity
  have key := norm_sub_sq_le_gronwallBound (K := 4 * K) (η := 4 * K * (M * (a + b)) ^ 2 + 4 * M ^ 2 * (a + b))
    hY.1.continuousOn hZ.1.continuousOn
    (fun s hs => hasDerivWithinAt_of_eq_add_integral (hY.continuous_field hF).continuousOn hY.2.2.2 hs)
    (fun s hs => hasDerivWithinAt_of_eq_add_integral (hZ.continuous_field hF).continuousOn hZ.2.2.2 hs) ?_ t ht
  · rwa [hY.2.1 0 le_rfl, hZ.2.1 0 le_rfl, sub_self, norm_zero, zero_pow two_ne_zero] at key
  intro s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
  set y := Y (s - a)
  set z := Z (s - b)
  have d1 : ‖Y s - y‖ ≤ M * a := by simpa using hY.norm_sub_le hC hg hF ha hT (by linarith : s - a ≤ s) hs'.2
  have d2 : ‖Z s - z‖ ≤ M * b := by simpa using hZ.norm_sub_le hC hg hF hb hT (by linarith : s - b ≤ s) hs'.2
  have f1 : ‖F s y - F s z‖ ≤ 2 * M :=
    (_root_.norm_sub_le _ _).trans (by linarith [hY.norm_field_le hC hg ha hs', hZ.norm_field_le hC hg hb hs'])
  have d3 : ‖(Y s - y) - (Z s - z)‖ ≤ M * (a + b) := (_root_.norm_sub_le _ _).trans (by linarith)
  have d4 : ‖y - z‖ ≤ ‖Y s - Z s‖ + M * (a + b) := by
    have : y - z = (Y s - Z s) - ((Y s - y) - (Z s - z)) := by abel
    rw [this]
    exact (_root_.norm_sub_le _ _).trans (by linarith)
  have e : ⟪Y s - Z s, F s y - F s z⟫ = ⟪y - z, F s y - F s z⟫ + ⟪(Y s - y) - (Z s - z), F s y - F s z⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have i1 := hK s hs' y z
  have i2 : ⟪(Y s - y) - (Z s - z), F s y - F s z⟫ ≤ M * (a + b) * (2 * M) :=
    (real_inner_le_norm _ _).trans (mul_le_mul d3 f1 (norm_nonneg _) (by positivity))
  have i3 : ‖y - z‖ ^ 2 ≤ 2 * ‖Y s - Z s‖ ^ 2 + 2 * (M * (a + b)) ^ 2 := by
    have : ‖y - z‖ ^ 2 ≤ (‖Y s - Z s‖ + M * (a + b)) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖Y s - Z s‖ - M * (a + b))]
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left i3 hK0]

end IsDelaySolution

/-- **existence on the half-line** for a jointly continuous, one-sided Lipschitz field of linear growth -/
theorem exists_solution_of_oneSided [CompleteSpace H] (hC : 0 ≤ C) (hF : Continuous (Function.uncurry F))
    (hg : ∀ t x, 0 ≤ t → ‖F t x‖ ≤ ‖x‖ + C)
    (hK : ∀ T, ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ x y, ⟪x - y, F t x - F t y⟫ ≤ K * ‖x - y‖ ^ 2) (x₀ : H) :
    ∃ X : ℝ → H, Continuous X ∧ X 0 = x₀ ∧ ∀ t ≥ 0, X t = x₀ + ∫ s in (0 : ℝ)..t, F s (X s) := by
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by positivity
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hY (n : ℕ) : ∃ Y, IsDelaySolution F C x₀ (a n) n Y := exists_delay_solution hC hg hF x₀ (ha n) n
  choose Y hY using hY
  -- pointwise convergence
  have hcau (t : ℝ) : CauchySeq fun n => Y n t := by
    set T := max t 0
    have hT : 0 ≤ T := le_max_right _ _
    obtain ⟨K, hK0, hKT⟩ := hK T
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    set M := (‖x₀‖ + C) * Real.exp T
    set g : ℝ → ℝ := fun c => √(gronwallBound 0 (4 * K) (4 * K * (M * c) ^ 2 + 4 * M ^ 2 * c) T)
    have hgc : Continuous g :=
      ((gronwallBound_continuous_ε 0 (4 * K) T).comp (by fun_prop : Continuous fun c : ℝ =>
        4 * K * (M * c) ^ 2 + 4 * M ^ 2 * c)).sqrt
    have hg0 : g 0 = 0 := by simp [g, gronwallBound_ε0_δ0]
    have h1 : Tendsto (fun p : ℕ × ℕ => a p.1 + a p.2) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using (ha0.comp tendsto_fst).add (ha0.comp tendsto_snd)
    have h2 : Tendsto (fun p : ℕ × ℕ => g (a p.1 + a p.2)) atTop (𝓝 0) := hg0 ▸ (hgc.tendsto 0).comp h1
    obtain ⟨N, hN⟩ := exists_nat_ge T
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h2
    filter_upwards [eventually_ge_atTop (N, N)] with p hp
    have hp1 : T ≤ p.1 := hN.trans (by exact_mod_cast hp.1)
    have hp2 : T ≤ p.2 := hN.trans (by exact_mod_cast hp.2)
    rw [dist_eq_norm]
    rcases le_total t 0 with h0 | h0
    · rw [(hY p.1).2.1 t h0, (hY p.2).2.1 t h0, sub_self, norm_zero]; exact Real.sqrt_nonneg _
    · have hTt : T = t := max_eq_left h0
      refine Real.le_sqrt_of_sq_le ?_
      have := ((hY p.1).mono hp1).norm_sub_sq_le ((hY p.2).mono hp2) hC hg hF (ha _).le (ha _).le hT hK0 hKT
        (t := T) ⟨hT, le_rfl⟩
      have e (n : ℕ) : Y n t = Y n T := by rw [hTt]
      rw [e, e]
      exact this
  choose X hX using fun t => cauchySeq_tendsto_of_complete (hcau t)
  -- the limit is locally Lipschitz
  have hLip (T : ℝ) (hT : 0 ≤ T) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) :
      ‖X t - X s‖ ≤ (‖x₀‖ + C) * Real.exp T * (t - s) := by
    refine le_of_tendsto ((hX t).sub (hX s)).norm ?_
    obtain ⟨N, hN⟩ := exists_nat_ge T
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ((hY n).mono (hN.trans (by exact_mod_cast hn))).norm_sub_le hC hg hF (ha n).le hT hst ht
  have hXc : Continuous X := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    set T := max (t + 1) 0
    have hT : 0 ≤ T := le_max_right _ _
    have hM : 0 ≤ (‖x₀‖ + C) * Real.exp T := by positivity
    have hl : LipschitzOnWith ⟨_, hM⟩ X (Iic T) := by
      refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
      rcases le_total u v with h | h
      · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact hLip T hT h hv
      · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact hLip T hT h hu
    exact hl.continuousOn.continuousAt (Iic_mem_nhds (lt_of_lt_of_le (by linarith) (le_max_left _ _)))
  refine ⟨X, hXc, tendsto_nhds_unique (hX 0) (by simp only [fun n => (hY n).2.1 0 le_rfl]; exact tendsto_const_nhds),
    fun t ht => ?_⟩
  -- passage to the limit in the integral equation
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hlim : Tendsto (fun n => ∫ s in (0 : ℝ)..t, F s (Y n (s - a n))) atTop (𝓝 (∫ s in (0 : ℝ)..t, F s (X s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (‖x₀‖ + C) * Real.exp t)
      (.of_forall fun n => ((hY n).continuous_field hF).aestronglyMeasurable) ?_ (by simp) ?_
    · filter_upwards [eventually_ge_atTop N] with n hn
      refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      exact ((hY n).mono (hN.trans (by exact_mod_cast hn))).norm_field_le hC hg (ha n).le ⟨hs.1.le, hs.2⟩
    · refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      have h1 : Tendsto (fun n => Y n (s - a n)) atTop (𝓝 (X s)) := by
        have h2 : Tendsto (fun n => Y n s - Y n (s - a n)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun n => (‖x₀‖ + C) * Real.exp t * a n) ?_
            (by simpa using ha0.const_mul ((‖x₀‖ + C) * Real.exp t))
          filter_upwards [eventually_ge_atTop N] with n hn
          simpa using ((hY n).mono (hN.trans (by exact_mod_cast hn))).norm_sub_le hC hg hF (ha n).le ht
            (by linarith [ha n] : s - a n ≤ s) hs.2
        simpa using (hX s).sub h2
      exact (hF.tendsto (s, X s)).comp (tendsto_const_nhds.prodMk_nhds h1)
  refine tendsto_nhds_unique (hX t) ((tendsto_const_nhds.add hlim).congr' ?_)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ((hY n).2.2.2 t ⟨ht, hN.trans (by exact_mod_cast hn)⟩).symm

end SGF
