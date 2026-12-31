module
public import SinkhornGradientFlow.Cooling.Prescribed

/-! # Continuous coefficients that converge off the jumps, and the convergence of the characteristics (l. 10686–10693) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart

/-- averages over short intervals to the right -/
theorem exists_smooth_coeff {e : ℝ → Coeff} (he : AntitoneOn (fun t => (e t).1) (Ici 0)) : ∃ c : ℕ → ℝ → Coeff, (∀ n, Continuous (c n)) ∧
    (∀ n t, c n t ∈ Icc (cut e (t + 1)) (cut e 0)) ∧ ∀ t, ContinuousAt (cut e) t → Tendsto (fun n => c n t) atTop (𝓝 (cut e t)) := by
  set g : ℝ → ℝ := fun t => (cut e t).1 with hg
  have hanti : Antitone g := fun s t h => Subtype.coe_le_coe.2 (antitone_cut he h)
  have hpos (t : ℝ) : 0 < g t := (cut e t).2
  have hle0 (t : ℝ) : g t ≤ g 0 := by
    rcases le_total t 0 with h | h
    · simp only [hg, cut]; rw [max_eq_right h, max_self]
    · exact hanti h
  set h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hh
  have h0 (n : ℕ) : 0 < h n := by positivity
  have h1 (n : ℕ) : h n ≤ 1 := by simp only [hh]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set F : ℕ → ℝ → ℝ := fun n t => ∫ r in (0 : ℝ)..1, g (t + h n * r) with hF
  have hint (n : ℕ) (t : ℝ) : IntervalIntegrable (fun r => g (t + h n * r)) volume 0 1 :=
    (Antitone.antitoneOn (fun r s hrs => hanti (by have := h0 n; gcongr)) _).intervalIntegrable
  have hlow (n : ℕ) (t : ℝ) : g (t + h n) ≤ F n t := by
    have := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (μ := volume) (c := g (t + h n))) (hint n t)
      fun r hr => hanti (by have := h0 n; nlinarith [hr.2])
    simpa using this
  have hup (n : ℕ) (t : ℝ) : F n t ≤ g t := by
    have := intervalIntegral.integral_mono_on zero_le_one (hint n t) (intervalIntegrable_const (μ := volume) (c := g t))
      fun r hr => hanti (by have := h0 n; nlinarith [hr.1])
    simpa using this
  have hFc (n : ℕ) : Continuous (F n) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => g 0) (.of_forall fun s => ?_)
      (.of_forall fun s => ae_of_all _ fun r _ => ?_) intervalIntegrable_const ?_
    · exact (hint n s).aestronglyMeasurable_restrict_uIoc
    · rw [Real.norm_of_nonneg (hpos _).le]; exact hle0 _
    · have hj : {r : ℝ | ¬ ContinuousAt g (t + h n * r)}.Countable :=
        (hanti.countable_not_continuousAt).preimage fun r s hrs => by
          have := (h0 n).ne'
          simpa [this] using hrs
      have hae : ∀ᵐ r : ℝ, ContinuousAt g (t + h n * r) := by rw [ae_iff]; exact hj.measure_zero _
      filter_upwards [hae] with r hr _
      exact ContinuousAt.comp (f := fun s => s + h n * r) hr (by fun_prop)
  refine ⟨fun n t => ⟨F n t, (hpos _).trans_le (hlow n t)⟩, fun n => (hFc n).subtype_mk _, fun n t => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · exact Subtype.coe_le_coe.1 ((hanti (by linarith [h1 n])).trans (hlow n t))
  · exact Subtype.coe_le_coe.1 ((hup n t).trans (hle0 t))
  · refine tendsto_subtype_rng.2 ?_
    have hgt : ContinuousAt g t := continuous_subtypeVal.continuousAt.comp ht
    have hz : Tendsto (fun n => t + h n) atTop (𝓝 t) := by
      simpa [hh] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hgt.tendsto.comp hz) tendsto_const_nhds (fun n => hlow n t) (fun n => hup n t)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- the distance of two characteristics through the integral of the difference of the fields along one of them -/
theorem norm_sub_le_integral_field {v w : ℝ → V → V} {y z : ℝ → V} {T R : ℝ} {K : ℝ≥0} (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => w s (y s)) volume 0 t ∧ y t = y 0 + ∫ s in (0 : ℝ)..t, w s (y s))
    (hz : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => v s (z s)) volume 0 t ∧ z t = z 0 + ∫ s in (0 : ℝ)..t, v s (z s))
    (h0 : y 0 = z 0) (hyc : ContinuousOn y (Icc 0 T)) (hzc : ContinuousOn z (Icc 0 T)) (hyR : ∀ s ∈ Icc 0 T, ‖y s‖ ≤ R) (hzR : ∀ s ∈ Icc 0 T, ‖z s‖ ≤ R)
    (hK : ∀ s ∈ Icc 0 T, LipschitzOnWith K (w s) (Metric.closedBall 0 R))
    (hi : IntervalIntegrable (fun s => ‖w s (z s) - v s (z s)‖) volume 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t - z t‖ ≤ (∫ s in (0 : ℝ)..T, ‖w s (z s) - v s (z s)‖) * Real.exp (K * T) := by
  have hu : ContinuousOn (fun s => ‖y s - z s‖) (Icc 0 T) := (hyc.sub hzc).norm
  set I := ∫ s in (0 : ℝ)..T, ‖w s (z s) - v s (z s)‖ with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
  have key : ∀ s ∈ Icc 0 T, ‖y s - z s‖ ≤ I + K * ∫ r in (0 : ℝ)..s, ‖y r - z r‖ := by
    intro s hs
    have hui : IntervalIntegrable (fun r => ‖y r - z r‖) volume 0 s :=
      (hu.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
    have hi' : IntervalIntegrable (fun s => ‖w s (z s) - v s (z s)‖) volume 0 s :=
      hi.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2)
    have e : y s - z s = ∫ r in (0 : ℝ)..s, (w r (y r) - v r (z r)) := by
      rw [intervalIntegral.integral_sub (hy s hs).1 (hz s hs).1, (hy s hs).2, (hz s hs).2, h0]; abel
    rw [e]
    calc _ ≤ ∫ r in (0 : ℝ)..s, (‖w r (z r) - v r (z r)‖ + K * ‖y r - z r‖) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun r hr => ?_) (hi'.add (hui.const_mul _))
          have hr' : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans hs.2⟩
          have h1 := (hK r hr').norm_sub_le (mem_closedBall_zero_iff.2 (hyR r hr')) (mem_closedBall_zero_iff.2 (hzR r hr'))
          linarith [norm_sub_le_norm_sub_add_norm_sub (w r (y r)) (w r (z r)) (v r (z r))]
      _ = (∫ r in (0 : ℝ)..s, ‖w r (z r) - v r (z r)‖) + K * ∫ r in (0 : ℝ)..s, ‖y r - z r‖ := by
          rw [intervalIntegral.integral_add hi' (hui.const_mul _), intervalIntegral.integral_const_mul]
      _ ≤ _ := by
          gcongr
          exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (ae_of_all _ fun _ => norm_nonneg _) hi
  have h1 := le_mul_exp_of_le_add_mul_integral (φ := fun s => ‖y s - z s‖) (hu.integrableOn_compact isCompact_Icc) K.coe_nonneg
    ((ae_restrict_mem measurableSet_Icc).mono key) ht (key t ht)
  refine h1.trans ?_
  gcongr
  linarith [ht.2]

end SGF.CoolStart
