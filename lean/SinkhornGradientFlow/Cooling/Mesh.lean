module
public import SinkhornGradientFlow.Cooling.Coefficient
public import SinkhornGradientFlow.Cooling.Grid

/-! # Summation over partitions with a coefficient frozen at the left endpoints (l. 10636–10650 and 10705–10719) -/

public section
open MeasureTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.CoolText
open CoolStart

theorem measurable_gridTime (h : ℝ) : Measurable (gridTime h) := by
  unfold gridTime
  exact measurable_const.mul ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (Int.measurable_floor.comp (measurable_id.div_const h)))

/-- an inequality over each interval with the coefficient of its left endpoint gives the inequality with the coefficient at every time,
also when the coefficient has countably many jumps -/
theorem mesh_inequality {η : ℝ → Coeff} (hηm : Measurable η) (hηj : {t | ¬ ContinuousAt η t}.Countable) {E : ℝ → ℝ} {g : Coeff → ℝ → ℝ} {a b B : ℝ}
    (hab : a ≤ b) (hstep : ∀ s t, a ≤ s → s ≤ t → t ≤ b → E t - E s ≤ ∫ r in s..t, g (η s) r) (hcont : ∀ r, Continuous fun c => g c r)
    (hm : ∀ ζ : ℝ → Coeff, Measurable ζ → AEStronglyMeasurable (fun r => g (ζ r) r) (volume.restrict (Icc a b)))
    (hB : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, |g (η s) r| ≤ B) : E b - E a ≤ ∫ r in a..b, g (η r) r := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  set h : ℕ → ℝ := fun n => (b - a) / ((n : ℝ) + 1) with hh
  have h0 (n : ℕ) : 0 < h n := div_pos (sub_pos.2 hab) (by positivity)
  set ζ : ℕ → ℝ → ℝ := fun n r => a + gridTime (h n) (r - a) with hζ
  have z1 (n : ℕ) {r : ℝ} (hr : r ∈ Icc a b) : ζ n r ∈ Icc a b := by
    have := gridTime_nonneg (h0 n) (sub_nonneg.2 hr.1)
    have := gridTime_le (h0 n) (r - a)
    exact ⟨by simp only [hζ]; linarith, by simp only [hζ]; linarith [hr.2]⟩
  have z2 (n : ℕ) : Measurable (ζ n) := measurable_const.add ((measurable_gridTime _).comp (measurable_id.sub_const a))
  have hG (n : ℕ) : IntegrableOn (fun r => g (η (ζ n r)) r) (Icc a b) := by
    refine Integrable.of_bound (hm _ (hηm.comp (z2 n))) B ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr using hB _ (z1 n hr) r hr
  have hGi (n : ℕ) {s t : ℝ} (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) : IntervalIntegrable (fun r => g (η (ζ n r)) r) volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h2).2 ((hG n).mono_set (Icc_subset_Icc h1 h3))
  have key (n : ℕ) : E b - E a ≤ ∫ r in a..b, g (η (ζ n r)) r := by
    have hind (k : ℕ) (hk : k ≤ n + 1) : E (a + h n * k) - E a ≤ ∫ r in a..(a + h n * k), g (η (ζ n r)) r := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hn0 := h0 n
        have hkb : a + h n * ((k + 1 : ℕ) : ℝ) ≤ b := by
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
          have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
          have h3 : h n * ((n : ℝ) + 1) = b - a := by simp only [hh]; field_simp
          linarith
        push_cast at hkb ⊢
        have ha1 : a ≤ a + h n * k := by have : 0 ≤ h n * (k : ℝ) := by positivity
                                         linarith
        have ha2 : a + h n * k ≤ a + h n * (k + 1) := by nlinarith
        have h4 := hstep _ _ ha1 ha2 hkb
        have h5 : ∫ r in (a + h n * k)..(a + h n * (k + 1)), g (η (a + h n * k)) r =
            ∫ r in (a + h n * k)..(a + h n * (k + 1)), g (η (ζ n r)) r := by
          refine intervalIntegral.integral_congr_uIoo fun r hr => ?_
          rw [uIoo_of_le ha2] at hr
          have : ζ n r = a + h n * k := by
            simp only [hζ]; rw [gridTime_eq hn0 (by linarith [hr.1]) (by linarith [hr.2])]
          simp only [this]
        have h6 := intervalIntegral.integral_add_adjacent_intervals (hGi n le_rfl ha1 (ha2.trans hkb)) (hGi n ha1 ha2 hkb)
        linarith [ih (Nat.le_of_succ_le hk)]
    have h7 := hind (n + 1) le_rfl
    have h8 : a + h n * ((n + 1 : ℕ) : ℝ) = b := by push_cast; simp only [hh]; field_simp; ring
    rwa [h8] at h7
  have hlim0 : Tendsto h atTop (𝓝 0) := by
    simpa [hh, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - a)
  have hlim : Tendsto (fun n => ∫ r in a..b, g (η (ζ n r)) r) atTop (𝓝 (∫ r in a..b, g (η r) r)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) (.of_forall fun n => ?_)
      (.of_forall fun n => ae_of_all _ fun r hr => ?_) intervalIntegrable_const ?_
    · exact (hGi n le_rfl hab.le le_rfl).aestronglyMeasurable_restrict_uIoc
    · rw [uIoc_of_le hab.le] at hr
      have hr' : r ∈ Icc a b := ⟨hr.1.le, hr.2⟩
      exact hB _ (z1 n hr') r hr'
    · have hae : ∀ᵐ r : ℝ, ContinuousAt η r := by rw [ae_iff]; exact hηj.measure_zero _
      filter_upwards [hae] with r hr _
      have hz : Tendsto (fun n => ζ n r) atTop (𝓝 r) := by
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim0)
        rw [Real.dist_eq, abs_le]
        simp only [hζ]
        constructor <;> linarith [gridTime_le (h0 n) (r - a), lt_gridTime_add (h0 n) (r - a), h0 n]
      exact ((hcont r).tendsto _).comp (hr.tendsto.comp hz)
  exact ge_of_tendsto' hlim key

end SGF.CoolText
