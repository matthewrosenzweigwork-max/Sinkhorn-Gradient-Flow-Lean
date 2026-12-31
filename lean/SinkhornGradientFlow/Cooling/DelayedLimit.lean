module
public import SinkhornGradientFlow.Cooling.Delayed
public import SinkhornGradientFlow.Cooling.LimitTools
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-! # Convergence of the delayed curves (l. 10455–10482)

The limits of the laws are taken along an ultrafilter; the characteristics of the limiting curve of laws are the limits
of the paths, and a subsequence is chosen at the end. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {e : ℝ → Coeff} {p : PTwo V}

/-- a delayed curve is Lipschitz, with a constant that does not depend on the delay -/
theorem exists_delayed_lipschitz (e : ℝ → Coeff) (p : PTwo V) (X₀ : Lp V 2 P) (T : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 0 < a →
    ∀ X : ℝ → Lp V 2 P, X 0 = X₀ → IsDelayed e p a X → (∀ t ∈ Icc 0 T, ‖drift (e t) p (X (gridTime a t))‖ ≤ B) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (X s) (X t) ≤ B * |s - t|) ∧ ∀ t ∈ Icc 0 T, dist (X (gridTime a t)) (X t) ≤ B * a := by
  refine ⟨max 1 √(∫ y, ‖y‖ ^ 2 ∂p.meas) * (1 + (1 + ‖X₀‖) * Real.exp (max 1 √(∫ y, ‖y‖ ^ 2 ∂p.meas) * T)), by positivity,
    fun a ha X h0 hX => ?_⟩
  set B := max 1 √(∫ y, ‖y‖ ^ 2 ∂p.meas) * (1 + (1 + ‖X₀‖) * Real.exp (max 1 √(∫ y, ‖y‖ ^ 2 ∂p.meas) * T)) with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : ∀ t ∈ Icc 0 T, ‖drift (e t) p (X (gridTime a t))‖ ≤ B := fun t ht => by
    have := (hX.norm_le ha ht).2
    rwa [h0] at this
  have h2 : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (X s) (X t) ≤ B * |s - t| := fun s hs t ht => by
    have es := hX s hs.1
    have et := hX t ht.1
    have : X s - X t = ∫ r in t..s, drift (e r) p (X (gridTime a r)) := by
      rw [es.2, et.2, ← intervalIntegral.integral_add_adjacent_intervals et.1 (et.1.symm.trans es.1)]; abel
    rw [dist_eq_norm, this]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => h1 r (uIcc_subset_Icc ht hs (uIoc_subset_uIcc hr))
  refine ⟨h1, h2, fun t ht => (h2 _ ⟨gridTime_nonneg ha ht.1, (gridTime_le ha t).trans ht.2⟩ t ht).trans ?_⟩
  gcongr
  rw [abs_le]
  constructor <;> linarith [gridTime_le ha t, lt_gridTime_add ha t]

/-- the paths of the delayed curves, with bounds that do not depend on the delay -/
theorem exists_path_bounds (hp : HasGaussianMoment p.meas) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (X₀ : Lp V 2 P) (T : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ a : ℝ, 0 < a → ∀ X : ℝ → Lp V 2 P, X 0 = X₀ → IsDelayed e p a X → ∀ Y : ℝ → V, ∀ x : V, Y 0 = x →
      (∀ t ≥ 0, IntervalIntegrable (fun s => velocity (cut e s) (lawOf (X (gridTime a s))) p (Y (gridTime a s))) volume 0 t ∧
        Y t = Y 0 + ∫ s in (0 : ℝ)..t, velocity (cut e s) (lawOf (X (gridTime a s))) p (Y (gridTime a s))) →
      ∀ t ∈ Icc 0 T, ‖Y t‖ ≤ D * (1 + ‖x‖) ∧ ‖Y t - Y (gridTime a t)‖ ≤ D * (1 + ‖x‖) * a := by
  obtain ⟨C, hC, h⟩ := exists_growth_delayed hp he X₀ T
  refine ⟨max 1 ((1 + C) * Real.exp (C * T)), le_max_left _ _, fun a ha X h0 hX Y x hx hY t ht => ?_⟩
  have h1 := delay_bound (X := Y) ha hC (fun t ht => hY t ht.1) (fun s hs => h a ha X h0 hX s hs _) t ht
  rw [hx] at h1
  have h2 : (1 + C) * Real.exp (C * T) ≤ max 1 ((1 + C) * Real.exp (C * T)) := le_max_right _ _
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 + ‖x‖)
  have h4 : 0 ≤ (1 + ‖x‖) * Real.exp (C * T) := by positivity
  constructor
  · nlinarith [h1.1, mul_nonneg hC h4]
  · refine h1.2.trans (mul_le_mul_of_nonneg_right ?_ ha.le)
    nlinarith

end SGF.CoolStart
