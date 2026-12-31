module
public import SinkhornGradientFlow.Flow.PolygonRamp
public import SinkhornGradientFlow.Defs.Flow
import SinkhornGradientFlow.Flow.CharacteristicFlow
import SinkhornGradientFlow.Flow.Field
import SinkhornGradientFlow.Flow.Tracking
import SinkhornGradientFlow.Flow.LabelPlan
import SinkhornGradientFlow.Flow.Wellposed

/-! # The polygon through a sequence of positions, as a perturbed characteristic curve, l. 18663–18671

`A (j+1) = A j + h j • g j`; the polygon is written as a finite sum, so that it is defined for every time and every label, and is
jointly measurable. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Polygon
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- the polygon in `L²` -/
def polyL (h : ℕ → ℝ) (A₀ : Lp V 2 P) (g : ℕ → Lp V 2 P) (k : ℕ) (u : ℝ) : Lp V 2 P :=
  A₀ + ∑ i ∈ Finset.range (k + 1), ramp (time h i) (time h (i + 1)) u • g i

/-- the polygon at the labels -/
def polyX (h : ℕ → ℝ) (A₀ : Lp V 2 P) (g : ℕ → Lp V 2 P) (k : ℕ) (u : ℝ) (w : Ω) : V :=
  A₀ w + ∑ i ∈ Finset.range (k + 1), ramp (time h i) (time h (i + 1)) u • g i w

/-- its derivative -/
def polyStep (h : ℕ → ℝ) (g : ℕ → Lp V 2 P) (k : ℕ) (u : ℝ) (w : Ω) : V :=
  ∑ i ∈ Finset.range (k + 1), (Ico (time h i) (time h (i + 1))).indicator (fun _ => g i w) u

/-- the difference of the derivative and the velocity -/
def polyErr (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) (A₀ : Lp V 2 P) (g : ℕ → Lp V 2 P) (k : ℕ) (u : ℝ) (w : Ω) : V :=
  polyStep h g k u w - velocity ε (lawOf (polyL h A₀ g k u)) p (polyX h A₀ g k u w)

variable {ε : Coeff} {p : PTwo V} {h : ℕ → ℝ} {A₀ : Lp V 2 P} {A g : ℕ → Lp V 2 P} {k : ℕ}

theorem continuous_polyL : Continuous (polyL h A₀ g k) :=
  continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_ramp _ _).smul continuous_const)

theorem polyL_ae (u : ℝ) : polyL h A₀ g k u =ᵐ[P] polyX h A₀ g k u := by
  have h1 := Lp.coeFn_finsetSum (Finset.range (k + 1)) fun i => ramp (time h i) (time h (i + 1)) u • g i
  have h2 : ∀ᵐ w ∂P, ∀ i, (ramp (time h i) (time h (i + 1)) u • g i) w = ramp (time h i) (time h (i + 1)) u • g i w := ae_all_iff.2 fun i => Lp.coeFn_smul _ _
  filter_upwards [Lp.coeFn_add A₀ (∑ i ∈ Finset.range (k + 1), ramp (time h i) (time h (i + 1)) u • g i), h1, h2] with w a1 a2 a3
  rw [polyL, a1, Pi.add_apply, a2, Finset.sum_apply, polyX]
  simp only [a3]

theorem measurable_polyX : Measurable (Function.uncurry (polyX h A₀ g k)) := by
  have m1 : Measurable fun z : ℝ × Ω => A₀ z.2 := (Lp.stronglyMeasurable A₀).measurable.comp measurable_snd
  have m2 : ∀ i, Measurable fun z : ℝ × Ω => ramp (time h i) (time h (i + 1)) z.1 • g i z.2 := fun i =>
    Measurable.smul (f := fun z : ℝ × Ω => ramp (time h i) (time h (i + 1)) z.1) (g := fun z : ℝ × Ω => g i z.2)
      ((continuous_ramp _ _).measurable.comp measurable_fst) ((Lp.stronglyMeasurable (g i)).measurable.comp measurable_snd)
  have m3 : Measurable fun z : ℝ × Ω => ∑ i ∈ Finset.range (k + 1), ramp (time h i) (time h (i + 1)) z.1 • g i z.2 := Finset.measurable_fun_sum _ fun i _ => m2 i
  exact m1.add m3

omit [FiniteDimensional ℝ V] [IsProbabilityMeasure P] in
theorem measurable_polyStep [SecondCountableTopology V] : Measurable fun z : ℝ × Ω => polyStep h g k z.1 z.2 := by
  have m2 : ∀ i, Measurable fun z : ℝ × Ω => (Ico (time h i) (time h (i + 1))).indicator (fun _ => g i z.2) z.1 := fun i => by
    have m3 : Measurable fun z : ℝ × Ω => g i z.2 := (Lp.stronglyMeasurable (g i)).measurable.comp measurable_snd
    exact m3.indicator (measurable_fst (measurableSet_Ico (a := time h i) (b := time h (i + 1))))
  simp only [polyStep]
  exact Finset.measurable_fun_sum _ fun i _ => m2 i

theorem measurable_velocity_curve (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo V} (hq : Continuous q) {Y : ℝ × Ω → V} (hY : Measurable Y) :
    Measurable fun z : ℝ × Ω => velocity ε (q z.1) p (Y z) := by
  have cv := continuous_uncurry_velocity (ε := fun _ : ℝ => ε) (q := q) continuous_const hq hp
  have m1 : Measurable fun z : ℝ × Ω => (z.1, Y z) := measurable_fst.prodMk hY
  have m2 := cv.measurable.comp m1
  exact m2

theorem measurable_polyVelocity (hp : HasGaussianMoment p.meas) :
    Measurable fun z : ℝ × Ω => velocity ε (lawOf (polyL h A₀ g k z.1)) p (polyX h A₀ g k z.1 z.2) := by
  have c1 : Continuous fun u => lawOf (polyL h A₀ g k u) := continuous_lawOf.comp continuous_polyL
  have m1 : Measurable fun z : ℝ × Ω => polyX h A₀ g k z.1 z.2 := measurable_polyX
  exact measurable_velocity_curve hp c1 m1

theorem measurable_polyErr (hp : HasGaussianMoment p.meas) : Measurable (Function.uncurry (polyErr ε p h A₀ g k)) :=
  Measurable.sub (f := fun z : ℝ × Ω => polyStep h g k z.1 z.2) measurable_polyStep (measurable_polyVelocity hp)

section nodes
variable (hh : ∀ j, 0 < h j) (hA : ∀ j, A (j + 1) = A j + h j • g j)
include hh

theorem time_monotone : Monotone (time h) := time_mono fun j => (hh j).le

theorem time_nonneg' (j : ℕ) : 0 ≤ time h j := by
  have := time_monotone hh (Nat.zero_le j)
  rwa [show time h 0 = 0 by simp [time]] at this

theorem polyStep_seg {j : ℕ} (hj : j ≤ k) {u : ℝ} (hu : u ∈ Ico (time h j) (time h (j + 1))) (w : Ω) : polyStep h g k u w = g j w :=
  sum_step (time_monotone hh) hj hu fun i => g i w

include hA

theorem polyL_seg {j : ℕ} (hj : j ≤ k) {u : ℝ} (hu : u ∈ Icc (time h j) (time h (j + 1))) : polyL h (A 0) g k u = A j + (u - time h j) • g j := by
  have h1 : ∀ j, A j = A 0 + ∑ i ∈ Finset.range j, h i • g i := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [hA, Finset.sum_range_succ, ← add_assoc, ← ih]
  rw [polyL, sum_ramp (time_monotone hh) hj hu, ← add_assoc, h1 j]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [time_succ, add_sub_cancel_left]

theorem polyX_seg {j : ℕ} (hj : j ≤ k) {u : ℝ} (hu : u ∈ Icc (time h j) (time h (j + 1))) :
    polyX h (A 0) g k u =ᵐ[P] fun w => A j w + (u - time h j) • g j w := by
  have h1 := polyL_ae (h := h) (A₀ := A 0) (g := g) (k := k) u
  rw [polyL_seg hh hA hj hu] at h1
  filter_upwards [h1, Lp.coeFn_add (A j) ((u - time h j) • g j), Lp.coeFn_smul (u - time h j) (g j)] with w a1 a2 a3
  rw [← a1, a2, Pi.add_apply, a3, Pi.smul_apply]

theorem polyX_node {j : ℕ} (hj : j ≤ k) : polyX h (A 0) g k (time h j) =ᵐ[P] A j := by
  filter_upwards [polyX_seg hh hA hj ⟨le_rfl, time_monotone hh (Nat.le_succ j)⟩] with w a1
  rw [a1, sub_self, zero_smul, add_zero]

end nodes

theorem polyX_eq (hh : ∀ j, 0 < h j) {u : ℝ} (hu : 0 ≤ u) (w : Ω) :
    IntervalIntegrable (fun s => velocity ε (lawOf (polyL h A₀ g k s)) p (polyX h A₀ g k s w) + polyErr ε p h A₀ g k s w) volume 0 u ∧
      polyX h A₀ g k u w = polyX h A₀ g k 0 w + ∫ s in (0 : ℝ)..u, (velocity ε (lawOf (polyL h A₀ g k s)) p (polyX h A₀ g k s w) + polyErr ε p h A₀ g k s w) := by
  have e : (fun s => velocity ε (lawOf (polyL h A₀ g k s)) p (polyX h A₀ g k s w) + polyErr ε p h A₀ g k s w) = fun s => polyStep h g k s w :=
    funext fun s => by rw [polyErr, add_sub_cancel]
  have hi : ∀ i ∈ Finset.range (k + 1), IntervalIntegrable ((Ico (time h i) (time h (i + 1))).indicator fun _ => g i w) volume 0 u := fun i _ => intervalIntegrable_step _ _ _ _
  rw [e]
  refine ⟨?_, ?_⟩
  · have := IntervalIntegrable.sum _ hi
    refine this.congr fun s _ => ?_
    simp only [polyStep, Finset.sum_apply]
  · simp only [polyStep]
    rw [intervalIntegral.integral_finsetSum hi]
    simp only [integral_step (time_nonneg' hh _) hu]
    have h0 : ∀ i, ramp (time h i) (time h (i + 1)) 0 = 0 := fun i => ramp_of_le (time_nonneg' hh i)
    simp only [polyX, h0, zero_smul, Finset.sum_const_zero, add_zero]

theorem poly_bounded (hh : ∀ j, 0 < h j) (hp : HasGaussianMoment p.meas) (h0 : ∃ M, ∀ᵐ w ∂P, ‖A₀ w‖ ≤ M) (hg : ∀ j, ∃ M, ∀ᵐ w ∂P, ‖g j w‖ ≤ M) (u : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 u, ∀ᵐ w ∂P, ‖polyX h A₀ g k s w‖ ≤ M ∧ ‖polyErr ε p h A₀ g k s w‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := h0
  choose Mg hMg using hg
  have hMg' : ∀ᵐ w ∂P, ∀ i, ‖g i w‖ ≤ Mg i := ae_all_iff.2 hMg
  obtain ⟨C, hC⟩ := exists_norm_velocity_le (ε := fun _ : ℝ => ε) (q := fun u => lawOf (polyL h A₀ g k u)) continuous_const (continuous_lawOf.comp continuous_polyL) hp (isCompact_Icc (a := 0) (b := u))
  set M₁ := |M₀| + ∑ i ∈ Finset.range (k + 1), h i * |Mg i| with hM₁
  have M₁0 : 0 ≤ M₁ := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (hh i).le (abs_nonneg _))
  set M₂ := ∑ i ∈ Finset.range (k + 1), |Mg i| with hM₂
  have M₂0 : 0 ≤ M₂ := Finset.sum_nonneg fun i _ => abs_nonneg _
  have t1 : 0 ≤ |C| * (1 + M₁) := by positivity
  refine ⟨M₁ + (M₂ + |C| * (1 + M₁)), by positivity, fun s hs => ?_⟩
  filter_upwards [hM₀, hMg'] with w a1 a2
  have b1 : ‖polyX h A₀ g k s w‖ ≤ M₁ := by
    refine (norm_add_le _ _).trans (add_le_add (a1.trans (le_abs_self _)) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
    rw [norm_smul, Real.norm_of_nonneg (ramp_nonneg _ _ _)]
    refine mul_le_mul ((ramp_le s (time_monotone hh (Nat.le_succ i))).trans_eq ?_) ((a2 i).trans (le_abs_self _)) (norm_nonneg _) (hh i).le
    rw [time_succ, add_sub_cancel_left]
  have b2 : ‖polyStep h g k s w‖ ≤ M₂ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_indicator_le_norm_self (fun _ : ℝ => g i w) s).trans ((a2 i).trans (le_abs_self _))
  refine ⟨b1.trans (by linarith), (norm_sub_le _ _).trans ?_⟩
  have b3 := hC s hs (polyX h A₀ g k s w)
  have b4 : C * (1 + ‖polyX h A₀ g k s w‖) ≤ |C| * (1 + M₁) := mul_le_mul (le_abs_self C) (by linarith) (by positivity) (abs_nonneg C)
  linarith

end SGF.Polygon
