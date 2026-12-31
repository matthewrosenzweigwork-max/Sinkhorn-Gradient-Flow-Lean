module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The scheme with frozen positions (l. 10434–10454), in a Banach space

The positions are frozen on the intervals of length `a`, the field is not: existence of the scheme, and its growth. -/

@[expose] public section
open MeasureTheory Filter Topology Set
noncomputable section
namespace SGF.CoolStart

/-- the last time of the grid `a ℕ` up to `t` -/
def gridTime (a t : ℝ) : ℝ := a * ⌊t / a⌋

variable {a t s T C : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem gridTime_le (ha : 0 < a) (t : ℝ) : gridTime a t ≤ t := by
  have := mul_le_mul_of_nonneg_left (Int.floor_le (t / a)) ha.le
  rwa [mul_div_cancel₀ _ ha.ne'] at this

theorem lt_gridTime_add (ha : 0 < a) (t : ℝ) : t < gridTime a t + a := by
  have := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (t / a)) ha
  rwa [mul_div_cancel₀ _ ha.ne', mul_add, mul_one] at this

theorem gridTime_nonneg (ha : 0 < a) (ht : 0 ≤ t) : 0 ≤ gridTime a t :=
  mul_nonneg ha.le (Int.cast_nonneg (Int.floor_nonneg.2 (div_nonneg ht ha.le)))

theorem gridTime_eq (ha : 0 < a) {k : ℕ} (h1 : a * k ≤ t) (h2 : t < a * (k + 1)) : gridTime a t = a * k := by
  have : ⌊t / a⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ ha]; push_cast; linarith
    · rw [div_lt_iff₀ ha]; push_cast; linarith
  rw [gridTime, this]; push_cast; rfl

/-- every time is in a cell of the grid -/
theorem exists_cell (ha : 0 < a) (ht : 0 ≤ t) : ∃ k : ℕ, gridTime a t = a * k ∧ a * k ≤ t ∧ t < a * (k + 1) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 (div_nonneg ht ha.le))
  have h : gridTime a t = a * k := by rw [gridTime, hk]; push_cast; rfl
  refine ⟨k, h, h ▸ gridTime_le ha t, ?_⟩
  have := lt_gridTime_add ha t
  rw [h] at this
  linarith

theorem uIoo_cell {k : ℕ} (h1 : a * k ≤ t) (h2 : t ≤ a * (k + 1)) (hs : s ∈ uIoo (a * k) t) :
    a * k ≤ s ∧ s < a * (k + 1) := by
  rw [uIoo_of_le h1] at hs
  exact ⟨hs.1.le, hs.2.trans_le h2⟩

/-- **existence of the scheme** -/
theorem exists_delay_curve {F : ℝ → H → H} (hF : ∀ x, ∀ t ≥ 0, IntervalIntegrable (fun s => F s x) volume 0 t) (x₀ : H)
    (ha : 0 < a) : ∃ X : ℝ → H, X 0 = x₀ ∧ ∀ t ≥ 0, IntervalIntegrable (fun s => F s (X (gridTime a s))) volume 0 t ∧
      X t = X 0 + ∫ s in (0 : ℝ)..t, F s (X (gridTime a s)) := by
  let node : ℕ → H := fun n => Nat.rec x₀ (fun k x => x + ∫ s in (a * k)..(a * (k + 1)), F s x) n
  have hnode (k : ℕ) : node (k + 1) = node k + ∫ s in (a * k)..(a * (k + 1)), F s (node k) := rfl
  let X : ℝ → H := fun t => node ⌊t / a⌋₊ + ∫ s in (a * ⌊t / a⌋₊)..t, F s (node ⌊t / a⌋₊)
  have hfl {k : ℕ} {t : ℝ} (h1 : a * k ≤ t) (h2 : t < a * (k + 1)) : ⌊t / a⌋₊ = k := by
    rw [Nat.floor_eq_iff (div_nonneg ((by positivity : (0 : ℝ) ≤ a * k).trans h1) ha.le), le_div_iff₀ ha, div_lt_iff₀ ha]
    constructor <;> linarith
  have hXk (k : ℕ) : X (a * k) = node k := by
    have : ⌊a * k / a⌋₊ = k := hfl le_rfl (by nlinarith)
    simp only [X, this, intervalIntegral.integral_same, add_zero]
  have hXt {k : ℕ} {t : ℝ} (h1 : a * k ≤ t) (h2 : t < a * (k + 1)) : X t = node k + ∫ s in (a * k)..t, F s (node k) := by
    simp only [X, hfl h1 h2]
  have hint (x : H) (k : ℕ) {t : ℝ} (h1 : a * k ≤ t) : IntervalIntegrable (fun s => F s x) volume (a * k) t :=
    (hF x _ (by positivity)).symm.trans (hF x _ ((by positivity : (0 : ℝ) ≤ a * k).trans h1))
  set g : ℝ → H := fun s => F s (X (gridTime a s)) with hg
  have hgk {k : ℕ} {t : ℝ} (h1 : a * k ≤ t) (h2 : t ≤ a * (k + 1)) :
      EqOn (fun s => F s (node k)) g (uIoo (a * k) t) := fun s hs => by
    obtain ⟨h3, h4⟩ := uIoo_cell h1 h2 hs
    simp only [hg, gridTime_eq ha h3 h4, hXk]
  have hpi {k : ℕ} {t : ℝ} (h1 : a * k ≤ t) (h2 : t ≤ a * (k + 1)) : IntervalIntegrable g volume (a * k) t :=
    (hint (node k) k h1).congr_uIoo (hgk h1 h2)
  have hpe {k : ℕ} {t : ℝ} (h1 : a * k ≤ t) (h2 : t ≤ a * (k + 1)) :
      ∫ s in (a * k)..t, F s (node k) = ∫ s in (a * k)..t, g s := intervalIntegral.integral_congr_uIoo (hgk h1 h2)
  have hstep (k : ℕ) : a * k ≤ a * (k + 1) := by nlinarith
  have key (k : ℕ) : IntervalIntegrable g volume 0 (a * k) ∧ node k = x₀ + ∫ s in (0 : ℝ)..(a * k), g s := by
    induction k with
    | zero => simp [node]
    | succ k ih =>
      have h1 := hpi (hstep k) le_rfl
      push_cast
      refine ⟨ih.1.trans h1, ?_⟩
      rw [hnode, hpe (hstep k) le_rfl, ih.2, ← intervalIntegral.integral_add_adjacent_intervals ih.1 h1, add_assoc]
  have h0 : X 0 = x₀ := by simpa [node] using hXk 0
  refine ⟨X, h0, fun t ht => ?_⟩
  obtain ⟨k, -, h1, h2⟩ := exists_cell ha ht
  refine ⟨(key k).1.trans (hpi h1 h2.le), ?_⟩
  rw [h0, hXt h1 h2, hpe h1 h2.le, (key k).2, ← intervalIntegral.integral_add_adjacent_intervals (key k).1 (hpi h1 h2.le),
    add_assoc]

section growth
variable {X G : ℝ → H} (ha : 0 < a) (hC : 0 ≤ C)
  (hX : ∀ t ∈ Icc 0 T, IntervalIntegrable G volume 0 t ∧ X t = X 0 + ∫ s in (0 : ℝ)..t, G s)
  (hG : ∀ s ∈ Icc 0 T, ‖G s‖ ≤ C * (1 + ‖X (gridTime a s)‖))
include ha hC hX hG

/-- one step of the scheme -/
theorem norm_sub_grid_le {k : ℕ} (h1 : a * k ≤ t) (h2 : t ≤ a * (k + 1)) (hT : t ≤ T) :
    ‖X t - X (a * k)‖ ≤ C * (1 + ‖X (a * k)‖) * (t - a * k) := by
  have h0 : (0 : ℝ) ≤ a * k := by positivity
  have e1 := hX t ⟨h0.trans h1, hT⟩
  have e2 := hX (a * k) ⟨h0, h1.trans hT⟩
  have e : X t - X (a * k) = ∫ s in (a * k)..t, G s := by
    rw [e1.2, e2.2, ← intervalIntegral.integral_add_adjacent_intervals e2.1 (e2.1.symm.trans e1.1)]; abel
  rw [e]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := C * (1 + ‖X (a * k)‖)) ?_).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.2 h1)])
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton t)] with s hs hst
  rw [uIoc_of_le h1] at hst
  have h3 : s < t := lt_of_le_of_ne hst.2 hs
  have h4 := hG s ⟨h0.trans hst.1.le, hst.2.trans hT⟩
  rwa [gridTime_eq ha hst.1.le (h3.trans_le h2)] at h4

/-- **growth of the scheme**, uniform in the step -/
theorem one_add_norm_grid_le (k : ℕ) (hk : a * k ≤ T) : 1 + ‖X (a * k)‖ ≤ (1 + ‖X 0‖) * Real.exp (C * (a * k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hk ⊢
    have hs : a * k ≤ a * (k + 1) := by nlinarith
    have h1 := norm_sub_grid_le ha hC hX hG hs le_rfl hk
    have h2 : 1 + ‖X (a * (k + 1))‖ ≤ (1 + ‖X (a * k)‖) * (1 + C * a) := by
      have := norm_le_norm_add_norm_sub (X (a * k)) (X (a * (k + 1)))
      rw [norm_sub_rev] at this
      nlinarith
    calc _ ≤ _ := h2
      _ ≤ ((1 + ‖X 0‖) * Real.exp (C * (a * k))) * Real.exp (C * a) := by
        gcongr
        · exact ih (hs.trans hk)
        · linarith [Real.add_one_le_exp (C * a)]
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem delay_bound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖X t‖ ≤ (1 + ‖X 0‖) * Real.exp (C * T) ∧
    ‖X t - X (gridTime a t)‖ ≤ C * ((1 + ‖X 0‖) * Real.exp (C * T)) * a := by
  obtain ⟨k, h0, h1, h2⟩ := exists_cell ha ht.1
  have h3 := norm_sub_grid_le ha hC hX hG h1 h2.le ht.2
  have h4 := one_add_norm_grid_le ha hC hX hG k (h1.trans ht.2)
  have h5 : 0 ≤ 1 + ‖X (a * k)‖ := by positivity
  have h6 : (1 + ‖X 0‖) * Real.exp (C * (a * k)) * Real.exp (C * (t - a * k)) ≤ (1 + ‖X 0‖) * Real.exp (C * T) := by
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    nlinarith [ht.2]
  constructor
  · have h7 := norm_le_norm_add_norm_sub (X (a * k)) (X t)
    rw [norm_sub_rev] at h7
    have h8 : 1 + ‖X t‖ ≤ (1 + ‖X (a * k)‖) * Real.exp (C * (t - a * k)) := by
      nlinarith [Real.add_one_le_exp (C * (t - a * k))]
    have h9 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (C * (t - a * k))).le
    linarith
  · rw [h0]
    refine h3.trans ?_
    have h7 : (1 + ‖X 0‖) * Real.exp (C * (a * k)) ≤ (1 + ‖X 0‖) * Real.exp (C * T) := by
      gcongr
      exact h1.trans ht.2
    gcongr
    · exact h4.trans h7
    · linarith

end growth
end SGF.CoolStart
