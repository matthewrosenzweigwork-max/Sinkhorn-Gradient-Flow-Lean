module

public import SinkhornGradientFlow.Slow.Late
public import SinkhornGradientFlow.Slow.DampedField
public import SinkhornGradientFlow.Slow.DampedMain

/-! # Proposition C.11: an evolution that comes close to `F` stays close to it (l. 18312–18326) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

omit [NeZero J] in
/-- iteration over intervals of length `S` -/
theorem iterate_intervals {Q Q' : ℝ → Prop} {S T a : ℝ} (S0 : 0 < S) (ha : Q a) (h : ∀ b ∈ Icc a T, Q b → (∀ v ∈ Icc 0 (min S (T - b)), Q' (b + v)) ∧ (b + S ≤ T → Q (b + S))) : ∀ u ∈ Icc a T, Q' u := by
  have key : ∀ n : ℕ, a + n * S ≤ T → Q (a + n * S) := by
    intro n
    induction n with
    | zero => intro _; simpa using ha
    | succ n ih =>
      intro hn
      have e : a + ((n + 1 : ℕ) : ℝ) * S = a + n * S + S := by push_cast; ring
      rw [e] at hn ⊢
      exact (h _ ⟨by linarith [mul_nonneg n.cast_nonneg S0.le (α := ℝ)], by linarith⟩ (ih (by linarith))).2 hn
  intro u hu
  set n := ⌊(u - a) / S⌋₊ with hn
  have h1 : (n : ℝ) * S ≤ u - a := (le_div_iff₀ S0).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 hu.1) S0.le))
  have h2 : u - a < (n + 1) * S := (div_lt_iff₀ S0).1 (Nat.lt_floor_add_one _)
  have h3 := (h (a + n * S) ⟨by linarith [mul_nonneg n.cast_nonneg S0.le (α := ℝ)], by linarith [hu.2]⟩ (key n (by linarith [hu.2]))).1 (u - (a + n * S)) ⟨by linarith, le_min (by linarith) (by linarith [hu.2])⟩
  rwa [add_sub_cancel] at h3

include hcs

/-- **l. 18312–18326**: an evolution that comes close to `F` stays close to it -/
theorem late_confinement {R₁ : ℝ} (hR₁ : 0 < R₁) : ∃ Cc r : ℝ, 0 < r ∧ ∀ Ccut ≥ Cc, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ →
    ∀ (Λ : D.Space) (T : ℝ) (R : Run s cs Ccut t Λ T), ∀ u₀ ∈ Icc 0 T, (∀ᵐ w ∂Λ.P, |(R.st u₀).H w - Λ.F w| ≤ r) →
      ∀ u ∈ Icc u₀ T, ∀ᵐ w ∂Λ.P, |(R.st u).H w - Λ.F w| < R₁ := by
  obtain ⟨R₀, C, R00, hD⟩ := damped_field s hcs
  have R₂0 : 0 < min R₁ R₀ := lt_min hR₁ R00
  obtain ⟨S, r₀, S1, r₀0, hS⟩ := damped_contraction s hcs R₂0
  have S0 : 0 < S := one_pos.trans S1
  obtain ⟨r, hr⟩ : ∃ r, r = min r₀ (min R₁ R₀) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact lt_min r₀0 R₂0
  have r1 : r ≤ r₀ := by rw [hr]; exact min_le_left _ _
  have r2 : r ≤ min R₁ R₀ := by rw [hr]; exact min_le_right _ _
  obtain ⟨Cc₁, h1⟩ := integral_equation_all s hcs
  obtain ⟨Cc₂, h2⟩ := vertical_run s hcs
  refine ⟨max Cc₁ (max Cc₂ 1), r, r0, fun Ccut hC => ?_⟩
  have Cp : 0 < Ccut := one_pos.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans hC))
  obtain ⟨C₁, t₁, t10, h1⟩ := h1 Ccut ((le_max_left _ _).trans hC)
  obtain ⟨C₂, t₂, t20, h2⟩ := h2 Ccut ((le_max_left _ _).trans ((le_max_right _ _).trans hC))
  obtain ⟨B, hB⟩ : ∃ B, B = r / 4 * Real.exp (-(|C| * S)) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  have eB : B * Real.exp (|C| * S) = r / 4 := by rw [hB, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  set n : ℝ := (Fintype.card s.idxR : ℝ) with hn
  have pa : ∀ C, Pl Ccut fun t => |cP Ccut t C| := fun C => (Pl.self C).mono fun t _ => (abs_abs _).le
  have pF : Pl Ccut fun t => (S + 1) * |cP Ccut t C₁| + |C| * n * S * |cP Ccut t C₂| := ((Pl.const _).mul (pa C₁)).add ((Pl.const _).mul (pa C₂))
  obtain ⟨t₃, t30, h3⟩ := pF.small (s := 1 / 2) (by norm_num) (half_pos B0)
  obtain ⟨t₄, t40, t41, h4⟩ := cut_large Cp 0
  refine ⟨min (min t₁ t₂) (min t₃ t₄), lt_min (lt_min t10 t20) (lt_min t30 t40), fun t ht ht₁ Λ T R u₀ hu₀ hu => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, ⟨g1, g2⟩, g3, g4⟩ := ht
  have hL := h4 t ⟨t0, g4⟩
  have h3 := h3 t ⟨t0, g3⟩ hL
  have h2 := h2 t ⟨t0, g2⟩ ht₁ Λ T R
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = t ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := by rw [hτ]; exact Real.rpow_nonneg t0.le _
  rw [← hτ] at h3 h2
  have q0 : 0 ≤ cP Ccut t C₂ := (h2 0 ⟨le_rfl, R.time⟩).1
  have small : (S + 1) * (|cP Ccut t C₁| * τ) + |C| * (n * (cP Ccut t C₂ * τ)) * S < B := by
    have a1 := (mul_le_mul_of_nonneg_right (le_abs_self _) τ0).trans h3
    rw [abs_of_nonneg q0] at a1
    linarith
  have hI := fun b (hb : b ∈ Icc 0 T) => (R.integral_from (h1 t ⟨t0, g1⟩ ht₁ Λ T R) hb).mono fun w hw r (hr : r ∈ Icc b T) => And.intro (hw r hr).1 ((hw r hr).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self (cP Ccut t C₁)) (Real.rpow_nonneg t0.le (1 / 2))) (show 0 ≤ r - b + 1 by linarith [hr.1])))
  rw [← hτ] at hI
  have hF : ∀ w, Λ.g s Λ.F w = 0 := by
    have nr : ∀ᵐ w ∂Λ.P, |(R.st u₀).H w - Λ.F w| ≤ R₀ := hu.mono fun w hw => hw.trans (r2.trans (min_le_right _ _))
    exact (hD Λ _ _ (R.st u₀).last.meas (R.st u₀).last.meas nr nr).2.2.2.1
  have hfg : ∀ H : Λ.Ω → ℝ, Measurable H → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R₀) → ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.f s H w| ≤ |C| * ∑ γ, |Λ.m s H γ| := fun H mH nH =>
    (hD Λ H H mH mH nH nH).2.2.1.mono fun w hw => hw.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hLip : ∀ (H H' : Λ.Ω → ℝ), Measurable H → Measurable H' → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R₀) → (∀ᵐ w ∂Λ.P, |H' w - Λ.F w| ≤ R₀) →
      ∀ r, (∀ᵐ w ∂Λ.P, |H w - H' w| ≤ r) → ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.g s H' w| ≤ |C| * r := fun H H' mH mH' nH nH' r hr => by
    obtain ⟨w₀, hw₀⟩ := hr.exists
    exact ((hD Λ H H' mH mH' nH nH').2.2.2.2.1 r hr).mono fun w hw => hw.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ((abs_nonneg _).trans hw₀))
  refine iterate_intervals (Q := fun b => ∀ᵐ w ∂Λ.P, |(R.st b).H w - Λ.F w| ≤ r) (Q' := fun u => ∀ᵐ w ∂Λ.P, |(R.st u).H w - Λ.F w| < R₁) S0 hu fun b hb hQ => ?_
  have hb0 : b ∈ Icc 0 T := ⟨hu₀.1.trans hb.1, hb.2⟩
  obtain ⟨Φ, sol, e0, near, fin⟩ := hS r ⟨r0, r1⟩ Λ (R.st b).H (R.st b).last.meas hQ
  have key := R.late_step (R₀ := R₀) (C := |C|) (q := cP Ccut t C₂) (τ := τ) (δ₁ := |cP Ccut t C₁| * τ) R00 (abs_nonneg _) q0 τ0 (by positivity) (fun u hu => (h2 u hu).2.1) (fun u hu => (h2 u hu).2.2) hI hfg hLip hF
    (S := S) (R₁ := min R₁ R₀) (B := B) S0 (min_le_right _ _) hb0 sol e0 near B0.le (by rw [eB]; linarith) small
  have bd : ∀ v ∈ Icc 0 (min S (T - b)), B * Real.exp (|C| * v) ≤ r / 4 := fun v hv => by
    rw [← eB]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hv.2.trans (min_le_left _ _)) (abs_nonneg _))) B0.le
  have tri : ∀ v w, |(R.st (b + v)).H w - Λ.F w| ≤ |(R.st (b + v)).H w - Φ v w| + |Φ v w - Λ.F w| := fun v w => by
    calc |(R.st (b + v)).H w - Λ.F w| = |((R.st (b + v)).H w - Φ v w) + (Φ v w - Λ.F w)| := by rw [sub_add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
  constructor
  · intro v hv
    filter_upwards [key v hv, near v ⟨hv.1, hv.2.trans (min_le_left _ _)⟩] with w a1 a2
    have := bd v hv
    linarith [tri v w, min_le_left R₁ R₀]
  · intro hbS
    have hv : S ∈ Icc 0 (min S (T - b)) := ⟨S0.le, le_min le_rfl (by linarith)⟩
    filter_upwards [key S hv, fin] with w a1 a2
    have := bd S hv
    linarith [tri S w]

end SGF.SlowText.Data
