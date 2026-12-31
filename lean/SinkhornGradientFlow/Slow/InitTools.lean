module

public import SinkhornGradientFlow.Slow.Pairing
public import SinkhornGradientFlow.Slow.CutTail
import SinkhornGradientFlow.Independent.PairMoments

/-! # Proposition C.11: comparison of the initial positions with `(z_*, G)` (l. 17789–17797) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

theorem abs_clip_le {L : ℝ} (hL : 0 ≤ L) (g : ℝ) : |EndText.clip L g| ≤ L :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clip_of_le {L g : ℝ} (h : |g| ≤ L) : EndText.clip L g = g := by
  rw [abs_le] at h
  rw [EndText.clip, min_eq_left h.2, max_eq_right h.1]

theorem abs_clip_le_abs {L : ℝ} (hL : 0 ≤ L) (g : ℝ) : |EndText.clip L g| ≤ |g| := by
  rcases le_total |g| L with h | h
  · rw [clip_of_le h]
  · exact (abs_clip_le hL g).trans h

theorem measurable_clip (L : ℝ) : Measurable (EndText.clip L) := measurable_const.max (measurable_id.min measurable_const)

theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) : (1 + x) ^ N ≤ 2 ^ N * (1 + x ^ N) := by
  rcases le_total x 1 with h | h
  · calc _ ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg hx N))
  · calc _ ≤ (2 * x) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * x ^ N := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- the growth function on the tail -/
@[expose] def tail (N : ℕ) (L g : ℝ) : ℝ := {g : ℝ | L < |g|}.indicator (fun g => 1 + |g| ^ N) g

theorem tail_nonneg (N : ℕ) (L g : ℝ) : 0 ≤ tail N L g := indicator_nonneg (fun _ _ => by positivity) _

theorem measurable_tail (N : ℕ) (L : ℝ) : Measurable (tail N L) :=
  Measurable.indicator (by fun_prop) (measurableSet_lt measurable_const measurable_norm)

theorem tail_sq (N : ℕ) (L g : ℝ) : tail N L g ^ 2 ≤ 2 * tail (2 * N) L g := by
  by_cases h : L < |g|
  · rw [tail, tail, indicator_of_mem (show g ∈ {g : ℝ | L < |g|} from h), indicator_of_mem (show g ∈ {g : ℝ | L < |g|} from h), mul_comm 2 N, pow_mul]
    nlinarith [sq_nonneg (1 - |g| ^ N)]
  · rw [tail, tail, indicator_of_notMem (show g ∉ {g : ℝ | L < |g|} from h), indicator_of_notMem (show g ∉ {g : ℝ | L < |g|} from h)]
    norm_num

variable {J e e' : ℕ} [NeZero J]

namespace Data

variable {D : Data J e e'}

theorem tail_power (B : ℝ) (N n : ℕ) : ∃ Cc K : ℝ, 0 < Cc ∧ 0 ≤ K ∧ ∀ Ccut ≥ Cc, ∀ t ∈ Ioo (0 : ℝ) 1, Integrable (tail N (EndText.cutL Ccut t)) (lineGaussian B) ∧ ∫ g, tail N (EndText.cutL Ccut t) g ∂lineGaussian B ≤ K * t ^ n := by
  obtain ⟨a, K, a0, K0, h⟩ := tail_bound B N
  refine ⟨√(n / a) + 1, K, by positivity, K0, fun Ccut hC t ht => ?_⟩
  have hC0 : 0 ≤ Ccut := le_trans (by positivity) hC
  have hC2 : (n : ℝ) ≤ a * Ccut ^ 2 := by
    have h1 : n / a ≤ Ccut ^ 2 := by
      rw [← Real.sq_sqrt (show 0 ≤ n / a by positivity)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    rwa [div_le_iff₀ a0, mul_comm] at h1
  have m : ∀ L : ℝ, MeasurableSet {g : ℝ | L < |g|} := fun L => measurableSet_lt measurable_const measurable_norm
  obtain ⟨h1, h2⟩ := h (EndText.cutL Ccut t) (mul_nonneg hC0 (Real.sqrt_nonneg _))
  refine ⟨h1.indicator (m _), ?_⟩
  have e : ∫ g, tail N (EndText.cutL Ccut t) g ∂lineGaussian B = ∫ g in {g : ℝ | EndText.cutL Ccut t < |g|}, (1 + |g| ^ N) ∂lineGaussian B := integral_indicator (m _)
  rw [e]
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ K0)
  rw [cutL_sq Ccut ht, ← Real.exp_log (pow_pos ht.1 n), Real.exp_le_exp, Real.log_pow]
  have := Real.log_nonpos ht.1.le ht.2.le
  nlinarith

/-- the tail tends to zero for any positive cutoff constant -/
theorem tail_small (B : ℝ) (N : ℕ) {Ccut : ℝ} (hC : 0 < Ccut) {η : ℝ} (hη : 0 < η) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo (0 : ℝ) t₀, Integrable (tail N (EndText.cutL Ccut t)) (lineGaussian B) ∧ ∫ g, tail N (EndText.cutL Ccut t) g ∂lineGaussian B ≤ η := by
  obtain ⟨a, K, a0, K0, h⟩ := tail_bound B N
  obtain ⟨t₁, t10, h1⟩ := rpow_small (s := a * Ccut ^ 2) (by positivity) (K := η / (K + 1)) (by positivity)
  refine ⟨min t₁ 1, lt_min t10 one_pos, fun t ht => ?_⟩
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have m : ∀ L : ℝ, MeasurableSet {g : ℝ | L < |g|} := fun L => measurableSet_lt measurable_const measurable_norm
  obtain ⟨i, h2⟩ := h (EndText.cutL Ccut t) (mul_nonneg hC.le (Real.sqrt_nonneg _))
  refine ⟨i.indicator (m _), ?_⟩
  have e : ∫ g, tail N (EndText.cutL Ccut t) g ∂lineGaussian B = ∫ g in {g : ℝ | EndText.cutL Ccut t < |g|}, (1 + |g| ^ N) ∂lineGaussian B := integral_indicator (m _)
  have e2 : Real.exp (-a * EndText.cutL Ccut t ^ 2) = t ^ (a * Ccut ^ 2) := by
    rw [cutL_sq Ccut ht', Real.rpow_def_of_pos ht.1]; ring_nf
  rw [e]
  rw [e2] at h2
  have h3 := h1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have h4 := Real.rpow_nonneg ht.1.le (a * Ccut ^ 2)
  calc _ ≤ K * t ^ (a * Ccut ^ 2) := h2
    _ ≤ (K + 1) * (η / (K + 1)) := mul_le_mul (by linarith) h3 h4 (by linarith)
    _ = η := mul_div_cancel₀ _ (by positivity)

/-- integrals of functions of `G` -/
theorem Space.integral_line (Λ : D.Space) {φ : ℝ → ℝ} (hφ : Measurable φ) (iφ : Integrable φ (lineGaussian D.B)) : Integrable (fun w => φ (Λ.lab w).2) Λ.P ∧ ∫ w, φ (Λ.lab w).2 ∂Λ.P = ∫ g, φ g ∂lineGaussian D.B := by
  have h := CodePair.integral_label D.pair (F := fun w => φ w.2) (hφ.comp measurable_snd) fun _ => iφ
  have m : AEStronglyMeasurable (fun w : D.Lb => φ w.2) (labelMeasure D.B D.S D.S') := (hφ.comp measurable_snd).aestronglyMeasurable
  refine ⟨?_, (Λ.law.integral_comp (f := fun w : D.Lb => φ w.2) m).trans (h.2.trans ?_)⟩
  · have h1 := h.1
    rw [← Λ.law.map_eq] at h1 m
    exact (integrable_map_measure m Λ.law.aemeasurable).1 h1
  · have h2 := D.sum_wt
    rw [Fintype.sum_prod_type] at h2
    have h3 : ∑ i, ∑ j, D.S.a i * D.S'.a j * ∫ g, φ g ∂lineGaussian D.B = (∑ i, ∑ j, D.wt (i, j)) * ∫ g, φ g ∂lineGaussian D.B := by
      simp only [Finset.sum_mul]; rfl
    rw [h3, h2, one_mul]

/-- a polynomial at a point near `(z_*, clip G)` against its value at `(z_*, G)` -/
theorem near_label {A : Type*} (I : Finset A) (f : A → Jt J e e' → ℝ) (hf : ∀ α, ∃ p : MvPolynomial (Bx J e e' ⊕ Unit) ℝ, f α = fun x => MvPolynomial.eval (fun i => x i) p) :
    ∃ C K : ℝ, ∃ N : ℕ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ L ≥ (1 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, ∀ (ij : Fin D.S.n × Fin D.S'.n) (g : ℝ) (x : Jt J e e'), ‖blocks x - D.site ij‖ ≤ r → |lastCoord x - EndText.clip L g| ≤ r → ∀ α ∈ I,
      |f α x - f α (D.at' ij g)| ≤ C * L ^ N * r + K * tail N L g := by
  obtain ⟨C, C1, N, h⟩ := ballBounds_family I f hf
  have k1 := one_le_Kz (D := D)
  refine ⟨2 * (C * (D.Kz + 3) ^ N), 2 * (C * ((D.Kz + 1) ^ N * 2 ^ N)), N, by positivity, by positivity, fun L hL r hr ij g x h1 h2 α hα => ?_⟩
  have L0 : 0 ≤ L := by linarith
  set y := D.at' ij (EndText.clip L g) with hy
  have ny : ∀ u, ‖D.at' ij u‖ ≤ D.Kz + |u| := fun u => (norm_le_blocks_add _).trans (add_le_add (norm_site_le ij) le_rfl)
  have nxy : ‖x - y‖ ≤ 2 * r := (norm_le_blocks_add _).trans (by rw [two_mul]; exact add_le_add h1 h2)
  have R1 : D.Kz + 2 + L ≤ (D.Kz + 3) * L := by nlinarith
  have by' : ‖y‖ ≤ (D.Kz + 3) * L := (ny _).trans (by linarith [abs_clip_le L0 g])
  have bx : ‖x‖ ≤ (D.Kz + 3) * L := by
    have : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
    linarith [ny (EndText.clip L g), abs_clip_le L0 g, hr.2]
  have a1 : |f α x - f α y| ≤ 2 * (C * (D.Kz + 3) ^ N) * L ^ N * r := by
    refine ((h α hα).lip _ (by nlinarith) _ _ bx by').trans ((mul_le_mul_of_nonneg_left nxy (by positivity)).trans (le_of_eq ?_))
    rw [mul_pow]; ring
  have a2 : |f α y - f α (D.at' ij g)| ≤ 2 * (C * ((D.Kz + 1) ^ N * 2 ^ N)) * tail N L g := by
    by_cases hg : L < |g|
    · rw [tail, indicator_of_mem (show g ∈ {g : ℝ | L < |g|} from hg)]
      have b : ∀ u, |u| ≤ |g| → |f α (D.at' ij u)| ≤ C * ((D.Kz + 1) ^ N * 2 ^ N) * (1 + |g| ^ N) := fun u hu => by
        have g0 := abs_nonneg g
        have c1 : ‖D.at' ij u‖ ≤ (D.Kz + 1) * (1 + |g|) := (ny u).trans (by nlinarith)
        refine ((h α hα).val _ (by nlinarith) _ c1).trans ?_
        rw [mul_pow]
        have := mul_le_mul_of_nonneg_left (one_add_pow_le g0 N) (show 0 ≤ C * (D.Kz + 1) ^ N by positivity)
        linarith
      have := (abs_sub _ _).trans (add_le_add (b _ (abs_clip_le_abs L0 g)) (b g le_rfl))
      linarith
    · rw [hy, clip_of_le (not_lt.1 hg), sub_self, abs_zero]
      exact mul_nonneg (by positivity) (tail_nonneg _ _ _)
  calc _ = |(f α x - f α y) + (f α y - f α (D.at' ij g))| := by rw [sub_add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add a1 a2)

end Data

end SGF.SlowText
