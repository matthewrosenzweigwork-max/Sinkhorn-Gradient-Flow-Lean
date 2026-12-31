module
public import SinkhornGradientFlow.Iteration.SelfMean
public import SinkhornGradientFlow.Iteration.CrossRow
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.DefectForm
import SinkhornGradientFlow.Nested.Trim
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Plans.RowLaw

/-! # The velocity and its derivative in terms of the two squares, at a point

Manuscript, Section 7.2, lines 9315–9318 and 9350–9361: the conditional forms of the Jensen and Cauchy–Schwarz inequalities,
in one coordinate direction `u` of the eigenbasis. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

section covariance
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}

theorem integral_mul_sq_le_of_memLp (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (∫ x, X x * Y x ∂P) ^ 2 ≤ (∫ x, X x ^ 2 ∂P) * ∫ x, Y x ^ 2 ∂P := by
  have h1 := hX.integrable_sq
  have h2 := hY.integrable_sq
  have h3 : Integrable (fun x => X x * Y x) P := hX.integrable_mul hY
  have h := discrim_le_zero (a := ∫ x, Y x ^ 2 ∂P) (b := 2 * ∫ x, X x * Y x ∂P) (c := ∫ x, X x ^ 2 ∂P) fun t => by
    have e : ∫ x, (t * Y x + X x) ^ 2 ∂P = (∫ x, Y x ^ 2 ∂P) * (t * t) + (2 * ∫ x, X x * Y x ∂P) * t + ∫ x, X x ^ 2 ∂P := by
      have e1 : ∀ x, (t * Y x + X x) ^ 2 = t * t * Y x ^ 2 + 2 * t * (X x * Y x) + X x ^ 2 := fun x => by ring
      simp only [e1]
      have j1 : Integrable (fun x => t * t * Y x ^ 2 + 2 * t * (X x * Y x)) P := (h2.const_mul _).add (h3.const_mul _)
      rw [integral_add j1 h1, integral_add (h2.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [← e]; exact integral_nonneg fun x => sq_nonneg _
  rw [discrim] at h
  nlinarith

theorem sq_integral_le (hX : MemLp X 2 P) : (∫ x, X x ∂P) ^ 2 ≤ ∫ x, X x ^ 2 ∂P := by
  simpa using integral_mul_sq_le_of_memLp hX (memLp_const (1 : ℝ))

theorem integral_sub_mean_sq_le (hX : MemLp X 2 P) : ∫ x, (X x - ∫ y, X y ∂P) ^ 2 ∂P ≤ ∫ x, X x ^ 2 ∂P := by
  have h := variance_eq_sub hX
  rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable] at h
  simp only [Pi.pow_apply] at h
  rw [h]
  linarith [sq_nonneg (∫ y, X y ∂P)]

theorem covariance_sq_le (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] ^ 2 ≤ (∫ x, X x ^ 2 ∂P) * ∫ x, Y x ^ 2 ∂P := by
  refine (integral_mul_sq_le_of_memLp (hX.sub (memLp_const _)) (hY.sub (memLp_const _))).trans ?_
  exact mul_le_mul (integral_sub_mean_sq_le hX) (integral_sub_mean_sq_le hY) (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)

end covariance

variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ} {a : ℝ} {M : ℝ≥0}

/-- l. 9315–9318: Jensen's inequality for the difference of `Γ` times (ng:crossmean) and (ng:selfmean) -/
theorem inner_velocity_sq_le (h : IsMatchedTarget ε p U) (hq : q ∈ gaussianSet (E d) a M) (hp : p ∈ gaussianSet (E d) a M)
    (ha : 0 < a) (hd : IsDualPair ε q p f g) (x u : E d) {β ρ : ℝ} (hβ : β ≠ 0) (hρ : IsCorrelation ε β ρ) :
    ⟪velocity ε q p x, u⟫ ^ 2 ≤ 2 * ∫ w, midW ε q u ρ (midAt ε x w) ^ 2 ∂rowMid ε q x +
      2 * ∫ y, crossM ε q p U u β ρ y ^ 2 ∂rowLaw ε p g x := by
  have hG := hasGaussianMoment_of_mem_gaussianSet ha hp
  have := hd.isProbabilityMeasure_rowLaw (Or.inl hG) x
  obtain ⟨c1, c2, -⟩ := crossM_moments h hq hp ha hd x u hβ hρ
  have s1 := sq_integral_le (memLp_midW (ε := ε) (q := q) x u ρ)
  have s2 := sq_integral_le c1
  have s3 : 0 ≤ ∫ y, crossM ε q p U u β ρ y ^ 2 ∂rowLaw ε p g x := integral_nonneg fun _ => sq_nonneg _
  set W := ∫ w, midW ε q u ρ (midAt ε x w) ∂rowMid ε q x with hW
  set K := ∫ y, crossM ε q p U u β ρ y ∂rowLaw ε p g x with hK
  have e1 : W = ⟪condMean ε q q x, u⟫ - ρ * ⟪x, u⟫ := integral_midW x u ρ
  have hρ0 := hρ.1
  have hρ1 := hρ.2.1
  have e : ⟪velocity ε q p x, u⟫ = ρ * K - W := by
    have : velocity ε q p x = condMean ε q p x - condMean ε q q x := rfl
    rw [this, inner_sub_left, e1, c2]
    field_simp
    ring
  have h1 : ρ ^ 2 * K ^ 2 ≤ K ^ 2 := by
    have : ρ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg K]
  rw [e]
  nlinarith [sq_nonneg (ρ * K + W)]

/-- l. 9350–9361: the Cauchy–Schwarz inequality for the two covariances -/
theorem exists_inner_fderiv_velocity_sq_le (d : ℕ) (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ gaussianSet (E d) a M, ∀ p ∈ gaussianSet (E d) a M, ∀ U, IsMatchedTarget ε p U →
      ∀ f g, IsDualPair ε q p f g → ∀ (u : E d) {β ρ : ℝ}, β ≠ 0 → IsCorrelation ε β ρ → ∀ x v : E d,
      ⟪fderiv ℝ (velocity ε q p) x v, u⟫ ^ 2 ≤ C * (‖v‖ ^ 2 * (1 + ‖x‖ ^ 2)) *
        (∫ w, midW ε q u ρ (midAt ε x w) ^ 2 ∂rowMid ε q x + ∫ y, crossM ε q p U u β ρ y ^ 2 ∂rowLaw ε p g x) := by
  have hε := ε.2
  obtain ⟨C, hC, H⟩ := exists_row_moment (E d) ε ha M 2
  refine ⟨8 * (C + 1 + ε.1) / ε.1 ^ 2, by positivity, fun q hq p hp U h f g hd u β ρ hβ hρ x v => ?_⟩
  have hG := hasGaussianMoment_of_mem_gaussianSet ha hp
  have := hd.isProbabilityMeasure_rowLaw (Or.inl hG) x
  obtain ⟨c1, -, c3⟩ := crossM_moments h hq hp ha hd x u hβ hρ
  have hY : MemLp (fun y : E d => ⟪y, v⟫) 2 (rowLaw ε p g x) := (hd.memLp_id_rowLaw (Or.inl hG) x).inner_const v
  have s1 := covariance_sq_le (memLp_midW (ε := ε) (q := q) x u ρ) (memLp_midAt (ε := ε) (q := q) x v)
  have s2 := covariance_sq_le c1 hY
  have k1 := covariance_midW (ε := ε) (q := q) x u v ρ
  have k2 := c3 v
  set A := ∫ w, midW ε q u ρ (midAt ε x w) ^ 2 ∂rowMid ε q x with hA
  set B := ∫ y, crossM ε q p U u β ρ y ^ 2 ∂rowLaw ε p g x with hB
  have A0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have B0 : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have m1 : ∫ w, ⟪midAt ε x w, v⟫ ^ 2 ∂rowMid ε q x ≤ (C + 1 + ε.1) * (‖v‖ ^ 2 * (1 + ‖x‖ ^ 2)) := by
    refine (integral_midAt_sq_le x v).trans ?_
    have := (H q hq q hq _ _ (Lin.isDualPair_selfPot ε q) x).2
    calc _ ≤ ‖v‖ ^ 2 * (‖x‖ ^ 2 + C * (1 + ‖x‖ ^ 2) + ε.1) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ ‖v‖ ^ 2 * (1 + ε.1 * ‖x‖ ^ 2) := by positivity
          linarith
  have m2 : ∫ y, ⟪y, v⟫ ^ 2 ∂rowLaw ε p g x ≤ (C + 1 + ε.1) * (‖v‖ ^ 2 * (1 + ‖x‖ ^ 2)) := by
    obtain ⟨n1, n2⟩ := H q hq p hp _ _ hd x
    calc _ ≤ ∫ y, ‖v‖ ^ 2 * ‖y‖ ^ 2 ∂rowLaw ε p g x := by
          refine integral_mono hY.integrable_sq (n1.const_mul _) fun y => ?_
          simp only
          rw [← mul_pow, ← sq_abs]; gcongr; rw [mul_comm]; exact abs_real_inner_le_norm _ _
      _ = ‖v‖ ^ 2 * ∫ y, ‖y‖ ^ 2 ∂rowLaw ε p g x := integral_const_mul _ _
      _ ≤ ‖v‖ ^ 2 * (C * (1 + ‖x‖ ^ 2)) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ (1 + ε.1) * (‖v‖ ^ 2 * (1 + ‖x‖ ^ 2)) := by positivity
          linarith
  set K := (C + 1 + ε.1) * (‖v‖ ^ 2 * (1 + ‖x‖ ^ 2)) with hK
  set c₁ := cov[fun w => midW ε q u ρ (midAt ε x w), fun w => ⟪midAt ε x w, v⟫; rowMid ε q x] with hc₁
  set c₂ := cov[crossM ε q p U u β ρ, fun y => ⟪y, v⟫; rowLaw ε p g x] with hc₂
  have t1 : c₁ ^ 2 ≤ A * K := s1.trans (by gcongr)
  have t2 : c₂ ^ 2 ≤ B * K := s2.trans (by gcongr)
  have e : ε.1 * ⟪fderiv ℝ (velocity ε q p) x v, u⟫ = ρ * c₂ - 2 * c₁ := by
    have d1 := (contDiff_condMean_of ε (q := q) (Or.inl hG) 1).differentiable (by norm_num) x
    have d2 := (contDiff_condMean_of ε (q := q) (ν := q) (Or.inr rfl) 1).differentiable (by norm_num) x
    have : fderiv ℝ (velocity ε q p) x = fderiv ℝ (condMean ε q p) x - fderiv ℝ (condMean ε q q) x := fderiv_sub d1 d2
    rw [this, sub_apply, inner_sub_left, k1, k2]
    ring
  have h1 : ρ ^ 2 * c₂ ^ 2 ≤ c₂ ^ 2 := by
    have : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2.1]
    nlinarith [sq_nonneg c₂]
  have K0 : 0 ≤ K := by positivity
  have h2 : ε.1 ^ 2 * ⟪fderiv ℝ (velocity ε q p) x v, u⟫ ^ 2 ≤ 8 * K * (A + B) := by
    rw [← mul_pow, e]
    nlinarith [sq_nonneg (ρ * c₂ + 2 * c₁), mul_nonneg B0 K0]
  have e3 : 8 * (C + 1 + ε.1) / ε.1 ^ 2 * (‖v‖ ^ 2 * (1 + ‖x‖ ^ 2)) * (A + B) = 8 * K * (A + B) / ε.1 ^ 2 := by
    rw [hK]; ring
  rw [e3, le_div_iff₀ (by positivity)]
  linarith

end SGF
