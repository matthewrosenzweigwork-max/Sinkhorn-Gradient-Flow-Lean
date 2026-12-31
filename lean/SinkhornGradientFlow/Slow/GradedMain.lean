module

public import SinkhornGradientFlow.Slow.Graded

/-! # Proposition C.11: (ng:eq:graded) for the Hessian and its averages, and `𝓑 ≍ |Dδ|²` (l. 17764–17785, 17806) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

variable {J e e' : ℕ} [NeZero J]

namespace Data

variable {D : Data J e e'}

/-- the quadratic form of a graded matrix -/
def quad (K : Ix J e e' → Ix J e e' → ℝ) (b : Ix J e e' → ℝ) : ℝ := ∑ γ ∈ orders J e e' 1 48, ∑ γ' ∈ orders J e e' 1 48, b γ * K γ γ' * b γ'

/-- `|Db|²` -/
def dsq (t : ℝ) (b : Ix J e e' → ℝ) : ℝ := ∑ γ ∈ orders J e e' 1 48, t ^ (Finsupp.degree γ - 1) * b γ ^ 2

theorem dsq_nonneg {t : ℝ} (ht : 0 ≤ t) (b : Ix J e e' → ℝ) : 0 ≤ dsq t b := Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg ht _) (sq_nonneg _)

/-- a graded matrix is equivalent to the diagonal one -/
theorem quad_bounds (s : D.Selection) {C : ℝ} (C0 : 0 ≤ C) : ∃ c > 0, ∃ C' ≥ 0, ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∀ K : Ix J e e' → Ix J e e' → ℝ, IsGraded s C t K →
    ∀ b : Ix J e e' → ℝ, c * dsq t b ≤ quad K b ∧ quad K b ≤ C' * dsq t b := by
  classical
  obtain ⟨c₀, c₀0, C₁, C₁0, hL⟩ := leadForm_bounds s
  set I := orders J e e' 1 48 with hI
  set N : ℝ := (I.card : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have CN : 0 ≤ C * N := mul_nonneg C0 N0
  have δ0 : 0 < c₀ / (2 * (C * N + 1)) := by positivity
  refine ⟨c₀ / 2, half_pos c₀0, C₁ + C * N, by positivity, min 1 ((c₀ / (2 * (C * N + 1))) ^ 2), lt_min one_pos (by positivity), fun t ht K hK b => ?_⟩
  set u := √t with hu
  have u0 : 0 < u := Real.sqrt_pos.2 ht.1
  have ut : u ^ 2 = t := Real.sq_sqrt ht.1.le
  have u1 : u ≤ 1 := Real.sqrt_le_one.2 (ht.2.le.trans (min_le_left _ _))
  have uδ : C * N * u ≤ c₀ / 2 := by
    have h1 : u < c₀ / (2 * (C * N + 1)) := (Real.sqrt_lt' δ0).2 (ht.2.trans_le (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  set w : Ix J e e' → ℝ := fun γ => u ^ (Finsupp.degree γ - 1) * b γ with hw
  have ws : ∑ γ ∈ I, w γ ^ 2 = dsq t b := Finset.sum_congr rfl fun γ _ => by
    rw [hw, ← ut]; simp only [mul_pow, ← pow_mul]; rw [mul_comm (Finsupp.degree γ - 1) 2]
  have key : ∀ γ ∈ I, ∀ γ' ∈ I, |b γ * K γ γ' * b γ' - w γ * (if Finsupp.degree γ = Finsupp.degree γ' then lead s γ γ' else 0) * w γ'| ≤ C * u * (|w γ| * |w γ'|) := by
    intro γ hγ γ' hγ'
    obtain ⟨-, h1, h2⟩ := hK γ hγ γ' hγ'
    have g1 := (mem_orders.1 hγ).1
    have g1' := (mem_orders.1 hγ').1
    have ab : |w γ| * |w γ'| = u ^ (Finsupp.degree γ - 1) * u ^ (Finsupp.degree γ' - 1) * (|b γ| * |b γ'|) := by
      simp only [hw, abs_mul, abs_of_pos (pow_pos u0 _)]
      ring
    have fin : ∀ X : ℝ, |X| ≤ C * (u * (u ^ (Finsupp.degree γ - 1) * u ^ (Finsupp.degree γ' - 1))) → |b γ * X * b γ'| ≤ C * u * (|w γ| * |w γ'|) := fun X hX => by
      rw [ab, abs_mul, abs_mul]
      calc |b γ| * |X| * |b γ'| = |X| * (|b γ| * |b γ'|) := by ring
        _ ≤ C * (u * (u ^ (Finsupp.degree γ - 1) * u ^ (Finsupp.degree γ' - 1))) * (|b γ| * |b γ'|) := mul_le_mul_of_nonneg_right hX (by positivity)
        _ = _ := by ring
    split_ifs with hd
    · have h3 := h2 hd
      have e1 : b γ * K γ γ' * b γ' - w γ * lead s γ γ' * w γ' = b γ * (K γ γ' - t ^ (Finsupp.degree γ - 1) * lead s γ γ') * b γ' := by
        simp only [hw]
        rw [← hd, ← ut, ← pow_mul, mul_comm 2, pow_mul]
        ring
      rw [e1]
      refine fin _ (h3.trans (mul_le_mul_of_nonneg_left ?_ C0))
      rw [← hd, ← ut, ← pow_mul, ← pow_add, ← pow_succ']
      exact pow_le_pow_of_le_one u0.le u1 (by omega)
    · rw [mul_zero, zero_mul, sub_zero]
      refine fin _ (h1.trans (mul_le_mul_of_nonneg_left ?_ C0))
      rw [← ut, ← pow_mul, ← pow_add, ← pow_succ']
      refine pow_le_pow_of_le_one u0.le u1 ?_
      rcases lt_or_gt_of_ne hd with h | h
      · rw [max_eq_right h.le]; omega
      · rw [max_eq_left h.le]; omega
  have err : |quad K b - leadForm s w| ≤ C * N * u * dsq t b := by
    rw [quad, leadForm, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ γ ∈ I, ∑ γ' ∈ I, C * u * (|w γ| * |w γ'|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
          rw [← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ' hγ' => key γ hγ γ' hγ')
      _ = C * u * (∑ γ ∈ I, |w γ|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
          simp only [Finset.mul_sum]
      _ ≤ C * u * (N * ∑ γ ∈ I, |w γ| ^ 2) := mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq) (mul_nonneg C0 u0.le)
      _ = _ := by simp only [sq_abs, ws]; ring
  have h3 := hL w
  rw [ws] at h3
  have S0 := dsq_nonneg ht.1.le b
  obtain ⟨e1, e2⟩ := abs_le.1 err
  have h4 : C * N * u * dsq t b ≤ c₀ / 2 * dsq t b := mul_le_mul_of_nonneg_right uδ S0
  have h5 : C * N * u * dsq t b ≤ C * N * dsq t b := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right CN u1) S0
  constructor <;> linarith

/-- **l. 17764–17785, (ng:eq:graded)**, for the Hessian at a point and for its average on the segment from zero, with
`λ = ∇𝓑 = Kδ` (l. 17806) and `𝓑 ≍ |Dδ|²` -/
theorem graded (s : D.Selection) (R : ℝ) : ∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ →
    ∀ m : Ix J e e' → ℝ, (∀ α ∈ orders J e e' 1 48, |m α| ≤ R) →
    (∀ K : Ix J e e' → Ix J e e' → ℝ, (K = s.K t m ∨ K = fun γ γ' => ∫ r in (0 : ℝ)..1, s.K t (r • m) γ γ') →
      (∀ b : Ix J e e' → ℝ,
        c * ∑ γ ∈ orders J e e' 1 48, t ^ (Finsupp.degree γ - 1) * b γ ^ 2 ≤
            ∑ γ ∈ orders J e e' 1 48, ∑ γ' ∈ orders J e e' 1 48, b γ * K γ γ' * b γ' ∧
          ∑ γ ∈ orders J e e' 1 48, ∑ γ' ∈ orders J e e' 1 48, b γ * K γ γ' * b γ' ≤
            C * ∑ γ ∈ orders J e e' 1 48, t ^ (Finsupp.degree γ - 1) * b γ ^ 2) ∧
      ∀ γ ∈ orders J e e' 1 48, ∀ γ' ∈ orders J e e' 1 48, K γ γ' = K γ' γ ∧
        |K γ γ'| ≤ C * t ^ (max (Finsupp.degree γ) (Finsupp.degree γ') - 1) ∧
        (Finsupp.degree γ = Finsupp.degree γ' → |K γ γ' - t ^ (Finsupp.degree γ - 1) *
          ∑ α ∈ ofOrder (Bx J e e' ⊕ Unit) (Finsupp.degree γ), s.chg α γ * s.chg α γ' / fact α| ≤
            C * t ^ Finsupp.degree γ)) ∧
    ∀ δ : Ix J e e' → ℝ, (∀ α ∈ orders J e e' 1 48, m α = ∑ γ ∈ orders J e e' 1 48, s.chg α γ * δ γ) →
      (∀ γ ∈ orders J e e' 1 48, ∑ α ∈ orders J e e' 1 48, s.chg α γ * D.calBD t α m =
        ∑ γ' ∈ orders J e e' 1 48, (∫ r in (0 : ℝ)..1, s.K t (r • m) γ γ') * δ γ') ∧
      c * ∑ γ ∈ orders J e e' 1 48, t ^ (Finsupp.degree γ - 1) * δ γ ^ 2 ≤ D.calB t m ∧
      D.calB t m ≤ C * ∑ γ ∈ orders J e e' 1 48, t ^ (Finsupp.degree γ - 1) * δ γ ^ 2 := by
  classical
  obtain ⟨C, C0, hK⟩ := K_graded s R
  obtain ⟨c, c0, C', C'0, t₀, t₀0, hq⟩ := quad_bounds s C0
  refine ⟨c / 2, C + C', min t₀ 1, half_pos c0, lt_min t₀0 one_pos, fun t ht ht₁ m hm => ?_⟩
  have t0 := ht.1
  have t1 : t ≤ 1 := ht.2.le.trans (min_le_right _ _)
  have htt : t ∈ Ioo 0 t₀ := ⟨t0, ht.2.trans_le (min_le_left _ _)⟩
  have htD : t ∈ Ioo 0 D.t₁ := ⟨t0, ht₁⟩
  have hr : ∀ r ∈ Icc (0 : ℝ) 1, IsGraded s C t (s.K t (r • m)) := fun r hr => hK t htD t1 _ fun α hα => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (hm α hα)
  have hcont : ∀ γ γ', Continuous fun r : ℝ => s.K t (r • m) γ γ' := fun γ γ' => by
    simp only [K_eq]
    exact continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun α' _ => continuous_const.mul (D.continuous_hess t m α α')
  have S0 : ∀ b : Ix J e e' → ℝ, 0 ≤ ∑ γ ∈ orders J e e' 1 48, t ^ (Finsupp.degree γ - 1) * b γ ^ 2 := dsq_nonneg t0.le
  refine ⟨fun K hKK => ?_, fun δ hδ => ?_⟩
  · have g : IsGraded s C t K := by
      rcases hKK with rfl | rfl
      · have := hr 1 (right_mem_Icc.2 zero_le_one)
        rwa [one_smul] at this
      · exact IsGraded.average hr hcont
    refine ⟨fun b => ?_, fun γ hγ γ' hγ' => ?_⟩
    · have h := hq t htt K g b
      have h0 := S0 b
      refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (by linarith) h0
      · exact mul_le_mul_of_nonneg_right (by linarith) h0
    · obtain ⟨h1, h2, h3⟩ := g γ hγ γ' hγ'
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg t0.le _)), fun hd => (h3 hd).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg t0.le _))⟩
  -- the change of variables `m = P δ`
  have hz := breg_zero (D := D) htD
  have expand : ∀ (f : Ix J e e' → ℝ), ∑ β ∈ orders J e e' 1 48, f β * m β = ∑ γ' ∈ orders J e e' 1 48, (∑ β ∈ orders J e e' 1 48, s.chg β γ' * f β) * δ γ' := fun f => by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [hδ β hβ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ' _ => by ring
  refine ⟨fun γ hγ => ?_, ?_⟩
  · have ftc : ∀ α, D.calBD t α m = ∫ r in (0 : ℝ)..1, ∑ β ∈ orders J e e' 1 48, D.hess t (r • m) α β * m β := fun α => by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun r _ => D.hasDerivAt_calBD t m α r)
        ((continuous_finsetSum _ fun β _ => (D.continuous_hess t m α β).mul continuous_const).intervalIntegrable _ _)
      rw [h, one_smul, zero_smul, hz.2.2 α, sub_zero]
    simp only [ftc]
    have e1 : ∀ α, s.chg α γ * ∫ r in (0 : ℝ)..1, ∑ β ∈ orders J e e' 1 48, D.hess t (r • m) α β * m β =
        ∫ r in (0 : ℝ)..1, s.chg α γ * ∑ β ∈ orders J e e' 1 48, D.hess t (r • m) α β * m β := fun α => (intervalIntegral.integral_const_mul _ _).symm
    simp only [e1]
    have i1 : ∀ α ∈ orders J e e' 1 48, IntervalIntegrable (fun r : ℝ => s.chg α γ * ∑ β ∈ orders J e e' 1 48, D.hess t (r • m) α β * m β) volume 0 1 := fun α _ =>
      Continuous.intervalIntegrable (continuous_const.mul (continuous_finsetSum _ fun β _ => (D.continuous_hess t m α β).mul continuous_const)) _ _
    rw [← intervalIntegral.integral_finsetSum i1]
    have e2 : ∀ γ', (∫ r in (0 : ℝ)..1, s.K t (r • m) γ γ') * δ γ' = ∫ r in (0 : ℝ)..1, s.K t (r • m) γ γ' * δ γ' := fun γ' => (intervalIntegral.integral_mul_const _ _).symm
    simp only [e2]
    have i2 : ∀ γ' ∈ orders J e e' 1 48, IntervalIntegrable (fun r : ℝ => s.K t (r • m) γ γ' * δ γ') volume 0 1 := fun γ' _ =>
      Continuous.intervalIntegrable ((hcont γ γ').mul continuous_const) _ _
    rw [← intervalIntegral.integral_finsetSum i2]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [expand, K_eq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ' _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  · have d1 := D.hasDerivAt_calB t m
    have d2 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ∑ α ∈ orders J e e' 1 48, D.calBD t α (r • m) * m α) (quad (s.K t (r • m)) δ) r := fun r => by
      refine (HasDerivAt.fun_sum fun α _ => (D.hasDerivAt_calBD t m α r).mul_const (m α)).congr_deriv ?_
      rw [expand, quad]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [expand, K_eq, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ' _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have f0 : D.calB t ((0 : ℝ) • m) = 0 := by rw [zero_smul, hz.2.1]
    have g0 : ∑ α ∈ orders J e e' 1 48, D.calBD t α ((0 : ℝ) • m) * m α = 0 := Finset.sum_eq_zero fun α _ => by rw [zero_smul, hz.2.2 α, zero_mul]
    have lo := taylor_lower d1 d2 f0 g0 (A := c * dsq t δ) fun r h => (hq t htt _ (hr r h) δ).1
    have up := taylor_upper d1 d2 f0 g0 (A := C' * dsq t δ) fun r h => (hq t htt _ (hr r h) δ).2
    rw [one_smul] at lo up
    have h0 := dsq_nonneg t0.le δ
    refine ⟨?_, ?_⟩
    · refine le_trans (le_of_eq ?_) lo
      rw [dsq]; ring
    · refine up.trans ?_
      change _ ≤ (C + C') * dsq t δ
      nlinarith [mul_nonneg C0 h0, mul_nonneg C'0 h0]

end Data

end SGF.SlowText
