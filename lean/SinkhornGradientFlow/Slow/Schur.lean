module

public import SinkhornGradientFlow.Slow.LambdaA
public import SinkhornGradientFlow.Slow.SchurAlg

/-! # Proposition C.11: elimination of `δ_R`, (ng:eq:schur) and (ng:eq:As) (l. 17849–17880, 17943–17948) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the index set as a union of `A` and `R` -/
theorem sum_AR (s : D.Selection) {M : Type*} [AddCommMonoid M] (f : Ix J e e' → M) : ∑ γ ∈ orders J e e' 1 48, f γ = ∑ γ : s.idxA, f γ + ∑ γ : s.idxR, f γ := by
  classical
  rw [Finset.sum_coe_sort s.idxA f, Finset.sum_coe_sort s.idxR f, add_comm]
  refine (Finset.sum_filter_add_sum_filter_not (orders J e e' 1 48) (fun α => zPart α ∈ s.sel ∧ 1 ≤ hPart α) f).symm.trans (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, s.mem_idxR]
  · refine Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, s.mem_idxA]

theorem mem_A {s : D.Selection} (γ : s.idxA) : (γ : Ix J e e') ∈ orders J e e' 1 48 := (s.mem_idxA.1 γ.2).1
theorem mem_R {s : D.Selection} (γ : s.idxR) : (γ : Ix J e e') ∈ orders J e e' 1 48 := (s.mem_idxR.1 γ.2).1

theorem State.dn_sq_coe {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ) (ht : 0 ≤ t) (I : Finset (Ix J e e')) : Z.dn I ^ 2 = ∑ γ : I, t ^ (Finsupp.degree (γ : Ix J e e') - 1) * Z.del γ ^ 2 := by
  rw [Z.dn_sq ht, wsq, Finset.sum_coe_sort I fun γ => t ^ (Finsupp.degree γ - 1) * Z.del γ ^ 2]

theorem State.ln_sq_coe {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ) (I : Finset (Ix J e e')) : Z.ln I ^ 2 = ∑ γ : I, Z.lam γ ^ 2 := by
  rw [Z.ln_sq, Finset.sum_coe_sort I fun γ => Z.lam γ ^ 2]

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

omit hcs in
theorem schur_index : (∀ γ ∈ s.idxA, γ ∈ orders J e e' 1 48) ∧ (∀ γ ∈ s.idxR, γ ∈ orders J e e' 1 48) ∧ ∀ γ ∈ s.idxR, γ ∉ s.idxA :=
  ⟨fun _ h => (s.mem_idxA.1 h).1, fun _ h => (s.mem_idxR.1 h).1, fun _ h h' => (s.mem_idxA.1 h').2 (s.mem_idxR.1 h).2⟩

/-- the elimination of `δ_R`, with the forms on the index sets -/
theorem schur_raw (Ccut : ℝ) : ∃ c C t₀ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    ∃ (K' : s.idxA → s.idxA → ℝ) (T : s.idxA → s.idxR → ℝ),
      (∀ γ : s.idxA, Z.lam γ = ∑ γ', K' γ γ' * Z.del γ' + ∑ γ', T γ γ' * Z.lam γ') ∧ (∀ γ γ', |T γ γ'| ≤ C) ∧
      (∀ b : s.idxA → ℝ, c * ∑ γ : s.idxA, t ^ (Finsupp.degree (γ : Ix J e e') - 1) * b γ ^ 2 ≤
          ∑ γ, ∑ γ', b γ * K' γ γ' * b γ' ∧
        ∑ γ, ∑ γ', b γ * K' γ γ' * b γ' ≤ C * ∑ γ : s.idxA, t ^ (Finsupp.degree (γ : Ix J e e') - 1) * b γ ^ 2) ∧
      Z.dn (orders J e e' 1 48) ^ 2 ≤ C * (Z.dn s.idxA ^ 2 + (t ^ 47)⁻¹ * Z.ln s.idxR ^ 2) ∧
      ∀ γ : s.idxA, (∑ γ', K' γ γ' * Z.del γ') ^ 2 ≤ C ^ 2 * (t ^ (Finsupp.degree (γ : Ix J e e') - 1) * Z.dn s.idxA ^ 2) := by
  obtain ⟨c, C, t₁, c0, C0, t10, hb⟩ := state_hess s hcs Ccut
  obtain ⟨i1, i2, i3⟩ := schur_index s
  obtain ⟨M, M0, hM⟩ := schur_finset _ _ _ i1 i2 i3 (sum_AR s) (fun γ => Finsupp.degree γ) (fun γ hγ => (mem_orders.1 hγ).1) (fun γ hγ => (mem_orders.1 hγ).2) c0 C
  refine ⟨c, max C M, min t₁ 1, c0, le_max_of_le_left C0, lt_min t10 one_pos, min_le_right _ _, fun t ht ht₁ Λ Z => ?_⟩
  obtain ⟨K, g, qb, hl, -, -⟩ := hb t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ ht₁ Λ Z
  obtain ⟨K', T, h2, h3, h4, h5, h6⟩ := hM t ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).le⟩ K (fun γ hγ γ' hγ' => (g γ hγ γ' hγ').1) (fun γ hγ γ' hγ' => (g γ hγ γ' hγ').2.1) qb
  have t0 := ht.1.le
  refine ⟨K', T, fun γ => ?_, fun γ γ' => (h3 γ γ').trans (le_max_right _ _), fun b => ⟨(h4 b).1, (h4 b).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)⟩, ?_, fun γ => ?_⟩
  · rw [hl _ (i1 _ γ.2), h2 Z.del γ]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun γ' _ => by rw [hl _ (i2 _ γ'.2)])
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg t0 _) (sq_nonneg _)
  · have e : ∑ γ ∈ s.idxR, (∑ γ'' ∈ orders J e e' 1 48, K γ γ'' * Z.del γ'') ^ 2 = Z.ln s.idxR ^ 2 := by
      rw [Z.ln_sq]
      exact Finset.sum_congr rfl fun γ hγ => by rw [hl _ (i2 _ hγ)]
    have h7 := h5 Z.del
    rw [e] at h7
    rw [Z.dn_sq t0, Z.dn_sq t0]
    exact h7.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (wsq_nonneg t0 _ _) (mul_nonneg (inv_nonneg.2 (pow_nonneg t0 _)) (sq_nonneg _))))
  · rw [Z.dn_sq_coe t0]
    exact (h6 _ γ).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ C0 (le_max_left _ _) 2) (mul_nonneg (pow_nonneg t0 _) (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg t0 _) (sq_nonneg _))))

/-- **l. 17849–17876 and 17943–17948, (ng:eq:schur)**: elimination of `δ_R`; `K'` and `T` are matrices with the stated bounds -/
theorem schur (Ccut : ℝ) : ∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    ∃ (K' : s.idxA → s.idxA → ℝ) (T : s.idxA → s.idxR → ℝ),
      (∀ γ : s.idxA, Z.lam γ = ∑ γ', K' γ γ' * Z.del γ' + ∑ γ', T γ γ' * Z.lam γ') ∧ (∀ γ γ', |T γ γ'| ≤ C) ∧
      (∀ b : s.idxA → ℝ, c * ∑ γ : s.idxA, t ^ (Finsupp.degree (γ : Ix J e e') - 1) * b γ ^ 2 ≤
          ∑ γ, ∑ γ', b γ * K' γ γ' * b γ' ∧
        ∑ γ, ∑ γ', b γ * K' γ γ' * b γ' ≤ C * ∑ γ : s.idxA, t ^ (Finsupp.degree (γ : Ix J e e') - 1) * b γ ^ 2) ∧
      Z.dn (orders J e e' 1 48) ^ 2 ≤ C * (Z.dn s.idxA ^ 2 + (t ^ 47)⁻¹ * Z.ln s.idxR ^ 2) := by
  obtain ⟨c, C, t₀, c0, -, t0, -, h⟩ := schur_raw s hcs Ccut
  refine ⟨c, C, t₀, c0, t0, fun t ht ht₁ Λ Z => ?_⟩
  obtain ⟨K', T, h1, h2, h3, h4, -⟩ := h t ht ht₁ Λ Z
  exact ⟨K', T, h1, h2, h3, h4⟩

/-- **l. 17877–17880, (ng:eq:As)** -/
theorem lambda_A1 (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    Z.ln s.idxA1 ≤ C * (t ^ (23 / 2 : ℝ) * Z.dn s.idxA + Z.ln s.idxR) := by
  obtain ⟨_, C, t₀, _, C0, t0, t1, h⟩ := schur_raw s hcs Ccut
  set n : ℝ := (s.idxA1.card : ℝ) with hn
  set m : ℝ := (s.idxR.card : ℝ) with hm
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨√(2 * n * (C ^ 2 * (1 + m))), t₀, t0, fun t ht ht₁ Λ Z => ?_⟩
  obtain ⟨K', T, h1, h2, -, -, h3⟩ := h t ht ht₁ Λ Z
  have p := ht.1.le
  have hR := Z.ln_nonneg s.idxR
  have hW := Z.dn_nonneg s.idxA
  have tp := Real.rpow_nonneg p (23 / 2)
  have row : ∀ γ ∈ s.idxA1, Z.lam γ ^ 2 ≤ 2 * (C ^ 2 * (1 + m)) * ((t ^ (23 / 2 : ℝ) * Z.dn s.idxA) ^ 2 + Z.ln s.idxR ^ 2) := fun γ hγ => by
    have mA := (s.mem_idxA1.1 hγ).1
    have a1 := h1 ⟨γ, mA⟩
    have a2 := h3 ⟨γ, mA⟩
    have a3 := row_bound s.idxR (T ⟨γ, mA⟩) Z.lam (h2 _)
    rw [← Z.ln_sq] at a3
    have a4 : t ^ (Finsupp.degree γ - 1) ≤ t ^ 23 := pow_le_pow_of_le_one p (ht.2.trans_le t1).le (by have := (s.mem_idxA1.1 hγ).2; omega)
    have a5 : (t ^ (23 / 2 : ℝ) * Z.dn s.idxA) ^ 2 = t ^ 23 * Z.dn s.idxA ^ 2 := by rw [mul_pow, rpow_sq p (n := 23) (by norm_num)]
    have a6 := a2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a4 (sq_nonneg (Z.dn s.idxA))) (sq_nonneg C))
    rw [← a5] at a6
    exact (le_of_eq (congrArg (· ^ 2) a1)).trans (row_alg m0 a6 a3)
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, Real.sq_sqrt (by positivity), Z.ln_sq]
  refine (Finset.sum_le_sum row).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have b3 : (t ^ (23 / 2 : ℝ) * Z.dn s.idxA) ^ 2 + Z.ln s.idxR ^ 2 ≤ (t ^ (23 / 2 : ℝ) * Z.dn s.idxA + Z.ln s.idxR) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg tp hW) hR]
  calc _ = 2 * n * (C ^ 2 * (1 + m)) * ((t ^ (23 / 2 : ℝ) * Z.dn s.idxA) ^ 2 + Z.ln s.idxR ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b3 (by positivity)

end SGF.SlowText.Data
