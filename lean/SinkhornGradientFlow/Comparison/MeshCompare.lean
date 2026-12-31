module
public import SinkhornGradientFlow.Comparison.MeshLower
public import SinkhornGradientFlow.Comparison.StepCompare
public import SinkhornGradientFlow.Comparison.Truncation
import Mathlib.Tactic

/-! # The comparison of determinant ratios along the mesh

Appendix A.2 of the manuscript, `sc:bridgecompare`, for the mesh kernels and the insertion of one pair. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace SGF
variable {n : ℕ}

/-- the radius of the truncation -/
@[expose] noncomputable def truncRadius (C κ : ℝ) (N : ℕ) (L : ℝ) : ℝ :=
  2 * (L + 1) + 4 * √((C + κ + 6) * logSize N L)

variable {C κ δ : ℝ} {t : ℕ → ℝ} (ht : IsMesh t) {d : ℕ → ℝ → ℝ} (hd : IsMeshPotential C t d) (hC : 1 ≤ C) (hδ : 0 ≤ δ)
  (hκ0 : 0 ≤ κ) (hκ : 3 * C * (3 + Real.log (27 + 4 * C + 4 * κ)) ≤ κ)
  {N : ℕ} (hn : n + 1 ≤ N) {L : ℝ} (hL : 2 ≤ L) {m : ℕ} (hm : m * δ ≤ 1)
  (hsum : ∑ j ∈ Finset.range m, δ * min (momentMax C κ N L) (1 / t j) ≤ 3 * (1 + Real.log (momentMax C κ N L)))
  (hsmall : δ * (C * N * momentMax C κ N L) ≤ 1)
  {V : ℕ → ℝ} (hV0 : ∀ j, 0 ≤ V j)
  (hV : ∀ j < m, eVariationOn (d j) (Icc (-truncRadius C κ N L) (truncRadius C κ N L)) ≤ ENNReal.ofReal (V j))
  (hVsum : ∑ j ∈ Finset.range m, δ * V j ≤ 3 * (C * truncRadius C κ N L))
  {X Y : Fin n → ℝ} {X' Y' : Fin (n + 1) → ℝ} (sX : StrictMono X) (sY : StrictMono Y)
  (sX' : StrictMono X') (sY' : StrictMono Y') (hX : ∀ i : Fin n, X' i.castSucc ≤ X i)
  (hY : ∀ i : Fin n, Y' i.castSucc ≤ Y i) (hX2 : ∀ i : Fin n, X i ≤ X' i.succ) (hY2 : ∀ i : Fin n, Y i ≤ Y' i.succ)
  (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) (bX' : ∀ i, |X' i| ≤ L) (bY' : ∀ i, |Y' i| ≤ L)
include ht hd hC hδ hκ0 hκ hn hL hm hsum hsmall hV0 hV hVsum sX sY sX' sY' hX hY hX2 hY2 bX bY bX' bY'

/-- **the comparison along the mesh** -/
theorem abs_meshLog_compare_le :
    |(meshLog t (expWeight δ d) m X' Y' - meshLog t (expWeight δ d) 0 X' Y') -
      (meshLog t (expWeight δ d) m X Y - meshLog t (expWeight δ d) 0 X Y)| ≤ 513 * C + 9 * (C * truncRadius C κ N L) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hq := logSize_nonneg N hL
  have hw := hd.isMeshWeight hδ
  have hA1 := one_le_momentMax hC0 hκ0 N hL
  set K := (C + κ + 6) * logSize N L with hK
  have hK0 : 0 ≤ K := by positivity
  set R := truncRadius C κ N L with hR
  have hR1 : 2 * (L + 1) ≤ R := by rw [hR, truncRadius]; linarith [Real.sqrt_nonneg K]
  have hR2 : 16 * K ≤ R ^ 2 := by
    have h1 : 4 * √K ≤ R := by rw [hR, truncRadius, ← hK]; linarith
    calc 16 * K = (4 * √K) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK0]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
  have hR0 : 0 ≤ R := by linarith
  have hSK {S : ℝ} (h : S ≤ κ * logSize N L) : tailExp C N L S ≤ K := by
    have := mul_le_mul_of_nonneg_left (natCast_le_logSize N hL) hC0
    rw [tailExp, hK]; linarith
  -- the change at one step
  have hstep (j : ℕ) (hj : j < m) :
      |Real.log (∫ Z, ∏ i, expWeight δ d j (Z i) ∂stepLaw t (expWeight δ d) j X' Y') -
        Real.log (∫ Z, ∏ i, expWeight δ d j (Z i) ∂stepLaw t (expWeight δ d) j X Y)| ≤ 513 * C * δ + 3 * (δ * V j) := by
    have hjδ : j * δ ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hδ).trans hm
    have s1 := meshLog_loss_le ht hd hC hδ hκ0 hκ ((Nat.le_succ n).trans hn) hL sX sY bX bY hm hsum hj.le
    have s2 := meshLog_loss_le ht hd hC hδ hκ0 hκ hn hL sX' sY' bX' bY' hm hsum hj.le
    have t1 := abs_log_trunc_le ht hd hC0 hδ ((Nat.le_succ n).trans hn) hL sX sY bX bY hjδ hA1
      (momentBound_le hC0 N hL s1) (hSK s1) hR1 hR2 hsmall
    have t2 := abs_log_trunc_le ht hd hC0 hδ hn hL sX' sY' bX' bY' hjδ hA1
      (momentBound_le hC0 N hL s2) (hSK s2) hR1 hR2 hsmall
    obtain ⟨p, q, hp, hq, hp0, hpV, hq0, hqV, hdec, hbase⟩ := exists_monotone_decomp hR0 (hV j hj) (hV0 j)
    have e (z : ℝ) : δ * d j (clampTo R z) = δ * d j (-R) + δ * p z - δ * q z := by rw [hdec]; ring
    have hcont : Continuous fun z => δ * d j (-R) + δ * p z - δ * q z := by
      have h1 : Continuous fun z => δ * d j (clampTo R z) := ((hd.continuous j).comp (continuous_clampTo R)).const_mul δ
      exact h1.congr e
    have t3 := abs_log_integral_sub_le ht hw j sX sY sX' sY' hX hY hX2 hY2 (hp.const_mul hδ) (hq.const_mul hδ)
      (V := δ * (2 * V j)) (c := δ * d j (-R)) (fun z => mul_nonneg hδ (hp0 z)) (fun z => mul_le_mul_of_nonneg_left (hpV z) hδ)
      (fun z => mul_nonneg hδ (hq0 z)) (fun z => mul_le_mul_of_nonneg_left (hqV z) hδ) hcont
    simp only [← e] at t3
    have h0 : |d j 0| ≤ C := abs_le.2 ⟨by simpa using hd.ge_sq j 0, hd.le j 0⟩
    have h1 : |δ * d j (-R)| ≤ δ * (C + V j) := by
      rw [abs_mul, abs_of_nonneg hδ]; exact mul_le_mul_of_nonneg_left (hbase.trans (by linarith)) hδ
    rw [abs_le] at t1 t2 t3 ⊢
    constructor <;> nlinarith
  have hind : ∀ k ≤ m, |(meshLog t (expWeight δ d) k X' Y' - meshLog t (expWeight δ d) 0 X' Y') -
      (meshLog t (expWeight δ d) k X Y - meshLog t (expWeight δ d) 0 X Y)| ≤
        ∑ j ∈ Finset.range k, (513 * C * δ + 3 * (δ * V j)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih ((Nat.le_succ k).trans hk)
      have h2 := hstep k hk
      rw [Finset.sum_range_succ, meshLog_succ ht hw k sX' sY', meshLog_succ ht hw k sX sY]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
  refine (hind m le_rfl).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have : (m : ℝ) * (513 * C * δ) ≤ 513 * C := by
    calc _ = 513 * C * (m * δ) := by ring
      _ ≤ 513 * C * 1 := by gcongr
      _ = _ := by ring
  linarith

end SGF
