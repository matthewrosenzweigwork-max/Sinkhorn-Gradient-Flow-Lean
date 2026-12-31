module
public import SinkhornGradientFlow.Scales.FiniteCells
public import SinkhornGradientFlow.Scales.EndCells

/-! # Lengths and masses of the ordinary cells against the local scales

Manuscript, lines 12934–12975: with `q(s) = p(τ Y_cl(s))^{1/3}`, the ordinary cell of `s` has length `≍ 1/(n q)` and mass
`≍ q²/n`, the slope of the potential is `O(n q)`, and `n q` is at least of the order of `√log n`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace RankData

/-- the ranks outside `[s_1, s_{n-1}]` -/
theorem end_rank_scales : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, s ≤ S.cut 1 ∨ S.cut (S.n - 1) ≤ s →
    1 + |deriv S.U (S.pos s)| ≤ C * (S.n * S.third s) ∧ S.n * S.third s ≤ C * |deriv S.U (S.pos s)| ∧
    √(Real.log S.n) ≤ C * (S.n * S.third s) ∧ S.n * S.third s ≤ C * √(Real.log S.n) := by
  obtain ⟨C₂, b12, N₂, hN2, hendc⟩ := end_cell_scales
  obtain ⟨C₄, hC₄, N₄, hN4, hend⟩ := end_orders
  have hC20 : 0 < C₂ := by linarith
  have hC40 : 0 < C₄ := by linarith
  -- one end, abstractly
  have key (Q b g : ℝ) (hQ : 0 < Q) (hg : 0 ≤ g) (f1 : C₂⁻¹ * (1 + b) ≤ Q) (f2 : Q ≤ C₂ * (1 + b)) (hb : 1 ≤ b) (g1 : C₄⁻¹ * g ≤ b) (g2 : b ≤ C₄ * g) :
      1 + b ≤ 2 * C₂ * C₄ * Q ∧ Q ≤ 2 * C₂ * C₄ * b ∧ g ≤ 2 * C₂ * C₄ * Q ∧ Q ≤ 2 * C₂ * C₄ * g := by
    rw [inv_mul_le_iff₀ hC20] at f1
    rw [inv_mul_le_iff₀ hC40] at g1
    have h2 : Q ≤ 2 * C₂ * b := by nlinarith
    have hp : 0 < C₂ * Q := by positivity
    have hp' : 0 < C₂ * b := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc _ ≤ C₂ * Q := f1
        _ ≤ (2 * C₄) * (C₂ * Q) := le_mul_of_one_le_left hp.le (by linarith)
        _ = _ := by ring
    · calc _ ≤ 2 * C₂ * b := h2
        _ ≤ C₄ * (2 * C₂ * b) := le_mul_of_one_le_left (by positivity) hC₄
        _ = _ := by ring
    · calc g ≤ C₄ * b := g1
        _ ≤ C₄ * (C₂ * Q) := by gcongr; linarith
        _ ≤ 2 * (C₄ * (C₂ * Q)) := le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring
    · calc _ ≤ 2 * C₂ * b := h2
        _ ≤ 2 * C₂ * (C₄ * g) := by gcongr
        _ = _ := by ring
  refine ⟨2 * C₂ * C₄, one_le_mul_of_one_le_of_one_le (by linarith) hC₄, max N₂ N₄, hN2.trans (le_max_left _ _), fun S hS hn s hs => ?_⟩
  have h := hS.target
  have h3 := hS.three_le
  have hzo := hS.coordinate.cuts
  have n0 := hS.n_pos
  obtain ⟨f1, f2⟩ := hendc S hS ((le_max_left _ _).trans hn)
  have hn4 : N₄ ≤ S.n := (le_max_right _ _).trans hn
  have p1 : S.pos 1 = S.x (S.n - 1) := hS.pos_high (hS.cut_lt_one (by omega)).le
  have p0 : S.pos 0 = S.x 1 := hS.pos_low (hS.cut_pos one_pos (by omega)).le
  have hg := Real.sqrt_nonneg (Real.log S.n)
  rcases hs with hs | hs
  · obtain ⟨g3, g4, -⟩ := hend _ _ h _ hn4 _ hzo _ _ (Or.inr ⟨rfl, rfl⟩)
    change _ ≤ |deriv S.U (S.x 1)| at g3
    change |deriv S.U (S.x 1)| ≤ _ at g4
    have a0 : |deriv S.U (S.x 1)| = -deriv S.U (S.x 1) := abs_of_neg (by linarith [f2.2.2.1])
    have t0e : S.third s = S.third 0 := by rw [third, third, hS.pos_low hs, p0]
    rw [t0e, hS.pos_low hs, a0]
    rw [a0] at g3 g4
    have := hS.third_pos 0
    exact key _ _ _ (by positivity) hg f2.1 f2.2.1 f2.2.2.1 g3 g4
  · obtain ⟨g1, g2, -⟩ := hend _ _ h _ hn4 _ hzo _ _ (Or.inl ⟨rfl, rfl⟩)
    change _ ≤ |deriv S.U (S.x (S.n - 1))| at g1
    change |deriv S.U (S.x (S.n - 1))| ≤ _ at g2
    have a1 : |deriv S.U (S.x (S.n - 1))| = deriv S.U (S.x (S.n - 1)) := abs_of_pos (by linarith [f1.2.2.1])
    have t1e : S.third s = S.third 1 := by rw [third, third, hS.pos_high hs, p1]
    rw [t1e, hS.pos_high hs, a1]
    rw [a1] at g1 g2
    have := hS.third_pos 1
    exact key _ _ _ (by positivity) hg f1.1 f1.2.1 f1.2.2.1 g1 g2

/-- the conclusions of `exists_cellScales`, collected for one set of data and one constant -/
structure CellScales (S : RankData) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  first : S.x 1 ≤ mode S.U - 4
  last : mode S.U + 4 ≤ S.x (S.n - 1)
  short : ShortCells S.U S.n S.z
  length : ∀ j, 0 < j → j + 1 < S.n → ∀ s ∈ Icc (S.cut j) (S.cut (j + 1)),
    C⁻¹ ≤ S.n * S.third s * (S.x (j + 1) - S.x j) ∧ S.n * S.third s * (S.x (j + 1) - S.x j) ≤ C
  mass : ∀ j < S.n, ∀ s ∈ Icc (S.cut j) (S.cut (j + 1)), C⁻¹ * S.mu s ≤ S.cut (j + 1) - S.cut j ∧ S.cut (j + 1) - S.cut j ≤ C * S.mu s
  same : ∀ j < S.n, ∀ s ∈ Icc (S.cut j) (S.cut (j + 1)), ∀ t ∈ Icc (S.cut j) (S.cut (j + 1)), S.third s ≤ C * S.third t
  slope : ∀ s, 1 + |deriv S.U (S.pos s)| ≤ C * (S.n * S.third s)
  slope_ends : ∀ s, s ≤ S.cut 1 ∨ S.cut (S.n - 1) ≤ s → S.n * S.third s ≤ C * |deriv S.U (S.pos s)|
  low : ∀ s, √(Real.log S.n) ≤ C * (S.n * S.third s)
  ends : ∀ s, s ≤ S.cut 1 ∨ S.cut (S.n - 1) ≤ s → S.n * S.third s ≤ C * √(Real.log S.n)

theorem exists_cellScales : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ S : RankData, S.Valid → N₀ ≤ S.n → S.CellScales C := by
  obtain ⟨C₁, b11, N₁, hN1, hfin⟩ := finite_cell_scales
  obtain ⟨C₂, b12, N₂, hN2, hendc⟩ := end_cell_scales
  obtain ⟨C₃, b13, N₃, hN3, hendr⟩ := end_rank_scales
  set C := 50 * C₁ + C₂ + C₃ with hC
  refine ⟨C, by linarith, max N₁ (max N₂ N₃), hN1.trans (le_max_left _ _), fun S hS hn => ?_⟩
  have h := hS.target
  have h3 := hS.three_le
  obtain ⟨o1, o2, hs, same, len⟩ := hfin S hS ((le_max_left _ _).trans hn)
  obtain ⟨⟨-, -, -, f1, f1'⟩, -, -, -, f2, f2'⟩ := hendc S hS ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hr := hendr S hS ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have n0 := hS.n_pos
  have cp : 0 < C := by linarith
  have p1 : S.pos 1 = S.x (S.n - 1) := hS.pos_high (hS.cut_lt_one (by omega)).le
  have p0 : S.pos 0 = S.x 1 := hS.pos_low (hS.cut_pos one_pos (by omega)).le
  have hq (s : ℝ) : 0 < S.n * S.third s := mul_pos n0 (hS.third_pos s)
  refine ⟨by linarith, o1, o2, hs, fun j h0 hj s hs' => ?_, fun j hj s hs' => ?_, fun j hj s hs' t ht' => ?_, fun s => ?_, fun s hs' => ?_, fun s => ?_, fun s hs' => ?_⟩
  · obtain ⟨⟨k1, k2⟩, -⟩ := len j h0 hj s hs'
    exact ⟨le_trans (by gcongr; linarith) k1, k2.trans (by linarith)⟩
  · have hm := hS.mu_pos s
    have key (X K : ℝ) (hK : 1 ≤ K) (hKC : K ≤ C) (k1 : K⁻¹ * S.mu s ≤ X) (k2 : X ≤ K * S.mu s) : C⁻¹ * S.mu s ≤ X ∧ X ≤ C * S.mu s :=
      ⟨le_trans (by gcongr) k1, k2.trans (by gcongr)⟩
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · have e : S.mu s = S.mu 0 := by rw [hS.mu_eq, hS.mu_eq, third, third, hS.pos_low hs'.2, p0]
      rw [← e] at f2 f2'
      rw [hS.cut_zero, zero_add, sub_zero]
      exact key _ C₂ b12 (by linarith) f2 f2'
    rcases Nat.lt_or_ge (j + 1) S.n with h1 | h1
    · obtain ⟨-, k1, k2⟩ := len j h0 h1 s hs'
      exact key _ C₁ b11 (by linarith) k1 k2
    · have e : j = S.n - 1 := by omega
      subst e
      have e : S.mu s = S.mu 1 := by rw [hS.mu_eq, hS.mu_eq, third, third, hS.pos_high hs'.1, p1]
      rw [← e] at f1 f1'
      rw [show S.n - 1 + 1 = S.n by omega, hS.cut_n]
      exact key _ C₂ b12 (by linarith) f1 f1'
  · refine (same j hj s hs' t ht').trans ?_
    have := hS.third_pos t
    gcongr; linarith
  · rw [← hS.pos_clip s, ← hS.third_clip s]
    have hcm := hS.clip_mem_Ioo s
    set t := S.clip s
    obtain ⟨j, hj, hjt⟩ := hS.exists_cell ⟨hcm.1.le, hcm.2.le⟩
    have hqt := hq t
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · refine (hr t (Or.inl hjt.2)).1.trans ?_
      gcongr; linarith
    rcases Nat.lt_or_ge (j + 1) S.n with h1 | h1
    · obtain ⟨⟨k1, -⟩, -⟩ := len j h0 h1 t hjt
      obtain ⟨c1, c2, c3⟩ := hs j h0 h1
      have k3 := c3 _ (hS.pos_mem_cell h0 h1 hjt)
      have hd : 0 < S.x (j + 1) - S.x j := sub_pos.2 c1
      rw [inv_le_iff_one_le_mul₀ (by positivity)] at k1
      calc 1 + |deriv S.U (S.pos t)| = (1 + |deriv S.U (S.pos t)|) * 1 := by ring
        _ ≤ (1 + |deriv S.U (S.pos t)|) * (S.n * S.third t * (S.x (j + 1) - S.x j) * C₁) := by gcongr
        _ = (1 + |deriv S.U (S.pos t)|) * (S.x (j + 1) - S.x j) * (S.n * S.third t * C₁) := by ring
        _ ≤ 50 * (S.n * S.third t * C₁) := by gcongr
        _ = 50 * C₁ * (S.n * S.third t) := by ring
        _ ≤ _ := by gcongr; linarith
    · have e : j = S.n - 1 := by omega
      subst e
      refine (hr t (Or.inr hjt.1)).1.trans ?_
      gcongr; linarith
  · refine (hr s hs').2.1.trans ?_
    gcongr; linarith
  · -- the density between the exterior cuts is at least the smaller of the end values
    have hp := hS.pos_mem s
    have dmono (y y' : ℝ) (hU : S.U y ≤ S.U y') : lineDensity S.U y' ^ (1 / 3 : ℝ) ≤ lineDensity S.U y ^ (1 / 3 : ℝ) := by
      refine Real.rpow_le_rpow (h.density_pos _).le ?_ (by norm_num)
      rw [h.density_eq y y']
      exact mul_le_of_le_one_right (h.density_pos _).le (Real.exp_le_one_iff.2 (by linarith))
    have fin (t : ℝ) (ht : t ≤ S.cut 1 ∨ S.cut (S.n - 1) ≤ t) (hts : S.third t ≤ S.third s) : √(Real.log S.n) ≤ C * (S.n * S.third s) := by
      refine (hr t ht).2.2.1.trans ?_
      have := hq t
      gcongr; linarith
    rcases le_total (mode S.U) (S.pos s) with hm | hm
    · refine fin 1 (Or.inr (hS.cut_lt_one (by omega)).le) ?_
      rw [third, third, p1]
      refine dmono _ _ ?_
      have := h.taylor (S.pos s) (S.x (S.n - 1))
      linarith [mul_nonneg (h.deriv_nonneg hm) (sub_nonneg.2 hp.2), sq_nonneg (S.x (S.n - 1) - S.pos s)]
    · refine fin 0 (Or.inl (hS.cut_pos one_pos (by omega)).le) ?_
      rw [third, third, p0]
      refine dmono _ _ ?_
      have := h.taylor (S.pos s) (S.x 1)
      have hneg : deriv S.U (S.pos s) ≤ 0 := by have := h.deriv_mono hm; rwa [h.deriv_mode] at this
      linarith [mul_nonneg (neg_nonneg.2 hneg) (sub_nonneg.2 hp.1), sq_nonneg (S.x 1 - S.pos s)]
  · refine (hr s hs').2.2.2.trans ?_
    gcongr; linarith

end RankData
end SGF
