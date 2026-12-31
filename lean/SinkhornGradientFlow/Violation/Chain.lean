module
public import SinkhornGradientFlow.Violation.Setting
public import SinkhornGradientFlow.Violation.Backward
public import SinkhornGradientFlow.Violation.Moving

/-! # The chain of intervals

Manuscript, Appendix B, lines 14180–14199 and 14343–14349, (sc:nearunit): a violation gives the intervals `I_j` and the ranks `(u_j, v_j)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- (sc:approxC) in both cases -/
theorem Data.close {S : RankData} {a₀ C₀ h : ℝ} {Γ q₀ ν : PTwo ℝ} (hd : Data S a₀ C₀ Γ q₀ ν h) (j : ℕ) : S.CloseCross a₀ C₀ (orbit ν q₀ h j) ν := by
  rcases hd.laws with ⟨-, rfl⟩ | ⟨-, h, -⟩
  · exact .inl rfl
  · exact h j

/-- the two cases of a violation: `v - F(u)` is a high negative power of `L` -/
theorem violation_end : ∀ᶠ S in big, ∀ (R₀ bₑ κ₀ : ℝ) (P₂ H₁ : ℕ) (μ' : Measure ℝ) (u v a b : ℝ), 43200 < H₁ → H₁ + 100 < P₂ → Violation S R₀ bₑ κ₀ P₂ H₁ μ' u v a b →
    |v - S.F u| ≤ (S.L u)⁻¹ ^ 300 / 2 * S.mu u := by
  have c1 := one_le_cellConst
  filter_upwards [big_cells, eventually_L (eventually_ge_atTop (8 * cellConst))] with S hS hL R₀ bₑ κ₀ P₂ H₁ μ' u v a b hH hP hv
  obtain ⟨hS, hc⟩ := hS
  have n3 := hS.three_le
  obtain ⟨hab, -, -, hv⟩ := hv
  have m0 := hS.mu_pos u
  have l0 := hS.L_pos u
  have big := hL u
  have L1 : 1 ≤ S.L u := by linarith
  have zp (N : ℕ) (hN : 301 ≤ N) : S.L u ^ (-(N : ℤ)) ≤ (S.L u)⁻¹ ^ 300 * (S.L u)⁻¹ := by
    rw [← pow_succ, zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ L1) hN
  have fin : 4 * cellConst * (S.L u)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ l0]; linarith
  have p0 : 0 < (S.L u)⁻¹ ^ 300 := by positivity
  have fin' : 4 * cellConst * ((S.L u)⁻¹ ^ 300 * (S.L u)⁻¹) * S.mu u ≤ (S.L u)⁻¹ ^ 300 / 2 * S.mu u := by
    gcongr
    calc _ = (4 * cellConst * (S.L u)⁻¹) * (S.L u)⁻¹ ^ 300 := by ring
      _ ≤ 1 / 2 * (S.L u)⁻¹ ^ 300 := by gcongr
      _ = _ := by ring
  refine le_trans ?_ fin'
  rcases hv with ⟨-, -, -, w1, w2⟩ | ⟨w0, w1, -, -⟩
  · have : 0 ≤ S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a) := mul_nonneg (by positivity) (by linarith)
    rw [abs_of_pos (by linarith)]
    have e : (1 - (P₂ : ℤ)) = -((P₂ - 1 : ℕ) : ℤ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e] at w2
    have q1 := zp (P₂ - 1) (by omega)
    have q2 : (0 : ℝ) < S.L u ^ (-((P₂ - 1 : ℕ) : ℤ)) := by positivity
    calc _ ≤ _ := w2
      _ ≤ 4 * cellConst * S.mu u * ((S.L u)⁻¹ ^ 300 * (S.L u)⁻¹) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) m0.le) q1 q2.le (by positivity)
      _ = _ := by ring
  · have cl := hS.cut_lt_one (show S.n - 1 < S.n by omega)
    have F1 : S.F u = 1 := hS.F_eq_one w0.ge (by linarith)
    have e1 := (hS.scales_last (u := u) w0.ge).2
    rw [w1, F1, ← e1]
    have k := (hc.mass (S.n - 1) (by omega) u ⟨w0.ge, by rw [w0]; exact hS.cut_mono (by omega) (by omega)⟩).2
    rw [show S.n - 1 + 1 = S.n by omega, hS.cut_n, ← w0] at k
    have k0 : 0 ≤ 1 - u := by linarith
    rw [show 1 - 4 * ((1 - u) * S.L u ^ (-(H₁ : ℤ))) - 1 = -(4 * ((1 - u) * S.L u ^ (-(H₁ : ℤ)))) by ring, abs_neg, abs_of_nonneg (by positivity)]
    calc _ ≤ 4 * ((cellConst * S.mu u) * ((S.L u)⁻¹ ^ 300 * (S.L u)⁻¹)) := by gcongr; exact zp _ (by omega)
      _ = _ := by ring

/-- **l. 14343–14349, (sc:nearunit), with l. 14180–14199**: a violation at time `k+1` after admissible laws gives a chain, with `m = μ(u)`, `L = L(u)`, `c_* = A(u)`,
`s_* = (u+v)/2`, and the increasing branch at each step. The exponents are those of l. 13387 with `D = 8`, `β = 1/4` -/
theorem chain : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ c C A c₀ ρ₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ A ∧ 0 < c₀ ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ →
    ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ → ∀ bₑ κ₀ a₀ C₀ : ℝ, 0 < bₑ → bₑ ≤ 2 → 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h →
      ∀ k : ℕ, (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → ∀ u v a b : ℝ, Violation S R₀ bₑ κ₀ P₂ H₁ (orbit ν q₀ h (k + 1)).meas u v a b →
        ∃ uj vj aj bj xj : ℕ → ℝ, uj (k + 1) = u ∧ vj (k + 1) = v ∧ aj (k + 1) = a ∧ bj (k + 1) = b ∧
          Chain S A c₀ (orbit ν q₀ h) ν h k (backSteps S u) (S.mu u) (S.L u) (S.A u) ((u + v) / 2) uj vj aj bj ∧
          ∀ j ≤ k, k ≤ j + backSteps S u →
            Branch S α c C R₀ (orbit ν q₀ h j) ν h u (uj (j + 1)) (vj (j + 1)) (aj (j + 1)) (bj (j + 1)) (xj j) (aj j) (bj j) := by
  obtain ⟨α₀, hα₀, H⟩ := backward
  obtain ⟨c₁, C₁, W, ρ₂, hc₁, hC₁, hW, hρ₂, hρ₂1, Hv⟩ := violation_bounds
  obtain ⟨B, κ, hB, hκ, Hm⟩ := moving_changes
  refine ⟨α₀, hα₀, fun α hα hα' => ?_⟩
  obtain ⟨c, C, ρ₁, hc, hC, hρ₁, hρ₁1, H⟩ := H α hα hα'
  have C0 : 0 < C := by linarith
  have B0 : 0 < B := by linarith
  set A := 4 * B + 2 * C + W with hA
  refine ⟨c, C, A, c, min ρ₁ ρ₂, hc, hC, by linarith, hc, by positivity, (min_le_left _ _).trans hρ₁1, fun R₀ hR₀ hR P₂ H₁ hH hP bₑ κ₀ a₀ C₀ hb0 hb2 ha => ?_⟩
  filter_upwards [big_valid, H R₀ hR₀ (hR.trans (min_le_left _ _)) P₂ H₁ (by omega) (by omega) bₑ κ₀ a₀ C₀ hb0 hb2 ha,
    Hv R₀ hR₀ (hR.trans (min_le_right _ _)) P₂ H₁ (by omega) (by omega) bₑ κ₀ a₀ C₀ hb0 hb2 ha, violation_end, Hm,
    eventually_L (eventually_ge_atTop (2 + κ⁻¹ + 4 * B)), eventually_L (eventually_pow_exp 300 hc (by positivity : 0 < 1 / 2 / C))]
    with S hS H Hv He Hm hL hE Γ q₀ ν h hd k hQ u v a b hv
  have hh := hd.step
  obtain ⟨⟨hu0, hucut⟩, -, w1, -⟩ := Hv (orbit ν q₀ h k) ν (hQ k le_rfl) (hd.close k) h hh u v a b hv
  have he := He R₀ bₑ κ₀ P₂ H₁ _ u v a b hH hP hv
  obtain ⟨uj, vj, aj, bj, xj, e1, e2, e3, e4, hj⟩ := H q₀ ν h k hh (fun j hj => ⟨hQ j hj, hd.close j⟩) u v a b hv
  obtain ⟨hab, hvu, hvb, -⟩ := hv
  have big := hL u
  have hE := hE u
  have m0 := hS.mu_pos u
  have l0 := hS.L_pos u
  have Hm := Hm u ⟨hu0, hucut⟩
  have hJ : (1 / 2 : ℝ) ^ backSteps S u ≤ S.L u ^ (-10 : ℤ) ∧ (backSteps S u : ℝ) ≤ 20 * Real.logb 2 (S.L u) := by
    have ik : 0 < κ⁻¹ := by positivity
    have L2 : 2 ≤ S.L u := by linarith
    have g1 : 1 ≤ Real.logb 2 (S.L u) := by rw [Real.le_logb_iff_rpow_le (by norm_num) l0]; simpa using L2
    constructor
    · have k1 : 10 * Real.logb 2 (S.L u) ≤ (backSteps S u : ℝ) := Nat.le_ceil _
      have k2 : S.L u ^ 10 ≤ 2 ^ backSteps S u := by
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) k1
        rw [Real.rpow_natCast, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) l0] at this
        exact_mod_cast this
      rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div, inv_pow]
      exact inv_anti₀ (by positivity) k2
    · have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * Real.logb 2 (S.L u))
      rw [backSteps]; linarith
  set J := backSteps S u
  set L := S.L u
  set m := S.mu u
  have ik : 0 < κ⁻¹ := by positivity
  have L1 : 1 ≤ L := by linarith
  have iL : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  set δ := L⁻¹ ^ 300 with hδ
  have δ0 : 0 < δ := by positivity
  have δL : δ ≤ L⁻¹ := pow_le_of_le_one (by positivity) iL (by norm_num)
  have δκ : δ ≤ κ := δL.trans (inv_le_of_inv_le₀ hκ (by linarith))
  have δB : δ ≤ (4 * B)⁻¹ := δL.trans (inv_anti₀ (by positivity) (by linarith))
  -- all ranks are within `δ m / 2` of the first ones
  have E : C * m * Real.exp (-(c * L ^ 2)) ≤ δ / 2 * m := by
    rw [le_div_iff₀ C0] at hE
    have k : C * Real.exp (-(c * L ^ 2)) ≤ δ / 2 := by
      rw [hδ, inv_pow, div_eq_mul_inv, ← one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc _ = C * Real.exp (-(c * L ^ 2)) * m := by ring
      _ ≤ _ := by gcongr
  have E0 : 0 ≤ C * m * Real.exp (-(c * L ^ 2)) := by positivity
  have all : ∀ j ≤ k + 1, k ≤ j + J → |uj j - u| + |vj j - v| ≤ C * m * Real.exp (-(c * L ^ 2)) := fun j h1 h2 => by
    rcases Nat.lt_or_ge k j with h3 | h3
    · obtain rfl : j = k + 1 := by omega
      rw [e1, e2]; simpa using E0
    · exact (hj j h3 h2).2.2.2.2.2.1
  have mem : ∀ j ≤ k + 1, k ≤ j + J → 0 ≤ uj j ∧ vj j ≤ 1 := fun j h1 h2 => by
    rcases Nat.lt_or_ge k j with h3 | h3
    · obtain rfl : j = k + 1 := by omega
      rw [e1, e2]; exact ⟨hu0, hvb.trans measureReal_le_one⟩
    · obtain ⟨-, -, -, -, -, -, i1, i2, -⟩ := hj j h3 h2
      exact ⟨measureReal_nonneg.trans i1, i2.trans measureReal_le_one⟩
  have all' : ∀ j ≤ k + 1, k ≤ j + J → |uj j - u| ≤ δ * m ∧ |vj j - S.F u| ≤ δ * m := fun j h1 h2 => by
    have k1 := all j h1 h2
    have a1 := abs_nonneg (uj j - u)
    have a2 := abs_nonneg (vj j - v)
    have a3 := abs_sub_le (vj j) v (S.F u)
    have : 0 < δ * m := by positivity
    constructor <;> linarith
  have moved : ∀ j ≤ k + 1, k ≤ j + J → _ := fun j h1 h2 =>
    Hm δ δ0 δκ (uj j) (vj j) (mem j h1 h2).1 (mem j h1 h2).2 (all' j h1 h2).1 (all' j h1 h2).2
  have A0 : 0 < A := by positivity
  have BA : B ≤ A := by linarith
  have iBA : A⁻¹ ≤ B⁻¹ := inv_anti₀ B0 BA
  refine ⟨uj, vj, aj, bj, xj, e1, e2, e3, e4, ⟨hJ, mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun j h1 h2 => (hj j h1 h2).1⟩
  · intro j h1 h2 t ht
    obtain ⟨a1, a2, a3, a4⟩ := (moved j h1 h2).1 t ht
    exact ⟨le_trans (by gcongr) a1, a2.trans (by gcongr), le_trans (by gcongr) a3, a4.trans (by gcongr)⟩
  · intro j h1 h2
    have r : δ ^ (1 / 4 : ℝ) = L⁻¹ ^ 75 := by
      rw [hδ, show 300 = 75 * 4 by norm_num, pow_mul, one_div]
      exact_mod_cast Real.pow_rpow_inv_natCast (by positivity : 0 ≤ L⁻¹ ^ 75) (by norm_num : (4 : ℕ) ≠ 0)
    refine (moved j h1 h2).2.1.trans ?_
    rw [r]
    have r2 : L ^ 8 * L⁻¹ ^ 75 ≤ L ^ (-60 : ℤ) := by
      have : L ^ 8 * L⁻¹ ^ 75 = L⁻¹ ^ 67 := by field_simp
      rw [this, show (-60 : ℤ) = -((60 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) iL (by norm_num)
    calc _ = B * m * (L ^ 8 * L⁻¹ ^ 75) := by ring
      _ ≤ _ := by gcongr
  · intro j h1 h2
    have r : √δ = L⁻¹ ^ 150 := by
      rw [hδ, show 300 = 150 * 2 by norm_num, pow_mul]; exact Real.sqrt_sq (by positivity)
    refine (moved j h1 h2).2.2.1.trans ?_
    rw [r]
    have r2 : L⁻¹ ^ 150 * L ≤ L ^ (-20 : ℤ) := by
      have : L⁻¹ ^ 150 * L = L⁻¹ ^ 149 := by field_simp
      rw [this, show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) iL (by norm_num)
    calc _ = B * (L⁻¹ ^ 150 * L) := by ring
      _ ≤ _ := by gcongr
  · intro i h1 h2 j h3 h4
    have a1 := all i h1 h2
    have a2 := all j h3 h4
    have b1 := abs_sub_le (uj i) u (uj j)
    have b2 := abs_sub_le (vj i) v (vj j)
    rw [abs_sub_comm u] at b1
    rw [abs_sub_comm v] at b2
    have : 2 * C * m * Real.exp (-(c * L ^ 2)) ≤ A * m * Real.exp (-(c * L ^ 2)) := by gcongr; linarith
    linarith
  · intro j h1 h2
    have a1 := all j h1 h2
    have g := (moved (k + 1) le_rfl (by omega)).2.2.2
    rw [e1, e2] at g
    have b1 := abs_nonneg (uj j - u)
    have b2 := abs_nonneg (vj j - v)
    have b3 := abs_le.1 (by linarith : |uj j - u| ≤ δ / 2 * m)
    have b4 := abs_le.1 (by linarith : |vj j - v| ≤ δ / 2 * m)
    have x1 : δ / 2 * m ≤ B⁻¹ * m / 4 := by
      have := mul_le_mul_of_nonneg_right δB m0.le
      rw [mul_inv] at this
      have : 0 < B⁻¹ * m := by positivity
      linarith
    have x2 : A⁻¹ * m ≤ B⁻¹ * m / 4 := by
      have := mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by linarith) : A⁻¹ ≤ (4 * B)⁻¹) m0.le
      rw [mul_inv] at this
      linarith
    constructor <;> linarith
  · intro j h1 h2
    rcases Nat.lt_or_ge k j with h3 | h3
    · obtain rfl : j = k + 1 := by omega
      rw [e3, e4]; exact hab
    · exact (hj j h3 h2).1.le
  · intro j h1 h2
    rcases Nat.lt_or_ge k j with h3 | h3
    · obtain rfl : j = k + 1 := by omega
      rw [e1, e2, e3, e4]; exact ⟨hvu, hvb⟩
    · obtain ⟨-, -, -, -, -, -, i1, i2, -⟩ := hj j h3 h2
      exact ⟨i1, i2⟩
  · exact fun j h1 h2 => (hj j h1 h2).2.2.1
  · exact fun j h1 h2 => (hj j h1 h2).2.2.2.2.1.trans (by gcongr; linarith)
  · rw [e3, e4]; exact w1.trans (by gcongr; linarith)

end RankData
end SGF
