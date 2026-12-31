module
public import SinkhornGradientFlow.Violation.Setting
public import SinkhornGradientFlow.Violation.First
public import SinkhornGradientFlow.Violation.TinyWidth
public import SinkhornGradientFlow.Violation.Moving

/-! # The chain of intervals: reflection, positions and buffer

Manuscript, Appendix B, lines 14331–14361, (sc:buffer) with its form for an ordinary violation, and lines 14664–14691 for the reflection. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

theorem orbit_succ (ν q₀ : PTwo ℝ) (h : ℝ) (j : ℕ) : orbit ν q₀ h (j + 1) = step unitCoeff ν h (orbit ν q₀ h j) := rfl

theorem orbit_neg (ν q₀ : PTwo ℝ) (h : ℝ) : ∀ j, orbit (negLaw ν) (negLaw q₀) h j = negLaw (orbit ν q₀ h j)
  | 0 => rfl
  | j + 1 => by rw [orbit_succ, orbit_succ, orbit_neg ν q₀ h j, step_neg]

section
variable {S : RankData} {A c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ}

/-- the signs of `m`, and `u_j < v_j` -/
theorem Chain.pos (hS : S.Valid) (hc : Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj) {j : ℕ} (h1 : j ≤ k + 1) (h2 : k ≤ j + J) : 0 < A⁻¹ * m ∧ uj j < vj j := by
  have m0 := (hS.mu_pos (uj j)).trans_le (hc.scales j h1 h2 _ (.inl rfl)).2.1
  have A0 : A ≠ 0 := by rintro rfl; simp at m0
  have p : 0 < A⁻¹ * m := by
    have e : A⁻¹ * m = A * m / A ^ 2 := by field_simp
    rw [e]; exact div_pos m0 (by positivity)
  exact ⟨p, by linarith [hc.mid j h1 h2]⟩

theorem Chain.m_pos (hS : S.Valid) (hA : 0 < A) (hc : Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj) : 0 < m :=
  pos_of_mul_pos_right (hc.pos hS le_rfl (by omega)).1 (by positivity)

/-- the ranks of the chain are ranks of the ends of the intervals -/
theorem Chain.rank_mem (hS : S.Valid) (hc : Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj) {j : ℕ} (h1 : j ≤ k + 1) (h2 : k ≤ j + J) :
    uj j ∈ Icc (0 : ℝ) 1 ∧ vj j ∈ Icc (0 : ℝ) 1 ∧ ss ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨p, q⟩ := hc.pos hS h1 h2
  obtain ⟨a, b⟩ := hc.mem j h1 h2
  obtain ⟨c, d⟩ := hc.mid j h1 h2
  exact ⟨⟨a, by linarith⟩, ⟨by linarith, b⟩, by linarith, by linarith⟩

/-- `L` is large with `n` and `K` -/
theorem chain_large {A : ℝ} (hA : 0 < A) {P : ℝ → Prop} (hP : ∀ᶠ L in atTop, P L) : ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ}
    {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → P L := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hP
  filter_upwards [eventually_L (eventually_ge_atTop (A * M))] with S hS c₀ h m L cs ss Q ν k J uj vj aj bj hc
  have k1 := hS (uj (k + 1))
  have k2 := (hc.scales (k + 1) le_rfl (by omega) _ (.inl rfl)).2.2.2
  exact hM L (le_of_mul_le_mul_left (k1.trans k2) hA)
end

/-- **l. 14664–14691**: reflection of a chain. The reflected orbit is the orbit of the reflected data -/
theorem chain_neg {S S' : RankData} (hS : S.Valid) (hS' : S'.Valid) (hr : S.IsReflection S') {A c₀ h m L cs ss : ℝ} {q₀ ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas)
    {k J : ℕ} {uj vj aj bj : ℕ → ℝ} (hc : Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj) :
    (∀ j, orbit (negLaw ν) (negLaw q₀) h j = negLaw (orbit ν q₀ h j)) ∧
    Chain S' A c₀ (orbit (negLaw ν) (negLaw q₀) h) (negLaw ν) h k J m L (-cs) (1 - ss) (fun j => 1 - vj j) (fun j => 1 - uj j) (fun j => -bj j) (fun j => -aj j) := by
  refine ⟨orbit_neg ν q₀ h, hc.steps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h1 h2; have := hc.mem j h1 h2; constructor <;> linarith
  · intro j h1 h2 t ht
    rw [hS.mu_neg hS' hr, hS.L_neg hS' hr]
    exact hc.scales j h1 h2 _ (by rcases ht with rfl | rfl <;> simp)
  · intro j h1 h2
    obtain ⟨u1, v1, -⟩ := hc.rank_mem hS h1 h2
    rw [hS.F_neg hS' hr ⟨by linarith [v1.2], by linarith [v1.1]⟩, hS.Fm_neg hS' hr ⟨by linarith [u1.2], by linarith [u1.1]⟩, sub_sub_cancel, sub_sub_cancel, sub_sub_sub_cancel_left,
      sub_sub_sub_cancel_left, abs_sub_comm (uj j), abs_sub_comm (vj j), add_comm]
    exact hc.near j h1 h2
  · intro j h1 h2
    obtain ⟨u1, v1, -⟩ := hc.rank_mem hS h1 h2
    rw [hS.rankMean_neg hS' hr (by linarith [v1.2]) (by linarith [(hc.pos hS h1 h2).2]) (by linarith [u1.1]), sub_sub_cancel, sub_sub_cancel, neg_sub_neg, abs_sub_comm]
    exact hc.mean j h1 h2
  · intro i h1 h2 j h3 h4
    rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, abs_sub_comm (vj j), abs_sub_comm (uj j), add_comm]
    exact hc.stay i h1 h2 j h3 h4
  · intro j h1 h2; have := hc.mid j h1 h2; constructor <;> linarith
  · intro j h1 h2; exact neg_le_neg (hc.le j h1 h2)
  · intro j h1 h2
    have := hc.ranks j h1 h2
    rw [orbit_neg, negLaw_Iio, negLaw_Iic]; constructor <;> linarith
  · intro j h1 h2
    have e : (fun x : ℝ => -x) '' Icc (aj j) (bj j) = Icc (-bj j) (-aj j) := by simp
    have e' : (fun x : ℝ => -x) '' Icc (aj (j + 1)) (bj (j + 1)) = Icc (-bj (j + 1)) (-aj (j + 1)) := by simp
    rw [orbit_neg, ← e, ← e', ← hc.image j h1 h2, image_image, image_image]
    exact image_congr fun x _ => mapT_neg hν x
  · intro j h1 h2; have := hc.width j h1 h2; rwa [neg_sub_neg]
  · have := hc.last; rwa [neg_sub_neg]

/-- **l. 14331–14332**: `x_j ∈ I_j`, also for `j = k + 1` -/
theorem x_mem {S : RankData} {A c₀ h m L cs ss : ℝ} (hA : 0 < A) (hm : 0 < m) {q₀ ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ}
    (hc : Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj) : ∀ j ≤ k + 1, k ≤ j + J → (orbit ν q₀ h j).meas.quantile ss ∈ Icc (aj j) (bj j) := by
  intro j h1 h2
  obtain ⟨a1, a2⟩ := hc.mid j h1 h2
  obtain ⟨b1, b2⟩ := hc.ranks j h1 h2
  obtain ⟨c1, c2⟩ := hc.mem j h1 h2
  have p : 0 < A⁻¹ * m := by positivity
  exact ⟨(isRank_Iio _).le_quantile (by linarith) (by linarith), (isRank_Iic _).quantile_le (by linarith) (by linarith) (by linarith)⟩

/-- lines 14350–14361: (sc:buffer) with the errors in `F(u_j) = v_j` and `F₋(v_j) = u_j` -/
theorem buffer_errors {A R₀ : ℝ} (hA : 1 ≤ A) (hR : 0 < R₀) (P₂ : ℕ) : ∃ ρ₁ C : ℝ, 0 < ρ₁ ∧ 0 < C ∧ ∀ᶠ S in big, ∀ (c₀ : ℝ) (q₀ ν : PTwo ℝ) (h : ℝ) (k J : ℕ)
    (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ), (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj →
      ∀ j ≤ k, k ≤ j + J →
        volume.real {t ∈ Ioo 0 1 | t ∉ Ioo (uj j) (vj j) ∧ |(orbit ν q₀ h j).meas.quantile t - (orbit ν q₀ h j).meas.quantile ss| ≤ ρ₁ * L} ≤
          |S.F (uj j) - vj j| + |S.Fm (vj j) - uj j| + C * m * L ^ (1 - (P₂ : ℤ)) := by
  have A0 : 0 < A := by linarith
  set ρ₁ := R₀ / (2 * A) with hρ
  have ρ0 : 0 < ρ₁ := by positivity
  refine ⟨ρ₁, 4 * A * A ^ P₂ * ρ₁, ρ0, by positivity, ?_⟩
  filter_upwards [big_valid, chain_large A0 (eventually_ge_atTop (1 + A * ρ₁⁻¹))] with S hS hL c₀ q₀ ν h k J m L cs ss uj vj aj bj hQ hc j h1 h2
  have big := hL hc
  have m0 := hc.m_pos hS A0
  have h1' : j ≤ k + 1 := by omega
  obtain ⟨xa, xb⟩ := x_mem A0 m0 hc j h1' h2
  obtain ⟨r1, r2⟩ := hc.ranks j h1' h2
  obtain ⟨⟨u0, u1⟩, ⟨v0, v1⟩, s0, s1⟩ := hc.rank_mem hS h1' h2
  have huv := (hc.pos hS h1' h2).2
  have wd := hc.width j h1 h2
  have ab := hc.le j h1' h2
  have sU := hc.scales j h1' h2 _ (.inl rfl)
  have sV := hc.scales j h1' h2 _ (.inr rfl)
  have test := hQ j h1
  set q := (orbit ν q₀ h j).meas
  set x := q.quantile ss
  have ip : 0 < A * ρ₁⁻¹ := by positivity
  have L1 : 1 ≤ L := by linarith
  have l0 : 0 < L := by linarith
  have w1 : bj j - aj j ≤ ρ₁ * L := by
    have : A ≤ ρ₁ * L := by
      have : A * ρ₁⁻¹ ≤ L := by linarith
      rwa [← div_eq_mul_inv, div_le_iff₀ ρ0, mul_comm] at this
    exact (wd.trans (mul_le_of_le_one_right A0.le (zpow_le_one_of_nonpos₀ L1 (by norm_num)))).trans this
  have pL : 0 < ρ₁ * L := by positivity
  -- the error in the test
  have er (t : ℝ) (ht : A⁻¹ * m ≤ S.mu t ∧ S.mu t ≤ A * m ∧ A⁻¹ * L ≤ S.L t ∧ S.L t ≤ A * L) :
      2 * (ρ₁ * L) ≤ R₀ * S.L t ∧ S.mu t * S.L t ^ (-(P₂ : ℤ)) * (2 * (ρ₁ * L)) ≤ 2 * A * A ^ P₂ * ρ₁ * m * L ^ (1 - (P₂ : ℤ)) := by
    obtain ⟨-, t2, t3, -⟩ := ht
    constructor
    · calc 2 * (ρ₁ * L) = R₀ * (A⁻¹ * L) := by rw [hρ]; field_simp
        _ ≤ _ := by gcongr
    · have e1 : S.L t ^ (-(P₂ : ℤ)) ≤ A ^ P₂ * L ^ (-(P₂ : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        calc (S.L t ^ P₂)⁻¹ ≤ ((A⁻¹ * L) ^ P₂)⁻¹ := by gcongr
          _ = _ := by rw [mul_pow, mul_inv, inv_pow, inv_inv]
      have e2 : L ^ (1 - (P₂ : ℤ)) = L * L ^ (-(P₂ : ℤ)) := by rw [sub_eq_add_neg, zpow_add₀ l0.ne', zpow_one]
      have p0 : 0 < S.L t ^ (-(P₂ : ℤ)) := zpow_pos (hS.L_pos t) _
      calc _ ≤ (A * m) * (A ^ P₂ * L ^ (-(P₂ : ℤ))) * (2 * (ρ₁ * L)) := by gcongr
        _ = _ := by rw [e2]; ring
  obtain ⟨eU, eU'⟩ := er _ sU
  obtain ⟨eV, eV'⟩ := er _ sV
  set E := 2 * A * A ^ P₂ * ρ₁ * m * L ^ (1 - (P₂ : ℤ)) with hE
  have E0 : 0 < E := by positivity
  have right : ∀ t ∈ Ioo (0 : ℝ) 1, vj j ≤ t → q.quantile t ≤ x + ρ₁ * L → t ∈ Icc (vj j) (vj j + (|S.F (uj j) - vj j| + E)) := fun t ht a1 a2 => by
    refine ⟨a1, ?_⟩
    have k1 : t ≤ q.real (Iic (x + ρ₁ * L)) := (isRank_quantile ht).2.trans (measureReal_mono (Iic_subset_Iic.2 a2))
    have k2 := (test (aj j) (x + ρ₁ * L) (uj j) t r1 (by linarith) k1 (by linarith)).1 (by linarith)
    have k3 : S.mu (uj j) * S.L (uj j) ^ (-(P₂ : ℤ)) * (x + ρ₁ * L - aj j) ≤ E := by
      refine le_trans ?_ eU'
      have := hS.mu_pos (uj j)
      have := hS.L_pos (uj j)
      gcongr; linarith
    linarith [le_abs_self (S.F (uj j) - vj j)]
  have left : ∀ t ∈ Ioo (0 : ℝ) 1, t ≤ uj j → x - ρ₁ * L ≤ q.quantile t → t ∈ Icc (uj j - (|S.Fm (vj j) - uj j| + E)) (uj j) := fun t ht a1 a2 => by
    refine ⟨?_, a1⟩
    have k1 : q.real (Iio (x - ρ₁ * L)) ≤ t := (measureReal_mono (Iio_subset_Iio a2)).trans (isRank_quantile ht).1
    have k2 := (test (x - ρ₁ * L) (bj j) t (vj j) k1 (by linarith) r2 (by linarith)).2 (by linarith)
    have k3 : S.mu (vj j) * S.L (vj j) ^ (-(P₂ : ℤ)) * (bj j - (x - ρ₁ * L)) ≤ E := by
      refine le_trans ?_ eV'
      have := hS.mu_pos (vj j)
      have := hS.L_pos (vj j)
      gcongr; linarith
    linarith [neg_abs_le (S.Fm (vj j) - uj j)]
  have a1 := abs_nonneg (S.F (uj j) - vj j)
  have a2 := abs_nonneg (S.Fm (vj j) - uj j)
  calc _ ≤ volume.real (Icc (vj j) (vj j + (|S.F (uj j) - vj j| + E)) ∪ Icc (uj j - (|S.Fm (vj j) - uj j| + E)) (uj j)) := by
        refine measureReal_mono ?_ (((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨by simp, by simp⟩)).ne)
        rintro t ⟨ht, t1, t2⟩
        obtain ⟨t2, t3⟩ := abs_le.1 t2
        by_cases hu : uj j < t
        · refine .inl (right t ht ?_ (by linarith))
          by_contra hv
          exact t1 ⟨hu, not_le.1 hv⟩
        · exact .inr (left t ht (not_lt.1 hu) (by linarith))
    _ ≤ _ := measureReal_union_le _ _
    _ = (|S.F (uj j) - vj j| + E) + (|S.Fm (vj j) - uj j| + E) := by
        rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]; ring
    _ = _ := by rw [hE]; ring

/-- **l. 14331–14342 and 14350–14361, (sc:buffer)**: few ranks outside `(u_j, v_j)` have positions within `ρ₁ L` of `x_j = X_j(s_*)`. `ρ₁` depends on `R₀` -/
theorem buffer {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ ρ₁ C : ℝ, 0 < ρ₁ ∧ 0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        volume.real {t ∈ Ioo 0 1 | t ∉ Ioo (uj j) (vj j) ∧ |(orbit ν q₀ h j).meas.quantile t - (orbit ν q₀ h j).meas.quantile ss| ≤ ρ₁ * L} ≤
          C * m * L ^ (-20 : ℤ) := by
  obtain ⟨ρ₁, C, hρ, hC, H⟩ := buffer_errors hA hR P₂
  have A0 : 0 < A := by linarith
  refine ⟨ρ₁, A + C, hρ, by positivity, fun a₀ C₀ _ => ?_⟩
  filter_upwards [big_valid, H, chain_large A0 (eventually_ge_atTop 1)] with S hS H hL Γ q₀ ν h _ k J m L cs ss uj vj aj bj hQ hch j h1 h2
  refine (H c₀ q₀ ν h k J m L cs ss uj vj aj bj hQ hch j h1 h2).trans ?_
  have L1 := hL hch
  have m0 := hch.m_pos hS A0
  have k1 := hch.near j (by omega) h2
  have z1 : L ^ (-60 : ℤ) ≤ L ^ (-20 : ℤ) := zpow_le_zpow_right₀ L1 (by norm_num)
  have z2 : L ^ (1 - (P₂ : ℤ)) ≤ L ^ (-20 : ℤ) := zpow_le_zpow_right₀ L1 (by omega)
  calc _ ≤ A * m * L ^ (-60 : ℤ) + C * m * L ^ (1 - (P₂ : ℤ)) := by linarith
    _ ≤ A * m * L ^ (-20 : ℤ) + C * m * L ^ (-20 : ℤ) := by gcongr
    _ = _ := by ring

/-- **l. 14339–14341**, the addition to (sc:buffer): for an ordinary violation the bound is `C m L^{1-P₂}`. The hypothesis on `u_{k+1}`, `v_{k+1}` is (sc:tinywidth) -/
theorem buffer_ordinary {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ ρ₁ C : ℝ, 0 < ρ₁ ∧ 0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj →
      uj (k + 1) < S.cut (S.n - 1) → |vj (k + 1) - S.F (uj (k + 1))| ≤ A * m * Real.exp (-(c₀ * L ^ 2)) → ∀ j ≤ k, k ≤ j + J →
        volume.real {t ∈ Ioo 0 1 | t ∉ Ioo (uj j) (vj j) ∧ |(orbit ν q₀ h j).meas.quantile t - (orbit ν q₀ h j).meas.quantile ss| ≤ ρ₁ * L} ≤
          C * m * L ^ (1 - (P₂ : ℤ)) := by
  obtain ⟨ρ₁, C, hρ, hC, H⟩ := buffer_errors hA hR P₂
  obtain ⟨B, κ, hB, hκ, Hm⟩ := moving_changes
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  set D := (2 * A ^ 2) ^ (1 / 4 : ℝ) with hD
  have D0 : 0 < D := by positivity
  have c4 : 0 < c₀ / 4 := by positivity
  refine ⟨ρ₁, 1 + C, hρ, by positivity, fun a₀ C₀ _ => ?_⟩
  filter_upwards [big_valid, H, chain_large A0 (eventually_ge_atTop 1), Hm, chain_large A0 (eventually_exp hc (by positivity : 0 < κ / (2 * A ^ 2))),
    chain_large A0 (eventually_pow_exp (P₂ + 8) c4 (by positivity : 0 < 1 / (B * A ^ 8 * A * D)))]
    with S hS H hL Hm hE1 hE2 Γ q₀ ν h _ k J m L cs ss uj vj aj bj hQ hch hu hv j h1 h2
  refine (H c₀ q₀ ν h k J m L cs ss uj vj aj bj hQ hch j h1 h2).trans ?_
  have L1 := hL hch
  have l0 : 0 < L := by linarith
  have m0 := hch.m_pos hS A0
  have hE1 := hE1 hch
  have hE2 := hE2 hch
  obtain ⟨⟨u0, -⟩, -, -⟩ := hch.rank_mem hS (j := k + 1) le_rfl (by omega)
  obtain ⟨s1, s2, s3, s4⟩ := hch.scales (k + 1) le_rfl (by omega) _ (.inl rfl)
  have st := hch.stay j (by omega) h2 (k + 1) le_rfl (by omega)
  obtain ⟨p1, p2⟩ := hch.mem j (by omega) h2
  set u := uj (k + 1)
  have mu0 := hS.mu_pos u
  have lu0 := hS.L_pos u
  set e := Real.exp (-(c₀ * L ^ 2)) with he
  have e0 : 0 < e := Real.exp_pos _
  have mA : m ≤ A * S.mu u := by rwa [inv_mul_le_iff₀ A0] at s1
  have a1 := abs_nonneg (uj j - u)
  have a2 := abs_nonneg (vj j - vj (k + 1))
  have dl : 2 * A * m * e ≤ 2 * A ^ 2 * e * S.mu u := by
    calc _ ≤ 2 * A * (A * S.mu u) * e := by gcongr
      _ = _ := by ring
  have q0 : 0 < A * m * e := by positivity
  have k1 := (Hm u ⟨u0, hu.le⟩ (2 * A ^ 2 * e) (by positivity) (by rw [le_div_iff₀ (by positivity)] at hE1; linarith) (uj j) (vj j) p1 p2 (by linarith)
    (by linarith [abs_sub_le (vj j) (vj (k + 1)) (S.F u)])).2.1
  have r : (2 * A ^ 2 * e) ^ (1 / 4 : ℝ) = D * Real.exp (-(c₀ / 4 * L ^ 2)) := by
    rw [Real.mul_rpow (by positivity) e0.le, he, ← Real.exp_mul]; congr 2; ring
  rw [r] at k1
  have k2 : B * S.L u ^ 8 * S.mu u * (D * Real.exp (-(c₀ / 4 * L ^ 2))) ≤ 1 * m * L ^ (1 - (P₂ : ℤ)) := by
    rw [le_div_iff₀ (by positivity)] at hE2
    have z : L ^ (1 - (P₂ : ℤ)) = L * (L ^ P₂)⁻¹ := by rw [sub_eq_add_neg, zpow_add₀ l0.ne', zpow_one, zpow_neg, zpow_natCast]
    calc _ ≤ B * (A * L) ^ 8 * (A * m) * (D * Real.exp (-(c₀ / 4 * L ^ 2))) := by gcongr
      _ = m * (L ^ P₂)⁻¹ * (L ^ (P₂ + 8) * Real.exp (-(c₀ / 4 * L ^ 2)) * (B * A ^ 8 * A * D)) := by rw [pow_add]; field_simp
      _ ≤ m * (L ^ P₂)⁻¹ * 1 := by gcongr
      _ ≤ m * (L ^ P₂)⁻¹ * L := by gcongr
      _ = _ := by rw [z]; ring
  calc _ ≤ 1 * m * L ^ (1 - (P₂ : ℤ)) + C * m * L ^ (1 - (P₂ : ℤ)) := by linarith
    _ = _ := by ring

end RankData
end SGF
