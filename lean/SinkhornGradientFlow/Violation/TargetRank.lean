module
public import SinkhornGradientFlow.Violation.RemoteSetting
public import SinkhornGradientFlow.Violation.FarStats
public import SinkhornGradientFlow.Violation.RankSwap
public import SinkhornGradientFlow.Violation.SignedMoment

/-! # A second preimage to the right, and its target rank

Manuscript, Appendix B, lines 14693–14718, (sc:ell), and 14752–14827, (sc:rt), (sc:ys), (sc:murupper). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

theorem exp_sq_large (X : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ l : ℝ in atTop, X * l ^ n ≤ Real.exp (ε * l ^ 2) := by
  have k := (isLittleO_pow_exp_pos_mul_atTop (k := n) hε).bound (show 0 < (|X| + 1)⁻¹ by positivity)
  filter_upwards [k, eventually_ge_atTop 1] with l hl h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hl
  have a1 : Real.exp (ε * l) ≤ Real.exp (ε * l ^ 2) := by gcongr; exact le_self_pow₀ h1 two_ne_zero
  have a2 : 0 ≤ l ^ n := by positivity
  nlinarith [le_abs_self X, mul_le_mul_of_nonneg_right (le_abs_self X) a2]

/-- `ℓ` is large with `n` and `K` -/
theorem far_large {A c₁ : ℝ} (hA : 0 < A) (h₁ : 0 < c₁) {P : ℝ → Prop} (hP : ∀ᶠ l in atTop, P l) : ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ}
    {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ l, c₁ * L ≤ l → P l := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hP
  filter_upwards [chain_large hA (eventually_ge_atTop (N / c₁))] with S H c₀ h m L cs ss Q ν k J uj vj aj bj hc l hl
  have := H hc
  rw [div_le_iff₀ h₁] at this
  exact hN l (by linarith)

theorem Cfg.Range.inRange {w : Cfg} {y : ℝ} (h : w.Range y) : InRange w.S w.ν y := h.imp (fun h => h.2) id

theorem Cfg.Ok.close {w : Cfg} {A c₀ c C R₀ a₀ C₀ : ℝ} {P₂ : ℕ} (hw : w.Ok A c₀ c C R₀ P₂ a₀ C₀) : CloseCross w.S a₀ C₀ w.q w.ν := by
  rcases hw.data.laws with h | h
  · exact .inl h.2
  · exact h.2.1 w.k

theorem Data.gmoment {S : RankData} (hS : S.Valid) {a₀ C₀ h : ℝ} {Γ q₀ ν : PTwo ℝ} (hd : Data S a₀ C₀ Γ q₀ ν h) : HasGaussianMoment ν.meas := by
  rcases hd.laws with ⟨-, rfl⟩ | ⟨h, -⟩
  · exact hS.hasGaussianMoment
  · exact h

/-- **l. 14693–14718, (sc:ell)**: a second preimage to the right. `c₁` depends neither on `R₀` nor on `κ₀`, l. 15016 -/
theorem ell {A c₀ c C : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ : ℕ, 43300 < P₂ →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ y, w.x + w.L⁻¹ ≤ y → w.Range y →
      c₁ * w.L ≤ w.t y - w.cs - C₁ * w.L⁻¹ ∧ w.vj w.k ≤ w.r y ∧
      (w.T y ∈ Icc (w.aj (w.k + 1)) (w.bj (w.k + 1)) → w.Long c₁ C₁ 1 y (w.t y - w.cs - C₁ * w.L⁻¹)) := by
  refine ⟨c / 4, by positivity, fun R₀ hR P₂ hP => ?_⟩
  have A0 : 0 < A := by linarith
  obtain ⟨cp, Cp, -, hCp, Hp⟩ := packet_bounds hA hc₀ hR hP
  set C₁ := A + 2 * Cp + 1 with hC₁
  refine ⟨C₁, by positivity, fun a₀ C₀ ha => ?_⟩
  set K := 2 * (C + A + Cp) + Cp + 1 + C₁ with hK
  have K0 : 0 < K := by positivity
  filter_upwards [big_valid, Hp a₀ C₀ ha, cross_transfer a₀ C₀ 1, chain_large A0 (eventually_ge_atTop (1 + 2 * K / c + A))] with S hS Hp Ht hL w hwS hw y hy hr
  subst hwS
  have big := hL hw.chain
  have p0 : 0 < 2 * K / c := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  have Li : 0 < w.L⁻¹ := inv_pos.2 L0
  have L2 : w.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have L3 : w.L ^ (-3 : ℤ) ≤ w.L⁻¹ := by
    have := zpow_le_zpow_right₀ L1 (by norm_num : (-3 : ℤ) ≤ -1)
    rwa [zpow_neg_one] at this
  have hν := hw.data.gmoment hS
  have hh := hw.data.step
  have h0 : 0 < w.h := by linarith [hh.1]
  have mono := condMean_monotone w.q hν
  obtain ⟨-, -, hp⟩ := Hp w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.test hw.chain w.k le_rfl (by omega)
  have hle := hw.chain.le w.k (by omega) (by omega)
  obtain ⟨-, b1, b2⟩ := hp (w.bj w.k) (right_mem_Icc.2 hle)
  change |selfDisp w.q _| ≤ _ at b1
  change |condMean unitCoeff w.q w.ν _ - _| ≤ _ at b2
  have b1' : |selfDisp w.q (w.bj w.k)| ≤ Cp * w.L⁻¹ := b1.trans (by gcongr)
  have hb : w.bj w.k ≤ y := by
    have := hw.centre.half.2.2
    have e : (2 * w.L)⁻¹ ≤ w.L⁻¹ := inv_anti₀ L0 (by linarith)
    linarith
  -- the cross mean at the centre
  have hx : w.cs - (2 * (C + A + Cp) + Cp) ≤ condMean unitCoeff w.q w.ν w.x := by
    have b3 := (abs_le.1 b2).1
    have b4 : Cp * w.L⁻¹ ≤ Cp := mul_le_of_le_one_right hCp.le L2
    rcases le_total (w.bj w.k) w.x with hx | hx
    · have := mono hx
      have : 0 ≤ 2 * (C + A + Cp) := by positivity
      linarith
    · have t1 := hw.centre.trim.1
      have t2 := hw.centre.image.2
      have t3 := hw.chain.last
      have t4 : A * w.L⁻¹ ≤ A := mul_le_of_le_one_right A0.le L2
      have t5 := (abs_le.1 b1').1
      rw [mapT] at t2
      have t6 : -Cp ≤ w.h * selfDisp w.q (w.bj w.k) := by nlinarith [hh.2]
      rw [mapH] at t1 t2
      have t7 : (1 - w.h) * w.x ≤ (1 - w.h) * w.bj w.k := mul_le_mul_of_nonneg_left hx (by linarith [hh.2])
      have t8 : -(C + A + Cp) ≤ w.h * (condMean unitCoeff w.q w.ν w.x - condMean unitCoeff w.q w.ν (w.bj w.k)) := by linarith
      have t9 : -(2 * (C + A + Cp)) ≤ condMean unitCoeff w.q w.ν w.x - condMean unitCoeff w.q w.ν (w.bj w.k) := by
        have q0 : 0 < C + A + Cp := by positivity
        by_contra hne
        push Not at hne
        nlinarith [hh.1]
      linarith
  have hy1 := hw.centre.right y hy
  have tr := abs_le.1 (Ht w.q w.ν hw.close y hr.inRange (w.uj w.k))
  have tb : (w.S.L (w.uj w.k) ^ 1)⁻¹ ≤ A * w.L⁻¹ := by
    have := inv_anti₀ (by positivity) (hw.chain.scales w.k (by omega) (by omega) _ (.inl rfl)).2.2.1
    rwa [mul_inv, inv_inv, ← pow_one (w.S.L _)] at this
  have tb1 : A * w.L⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one L0]; linarith
  refine ⟨?_, ?_, fun hT => ⟨hy, hr, ?_, ?_, ?_⟩⟩
  · have e1 : C₁ * w.L⁻¹ ≤ C₁ := mul_le_of_le_one_right (by positivity) L2
    have e2 : K ≤ c / 2 * w.L := by
      have : 2 * K / c ≤ w.L := by linarith
      rw [div_le_iff₀ hc] at this; linarith
    have e3 : 0 < c * w.L := by positivity
    change _ ≤ condMean unitCoeff w.q w.S.P y - w.cs - _
    linarith [tr.2]
  · exact (hw.chain.ranks w.k (by omega) (by omega)).2.trans (measureReal_mono (Iic_subset_Iic.2 hb))
  · have e1 : C₁ * w.L⁻¹ ≤ C₁ := mul_le_of_le_one_right (by positivity) L2
    have e2 : K ≤ c / 2 * w.L := by
      have : 2 * K / c ≤ w.L := by linarith
      rw [div_le_iff₀ hc] at this; linarith
    have e3 : 0 < c * w.L := by positivity
    change _ ≤ condMean unitCoeff w.q w.S.P y - w.cs - _
    linarith [tr.2]
  · rw [sub_sub_cancel, abs_of_pos (by positivity)]
  · have t2 := hw.centre.image.2
    have t3 : mapT w.q w.ν w.h y ≤ mapT w.q w.ν w.h (w.bj w.k) := by rw [t2]; exact hT.2
    simp only [mapT, mapH] at t3
    have t4 : 0 ≤ (1 - w.h) * (y - w.bj w.k) := mul_nonneg (by linarith [hh.2]) (by linarith)
    have t5 : w.h * (condMean unitCoeff w.q w.ν y - condMean unitCoeff w.q w.ν (w.bj w.k) + selfDisp w.q y - selfDisp w.q (w.bj w.k)) ≤ 0 := by linarith
    have t6 := nonpos_of_mul_nonpos_right t5 h0
    have t7 := (abs_le.1 b1').2
    have t8 := (abs_le.1 b2).2
    have t9 := (abs_le.1 b1').1
    change 1 * (condMean unitCoeff w.q w.S.P y - w.cs - C₁ * w.L⁻¹) ≤ _
    rw [hC₁]
    linarith [tr.1]

/-- the part of the argument for the target rank that concerns numbers only: `r` is the rank of `y`, `Φ` that of `t`, `p = P(t)/ℓ`, `M = μ(r)` -/
theorem rank_numbers {cg Cg G K m L l M p Φ r ε c₁ θ q₁ : ℝ} (hG : 0 < G) (hK : 0 ≤ K) (hm : 0 < m) (hL : 1 ≤ L) (hl : 1 ≤ l) (h₁ : 0 < c₁) (hLl : c₁ * L ≤ l)
    (hε : 4 * ε ≤ cg * θ ^ 2 / 2) (hCg : 0 < Cg) (hM : 0 < M) (hp : 0 < p) (hq : q₁ ≤ Cg * M * Real.exp (-(cg * (θ * l) ^ 2))) (h1 : |r - Φ| ≤ q₁ + K * p)
    (hMl : M ≤ m * Real.exp (ε * l ^ 2) + G * |r - Φ|) (hp1 : m / L * Real.exp (-(ε * l ^ 2)) ≤ p * l) (hp2 : p * l ≤ m / L * Real.exp (ε * l ^ 2))
    (e1 : 2 * Cg * (G + 1) ≤ Real.exp (cg * θ ^ 2 / 2 * l ^ 2)) (e2 : 2 + 2 * G * K ≤ Real.exp (ε * l ^ 2)) (e3 : c₁⁻¹ * l ^ 2 ≤ Real.exp (ε * l ^ 2)) (ε0 : 0 < ε) :
    M ≤ m * Real.exp (2 * ε * l ^ 2) ∧ M ≤ Real.exp (4 * ε * l ^ 2) * p ∧ q₁ ≤ p / 2 := by
  have L0 : 0 < L := by linarith
  have l0 : 0 < l := by linarith
  set E := Real.exp (ε * l ^ 2) with hE
  have E0 : 0 < E := Real.exp_pos _
  have E2 : Real.exp (2 * ε * l ^ 2) = E * E := by rw [hE, ← Real.exp_add]; congr 1; ring
  have E4 : Real.exp (4 * ε * l ^ 2) = E * E * (E * E) := by rw [hE, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have En : Real.exp (-(ε * l ^ 2)) * E = 1 := by rw [hE, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have f1 : Cg * Real.exp (-(cg * (θ * l) ^ 2)) * (2 * (G + 1)) ≤ Real.exp (-(cg * θ ^ 2 / 2 * l ^ 2)) := by
    calc _ = 2 * Cg * (G + 1) * Real.exp (-(cg * (θ * l) ^ 2)) := by ring
      _ ≤ Real.exp (cg * θ ^ 2 / 2 * l ^ 2) * Real.exp (-(cg * (θ * l) ^ 2)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have f2 : Real.exp (-(cg * θ ^ 2 / 2 * l ^ 2)) ≤ Real.exp (-(4 * ε * l ^ 2)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_); gcongr
  have f3 : Real.exp (-(4 * ε * l ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  set z := Cg * Real.exp (-(cg * (θ * l) ^ 2)) with hz
  have z0 : 0 < z := by positivity
  have f4 : z * (2 * G) ≤ 1 := le_trans (by gcongr; linarith) (f1.trans (f2.trans f3))
  have f5 : z ≤ Real.exp (-(4 * ε * l ^ 2)) / 2 := by
    have : z * 2 ≤ z * (2 * (G + 1)) := by gcongr; linarith
    linarith [f1.trans f2]
  have hq' : q₁ ≤ z * M := hq.trans (le_of_eq (by rw [hz]; ring))
  have pm : p ≤ m * E := by
    have a1 : p ≤ p * l := le_mul_of_one_le_right hp.le hl
    have a2 : m / L ≤ m := div_le_self hm.le hL
    exact a1.trans (hp2.trans (by gcongr))
  have M1 : M ≤ m * (E * E) := by
    have a1 : G * |r - Φ| ≤ G * (z * M + K * p) := by gcongr; linarith
    have a2 : z * (2 * G) * M ≤ 1 * M := by gcongr
    have a3 : M ≤ 2 * (m * E) + 2 * G * K * p := by linarith
    calc M ≤ 2 * (m * E) + 2 * G * K * (m * E) := a3.trans (by gcongr)
      _ = m * E * (2 + 2 * G * K) := by ring
      _ ≤ m * E * E := by gcongr
      _ = _ := by ring
  have M2 : M ≤ E * E * (E * E) * p := by
    have a1 : m ≤ L * E * (p * l) := by
      calc m = L * E * (m / L * Real.exp (-(ε * l ^ 2))) := by
            have : L * E * (m / L * Real.exp (-(ε * l ^ 2))) = m * (Real.exp (-(ε * l ^ 2)) * E) := by field_simp
            rw [this, En, mul_one]
        _ ≤ _ := by gcongr
    have a2 : L ≤ c₁⁻¹ * l := by
      calc L = c₁⁻¹ * (c₁ * L) := by field_simp
        _ ≤ _ := by gcongr
    calc M ≤ L * E * (p * l) * (E * E) := M1.trans (by gcongr)
      _ ≤ c₁⁻¹ * l * E * (p * l) * (E * E) := by gcongr
      _ = c₁⁻¹ * l ^ 2 * (E * (E * E) * p) := by ring
      _ ≤ E * (E * (E * E) * p) := by gcongr
      _ = _ := by ring
  refine ⟨by rw [E2]; exact M1, by rw [E4]; exact M2, hq'.trans ?_⟩
  calc z * M ≤ Real.exp (-(4 * ε * l ^ 2)) / 2 * (Real.exp (4 * ε * l ^ 2) * p) := by rw [E4]; gcongr
    _ = Real.exp (-(4 * ε * l ^ 2)) * Real.exp (4 * ε * l ^ 2) * p / 2 := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- lines 14808–14816, the first bounds of (sc:ys): the target positions at the ranks `r` and `r + P(t)/ℓ` -/
theorem rank_window {S : RankData} (hS : S.Valid) {t r K ε l : ℝ} (K0 : 0 < K) (hε : 0 < ε) (ae : ε * (2 * (K + 2)) ≤ 1 / 4) (l1' : 1 ≤ l)
    (u1 : S.τ * |deriv S.U (S.τ * t)| ≤ ε * l) (τε : S.τ ≤ ε) (g4 : |r - S.P.meas.real (Iic t)| ≤ (K + 1 / 2) * (S.rdens t / l)) :
    0 < r ∧ r + S.rdens t / l < 1 ∧ |S.P.meas.quantile r - t| ≤ 2 * (K + 2) / l ∧ |S.P.meas.quantile (r + S.rdens t / l) - t| ≤ 2 * (K + 2) / l := by
  have l0 : 0 < l := by linarith
  have t0 := hS.tau_pos
  have pt := rdens_pos hS t
  set a := 2 * (K + 2) with ha
  have a0 : 0 < a := by positivity
  set p := S.rdens t / l with hp
  have pp : 0 < p := div_pos pt l0
  set Φ := S.P.meas.real (Iic t) with hΦ
  have sh := Phi_shift hS (t := t) (e := a / l) (by positivity) (by
    have b1 : S.τ * |deriv S.U (S.τ * t)| * (a / l) ≤ ε * a := by
      calc _ ≤ ε * l * (a / l) := by gcongr
        _ = _ := by field_simp
    have b2 : S.τ ^ 2 * (a / l) ^ 2 ≤ (ε * a) ^ 2 := by
      rw [← mul_pow]
      have : a / l ≤ a := div_le_self a0.le l1'
      gcongr
    have b3 : 0 ≤ ε * a := by positivity
    nlinarith)
  have e5 : S.rdens t * (a / l) / 2 = (K + 2) * p := by rw [hp, ha]; ring
  rw [e5] at sh
  rw [← hΦ] at sh
  obtain ⟨g5, g6⟩ := abs_le.1 g4
  have r0 : S.P.meas.real (Iic (t - a / l)) < r := by linarith [sh.2]
  have s1 : r + p < S.P.meas.real (Iic (t + a / l)) := by linarith [sh.1]
  have rpos : 0 < r := measureReal_nonneg.trans_lt r0
  have slt : r + p < 1 := s1.trans_le measureReal_le_one
  have y1 : t - a / l < S.P.meas.quantile r := lt_quantile_of_lt le_rfl r0 (by linarith)
  have y2 : t - a / l < S.P.meas.quantile (r + p) := lt_quantile_of_lt le_rfl (by linarith) slt
  have y3 : S.P.meas.quantile r ≤ t + a / l := (isRank_Iic _).quantile_le (by linarith) rpos (by linarith)
  have y4 : S.P.meas.quantile (r + p) ≤ t + a / l := (isRank_Iic _).quantile_le s1.le (by linarith) slt
  refine ⟨rpos, slt, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- **l. 14752–14827, (sc:rt), (sc:ys)**, with (sc:murupper); for `θ = 1` the text, for smaller `θ` l. 15017–15023 and l. 15030–15035 -/
theorem target_rank {A c₀ c C R₀ c₁ C₁ θ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ δ > 0, ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ θ y l → let t := w.t y; let r := w.r y; let s := r + w.dens t / l
        |r - w.Phi t| ≤ C₂ * w.dens t / l ∧ 0 < r ∧ s < 1 ∧
        |S.P.meas.quantile r - t| + |S.P.meas.quantile s - t| ≤ C₂ / l ∧ y + θ * l / 2 < w.q.meas.quantile s ∧
        S.mu r ≤ w.m * Real.exp (δ * l ^ 2) ∧ S.mu r * Real.exp (-(δ * l ^ 2)) ≤ δ * (w.dens t / l) := by
  have A0 : 0 < A := by linarith
  obtain ⟨cg, Cg, l₀, hcg, hCg, hl₀, Hg⟩ := gap
  obtain ⟨Cs, hCs, Hs⟩ := rank_swap
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  set K := 8 * Cs / θ with hK
  have K0 : 0 < K := by positivity
  set a := 2 * (K + 2) with ha
  have a0 : 0 < a := by positivity
  refine ⟨2 * a, by positivity, fun δ hδ a₀ C₀ ha₀ => ?_⟩
  obtain ⟨ε, hε, ε1, ε2, ε3, ε4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ θ / 4 ∧ ε ≤ δ / 8 ∧ ε ≤ cg * θ ^ 2 / 8 ∧ ε ≤ 1 / (4 * a) :=
    ⟨min (min (θ / 4) (δ / 8)) (min (cg * θ ^ 2 / 8) (1 / (4 * a))), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have fc : 0 < cg * θ ^ 2 / 2 := by positivity
  have ev : ∀ᶠ l : ℝ in atTop, 2 * Cg * (G + 1) * l ^ 0 ≤ Real.exp (cg * θ ^ 2 / 2 * l ^ 2) ∧ (2 + 2 * G * K) * l ^ 0 ≤ Real.exp (ε * l ^ 2) ∧
      c₁⁻¹ * l ^ 2 ≤ Real.exp (ε * l ^ 2) ∧ δ⁻¹ * l ^ 0 ≤ Real.exp (δ / 2 * l ^ 2) ∧ 1 + C₁ + l₀ / θ ≤ l :=
    (exp_sq_large _ 0 fc).and ((exp_sq_large _ 0 hε).and ((exp_sq_large _ 2 hε).and ((exp_sq_large _ 0 (by positivity)).and (eventually_ge_atTop _))))
  filter_upwards [Hg, Hs, spread_high hR (by omega : 2 ≤ P₂), far_stats hA h₁ two_pos ε hε, far_large A0 h₁ ev, big_cells, chain_large A0 (eventually_ge_atTop 1)] with
    S Hg Hs Hsp Hf Hl hcell hL w hwS hw y l hlong
  subst hwS
  obtain ⟨e1, e2, e3, e4, l1⟩ := Hl hw.chain l hlong.large
  rw [pow_zero, mul_one] at e1 e2 e4
  have p0 : 0 < l₀ / θ := by positivity
  have l1' : 1 ≤ l := by linarith
  have l0 : 0 < l := by linarith
  have L1 := hL hw.chain
  have L0 : 0 < w.L := by linarith
  have Li : w.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  set t := w.t y with ht
  set r := w.r y with hr
  have ht2 : |t - w.cs| ≤ 2 * l := by
    have k := hlong.target
    have k2 : C₁ * w.L⁻¹ ≤ C₁ := mul_le_of_le_one_right hC₁.le Li
    have k3 := abs_le.1 (k.trans k2)
    rw [abs_le]; constructor <;> linarith [k3.1, k3.2]
  obtain ⟨hS, m0, -, -, τε, u1, d1, d2, d3⟩ := Hf hw.chain t l hlong.large ht2
  obtain ⟨-, hc'⟩ := hcell
  have t0 := hS.tau_pos
  have pt := rdens_pos hS t
  have hrk : IsRank w.q.meas y r := isRank_Iic y
  have hsp := Hsp w.q.meas (hw.test w.k le_rfl)
  have hθl : l₀ ≤ θ * l := by
    have : l₀ / θ ≤ l := by linarith
    rw [div_le_iff₀ hθ] at this; linarith
  have g1 := Hg w.q hsp y r hrk (θ * l) hθl hlong.self
  set q₁ := w.q.meas.real (Icc (y - θ * l / 2) (y + θ * l / 2)) with hq₁
  set p := w.S.rdens t / l with hp
  have pp : 0 < p := div_pos pt l0
  have pl : p * l = w.S.rdens t := by rw [hp]; field_simp
  set Φ := w.Phi t with hΦ
  have g2 : |r - Φ| ≤ q₁ + K * p := by
    have k1 := Hs w.q y (θ * l / 2) (by positivity)
    have k2 := swap_integrals_le hS (t := t) (Δ := θ * l / 2) u1 (by nlinarith)
    refine k1.trans (add_le_add (measureReal_mono Ioo_subset_Icc_self) ?_)
    calc _ ≤ Cs * (2 * (w.S.rdens t / (θ * l / 2 - ε * l))) := mul_le_mul_of_nonneg_left k2 hCs.le
      _ ≤ Cs * (2 * (w.S.rdens t / (θ * l / 4))) := by
        have : θ * l / 4 ≤ θ * l / 2 - ε * l := by nlinarith
        gcongr
      _ = _ := by rw [hK, hp]; field_simp; ring
  have g3 : w.S.mu r ≤ w.m * Real.exp (ε * l ^ 2) + G * |r - Φ| := by
    have := (abs_le.1 (hc'.abs_mu_sub hS r Φ)).2
    change w.S.mu Φ ≤ _ at d3
    linarith
  obtain ⟨n1, n2, n3⟩ := rank_numbers G0 K0.le m0 L1 l1' h₁ hlong.large (by linarith : 4 * ε ≤ cg * θ ^ 2 / 2) hCg (hS.mu_pos r) pp g1 g2 g3 (by rw [pl]; exact d1)
    (by rw [pl]; exact d2) e1 e2 e3 hε
  have g4 : |r - Φ| ≤ (K + 1 / 2) * p := by linarith
  have ae : ε * a ≤ 1 / 4 := by
    calc ε * a ≤ 1 / (4 * a) * a := by gcongr
      _ = _ := by field_simp
  obtain ⟨rpos, slt, y1, y2⟩ := rank_window hS K0 hε ae l1' u1 τε g4
  have dl : δ * l ^ 2 = δ / 2 * l ^ 2 + δ / 2 * l ^ 2 := by ring
  refine ⟨?_, rpos, slt, ?_, ?_, ?_, ?_⟩
  · change |r - Φ| ≤ 2 * a * w.S.rdens t / l
    rw [mul_div_assoc]
    refine g4.trans (mul_le_mul_of_nonneg_right ?_ pp.le)
    rw [ha]; linarith
  · change |w.S.P.meas.quantile r - t| + |w.S.P.meas.quantile (r + p) - t| ≤ _
    calc _ ≤ a / l + a / l := add_le_add y1 y2
      _ = _ := by ring
  · change _ < w.q.meas.quantile (r + p)
    refine lt_quantile_of_lt (s := r + q₁) ?_ (by linarith) slt
    have sub : Iic (y + θ * l / 2) ⊆ Iic y ∪ Icc (y - θ * l / 2) (y + θ * l / 2) := fun z hz => by
      rcases le_total z y with h | h
      · exact .inl h
      · refine .inr ⟨?_, hz⟩
        have : 0 < θ * l := by positivity
        linarith
    exact (measureReal_mono sub).trans (measureReal_union_le _ _)
  · refine n1.trans ?_
    gcongr
    linarith
  · calc _ ≤ Real.exp (4 * ε * l ^ 2) * p * Real.exp (-(δ * l ^ 2)) := by gcongr
      _ ≤ Real.exp (δ / 2 * l ^ 2) * p * Real.exp (-(δ * l ^ 2)) := by gcongr; linarith
      _ = Real.exp (-(δ / 2 * l ^ 2)) * p := by
        rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ δ * p := by
        gcongr
        rw [Real.exp_neg]
        exact inv_le_of_inv_le₀ hδ e4

end RankData
end SGF
