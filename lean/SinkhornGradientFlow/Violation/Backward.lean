module
public import SinkhornGradientFlow.Violation.BranchMap
public import SinkhornGradientFlow.Admissible.Terminal

/-! # Repeated inversion

Manuscript, Appendix B, lines 14180–14199, (sc:repeated). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- a finite chain of choices -/
theorem exists_choice_chain {σ : Type} (P : ℕ → σ → Prop) (R : ℕ → σ → σ → Prop) (N : ℕ) (h : ∀ i < N, ∀ s, P i s → ∃ t, R i s t ∧ P (i + 1) t) (s₀ : σ) (h0 : P 0 s₀) :
    ∃ f : ℕ → σ, f 0 = s₀ ∧ (∀ i ≤ N, P i (f i)) ∧ ∀ i < N, R i (f i) (f (i + 1)) := by
  classical
  have h' : ∀ i s, ∃ t, i < N → P i s → R i s t ∧ P (i + 1) t := fun i s => by
    by_cases k : i < N ∧ P i s
    · obtain ⟨t, ht⟩ := h i k.1 s k.2
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨s, fun k1 k2 => absurd ⟨k1, k2⟩ k⟩
  choose g hg using h'
  let f : ℕ → σ := fun i => Nat.rec s₀ (fun i s => g i s) i
  have hP : ∀ i ≤ N, P i (f i) := fun i => by
    induction i with
    | zero => exact fun _ => h0
    | succ i ih => exact fun hi => (hg i (f i) (by omega) (ih (by omega))).2
  exact ⟨f, rfl, hP, fun i hi => (hg i (f i) hi (hP i hi.le)).1⟩

theorem backSteps_le {S : RankData} {u : ℝ} (h : 1 ≤ S.L u) : (backSteps S u : ℝ) + 1 ≤ 22 * S.L u := by
  have k1 : 0 ≤ Real.logb 2 (S.L u) := Real.logb_nonneg (by norm_num) h
  have k2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * Real.logb 2 (S.L u))
  have k3 : Real.logb 2 (S.L u) ≤ 2 * S.L u := by
    have a1 := Real.log_two_gt_d9
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have a2 := Real.log_le_sub_one_of_pos (by linarith : 0 < S.L u)
    nlinarith
  rw [backSteps]
  linarith

/-- the first consequences of a violation: `u ≤ s_e`, `v - F(u) = O(m/L)`, and the width is `O(1/L)` -/
theorem violation_bounds : ∃ c C W ρ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < W ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ →
    ∀ P₂ H₁ : ℕ, 5 ≤ P₂ → 1 ≤ H₁ → ∀ bₑ κ₀ a₀ C₀ : ℝ, 0 < bₑ → bₑ ≤ 2 → 0 < a₀ → ∀ᶠ S in big, ∀ (q ν : PTwo ℝ), S.TestHigh R₀ P₂ q.meas →
      CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ u v a b : ℝ, Violation S R₀ bₑ κ₀ P₂ H₁ (out q ν h) u v a b →
        u ∈ Icc 0 (S.cut (S.n - 1)) ∧ |v - S.F u| ≤ W * S.mu u * (S.L u)⁻¹ ∧ b - a ≤ W * (S.L u)⁻¹ ∧
        (u < S.cut (S.n - 1) → b - a ≤ C * Real.exp (-(c * S.L u ^ 2)) ∧ 0 < v - S.F u ∧ v - S.F u ≤ C * S.mu u * Real.exp (-(c * S.L u ^ 2))) := by
  obtain ⟨c, C, ρ₀, hc, hC, hρ, hρ1, H⟩ := tiny_width
  obtain ⟨M, hM, N₃, h3⟩ := rank_shift_orders
  refine ⟨c, C, C + 2 + 4 * M, ρ₀, hc, hC, by positivity, hρ, hρ1, fun R₀ hR₀ hR P₂ H₁ hP hH bₑ κ₀ a₀ C₀ hb0 hb2 ha => ?_⟩
  filter_upwards [big_valid, H R₀ hR₀ hR P₂ hP a₀ C₀ ha, eventually_of_large ⟨N₃, h3⟩, eventually_L (eventually_ge_atTop 1), eventually_L (eventually_pow_exp 1 hc one_pos)]
    with S hS H h3 hL hE q ν hq hcl h hh u v a b hv
  obtain ⟨hab, hu, hvb, hv⟩ := hv
  have n3 := hS.three_le
  have m0 := hS.mu_pos u
  have l0 := hS.L_pos u
  have L1 := hL u
  have M4 : 0 < 4 * M := by positivity
  have iL : 0 < (S.L u)⁻¹ := by positivity
  rcases hv with ⟨hu0, hucut, hw, h1, h2⟩ | ⟨rfl, rfl, hw, -⟩
  · obtain ⟨k1, k2, k3⟩ := H q ν hq hcl h hh u v a b hu0 hucut hab hw hu hvb h1 h2
    have e : Real.exp (-(c * S.L u ^ 2)) ≤ (S.L u)⁻¹ := by
      have := hE u
      rw [pow_one] at this
      rwa [← one_div, le_div_iff₀ l0, mul_comm]
    refine ⟨⟨hu0, hucut.le⟩, ?_, ?_, fun _ => ⟨k1, k2, k3⟩⟩
    · rw [abs_of_pos k2]
      refine k3.trans ?_
      gcongr; linarith
    · refine k1.trans ?_
      gcongr; linarith
  · set e := S.cut (S.n - 1)
    have cut1 : e < 1 := hS.cut_lt_one (by omega)
    have cut0 : 0 ≤ e := (hS.cut_mem (by omega)).1
    obtain ⟨⟨-, f2⟩, -⟩ := h3 e cut0 le_rfl
    have eF : S.F e = 1 := hS.F_eq_one le_rfl cut1.le
    obtain ⟨-, eL⟩ := hS.scales_last (le_refl e)
    rw [eF] at f2 ⊢
    refine ⟨⟨cut0, le_rfl⟩, ?_, ?_, fun hlt => absurd hlt (lt_irrefl _)⟩
    · have k1 : S.L 1 ^ (-(H₁ : ℤ)) ≤ (S.L e)⁻¹ := by
        rw [← eL, ← zpow_neg_one]
        exact zpow_le_zpow_right₀ L1 (by omega)
      have k0 : 0 < S.L 1 ^ (-(H₁ : ℤ)) := zpow_pos (hS.L_pos 1) _
      have k2 : (1 - e) * S.L 1 ^ (-(H₁ : ℤ)) ≤ M * S.mu e * (S.L e)⁻¹ := mul_le_mul f2 k1 k0.le (by positivity)
      have k3 : 0 ≤ (1 - e) * S.L 1 ^ (-(H₁ : ℤ)) := mul_nonneg (by linarith) k0.le
      rw [show 1 - 4 * ((1 - e) * S.L 1 ^ (-(H₁ : ℤ))) - 1 = -(4 * ((1 - e) * S.L 1 ^ (-(H₁ : ℤ)))) by ring, abs_neg, abs_of_nonneg (by positivity)]
      have k4 : 4 * M * (S.mu e * (S.L e)⁻¹) ≤ (C + 2 + 4 * M) * (S.mu e * (S.L e)⁻¹) := by gcongr; linarith
      linarith
    · rw [← eL, div_eq_mul_inv] at hw
      refine hw.trans ?_
      gcongr; linarith

/-- **lines 14180–14199, (sc:repeated)**: the interval pulled back along the increasing branches from time `k + 1` to the times `j` with `j ≥ k - J` -/
theorem backward : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ c C ρ₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ →
    ∀ P₂ H₁ : ℕ, 5 ≤ P₂ → 1 ≤ H₁ → ∀ bₑ κ₀ a₀ C₀ : ℝ, 0 < bₑ → bₑ ≤ 2 → 0 < a₀ → ∀ᶠ S in big, ∀ (q₀ ν : PTwo ℝ) (h : ℝ) (k : ℕ), h ∈ Icc (1 / 2 : ℝ) 1 →
      let Q : ℕ → PTwo ℝ := iterate unitCoeff ν (fun _ => h) q₀
      (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas ∧ CloseCross S a₀ C₀ (Q j) ν) → ∀ u v a b : ℝ, Violation S R₀ bₑ κ₀ P₂ H₁ (Q (k + 1)).meas u v a b →
        ∃ uj vj aj bj xj : ℕ → ℝ, uj (k + 1) = u ∧ vj (k + 1) = v ∧ aj (k + 1) = a ∧ bj (k + 1) = b ∧
          ∀ j ≤ k, k ≤ j + backSteps S u →
            Branch S α c C R₀ (Q j) ν h u (uj (j + 1)) (vj (j + 1)) (aj (j + 1)) (bj (j + 1)) (xj j) (aj j) (bj j) ∧
            StrictMonoOn (mapT (Q j) ν h) (Icc (aj j) (bj j)) ∧ mapT (Q j) ν h '' Icc (aj j) (bj j) = Icc (aj (j + 1)) (bj (j + 1)) ∧
            bj j - aj j ≤ (C / S.L u ^ 2) ^ (k + 1 - j) * (b - a) ∧ bj j - aj j ≤ C * S.L u ^ (-3 : ℤ) ∧
            |uj j - u| + |vj j - v| ≤ C * S.mu u * Real.exp (-(c * S.L u ^ 2)) ∧
            (Q j).meas.real (Iio (aj j)) ≤ uj j ∧ vj j ≤ (Q j).meas.real (Iic (bj j)) ∧ (Q j).meas.quantile (vj j) ∈ Icc (aj j) (bj j) := by
  obtain ⟨α₀, hα₀, H⟩ := main_branch
  obtain ⟨c₁, C₁, W, ρ₂, hc₁, hC₁, hW, hρ₂, hρ₂1, Hv⟩ := violation_bounds
  obtain ⟨M, hM, N₃, h3⟩ := rank_shift_orders
  refine ⟨α₀, hα₀, fun α hα hα' => ?_⟩
  obtain ⟨ϑ, c, C, ρ₁, hϑ, hc, hC, hρ₁, hρ₁1, H⟩ := H α hα hα'
  have C0 : 0 < C := by linarith
  have ic : 0 < c⁻¹ := by positivity
  have p1 : 0 < W * c⁻¹ := by positivity
  refine ⟨c / 2, C + c⁻¹ + W * c⁻¹, min ρ₁ ρ₂, by positivity, by linarith, by positivity, (min_le_left _ _).trans hρ₁1,
    fun R₀ hR₀ hR P₂ H₁ hP hH bₑ κ₀ a₀ C₀ hb0 hb2 ha => ?_⟩
  set ε := min (min (1 / 2) (ϑ / 2)) (M⁻¹ / 4) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have ε2 : ε ≤ ϑ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have ε3 : ε ≤ M⁻¹ / 4 := min_le_right _ _
  filter_upwards [big_valid, H R₀ hR₀ (hR.trans (min_le_left _ _)) P₂ hP a₀ C₀ ha, Hv R₀ hR₀ (hR.trans (min_le_right _ _)) P₂ H₁ hP hH bₑ κ₀ a₀ C₀ hb0 hb2 ha,
    eventually_of_large ⟨N₃, h3⟩, eventually_L (eventually_ge_atTop (1 + W * R₀⁻¹ + W * ε⁻¹ + c⁻¹)),
    eventually_L (eventually_pow_exp 1 (by positivity : 0 < c / 2) (by positivity : 0 < ε / (22 * C)))] with S hS H Hv h3 hL hE q₀ ν h k hh Q hQ u v a b hv
  obtain ⟨⟨hu0, hucut⟩, v1, w1, -⟩ := Hv (Q k) ν (hQ k le_rfl).1 (hQ k le_rfl).2 h hh u v a b hv
  obtain ⟨hab, hu, hvb, -⟩ := hv
  have hν := (hQ k le_rfl).2.hasGaussianMoment hS
  have m0 := hS.mu_pos u
  have l0 := hS.L_pos u
  obtain ⟨⟨f1, -⟩, -⟩ := h3 u hu0 hucut
  have big := hL u
  have hE := hE u
  have hJ := backSteps_le (S := S) (u := u)
  set J := backSteps S u
  set L := S.L u with hLd
  set m := S.mu u with hm
  have q1 : 0 < W * R₀⁻¹ := by positivity
  have q2 : 0 < W * ε⁻¹ := by positivity
  have L1 : 1 ≤ L := by linarith
  have iL : 0 < L⁻¹ := by positivity
  have hJ := hJ L1
  have w2 : b - a ≤ R₀ * L := by
    have k1 : W ≤ R₀ * L := by
      have : W * R₀⁻¹ ≤ L := by linarith
      rwa [← div_eq_mul_inv, div_le_iff₀' hR₀] at this
    have k2 : W * L⁻¹ ≤ W := mul_le_of_le_one_right hW.le (inv_le_one_of_one_le₀ L1)
    linarith
  have v2 : |v - S.F u| ≤ ε * m := by
    refine v1.trans ?_
    have k1 : W * L⁻¹ ≤ ε := by
      have : W * ε⁻¹ ≤ L := by linarith
      rw [← div_eq_mul_inv, div_le_iff₀ ε0] at this
      rw [← div_eq_mul_inv, div_le_iff₀ l0]; linarith
    calc W * m * L⁻¹ = W * L⁻¹ * m := by ring
      _ ≤ _ := by gcongr
  set E := Real.exp (-(c * L ^ 2)) with hEd
  set F := Real.exp (-(c / 2 * L ^ 2)) with hFd
  have F0 : 0 < F := Real.exp_pos _
  have E0 : 0 < E := Real.exp_pos _
  have F1 : F ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have eE : E = F * F := by rw [hEd, hFd, ← Real.exp_add]; congr 1; ring
  set e := C * m * E with he
  have e0 : 0 < e := by positivity
  -- the total loss of ranks
  have loss (i : ℕ) (hi : i ≤ J + 1) : (i : ℝ) * e ≤ ε * m * F := by
    have k1 : (i : ℝ) ≤ 22 * L := le_trans (by exact_mod_cast hi) hJ
    have k2 : 22 * C * (L * F) ≤ ε := by rwa [pow_one, le_div_iff₀' (by positivity)] at hE
    calc (i : ℝ) * e ≤ 22 * L * e := by gcongr
      _ = 22 * C * (L * F) * m * F := by rw [he, eE]; ring
      _ ≤ _ := by gcongr
  have loss' (i : ℕ) (hi : i ≤ J + 1) : (i : ℝ) * e ≤ ε * m := (loss i hi).trans (mul_le_of_le_one_right (by positivity) F1)
  have em : ε * m ≤ ϑ / 2 * m := by gcongr
  have em3 : ε * m ≤ M⁻¹ / 4 * m := by gcongr
  have Mm : 0 < M⁻¹ * m := by positivity
  obtain ⟨v3, v4⟩ := abs_le.1 v2
  -- the ratio of the widths
  set r := c⁻¹ / L ^ 2 with hr
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    exact le_trans (by linarith) (le_self_pow₀ L1 two_ne_zero)
  let P : ℕ → ℝ × ℝ × ℝ → Prop := fun i s => s.1 ≤ s.2.1 ∧ (Q (k + 1 - i)).meas.real (Iio s.1) ≤ u + i * e ∧ v - i * e ≤ (Q (k + 1 - i)).meas.real (Iic s.2.1) ∧
    s.2.1 - s.1 ≤ r ^ i * (b - a)
  let R : ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop := fun i s t => S.Branch α c C R₀ (Q (k - i)) ν h u (u + i * e) (v - i * e) s.1 s.2.1 t.2.2 t.1 t.2.1
  obtain ⟨f, f0, fP, fR⟩ := exists_choice_chain P R (min (J + 1) (k + 1)) (fun i hi s hs => by
    obtain ⟨p1, p2, p3, p4⟩ := hs
    have hi1 : i < J + 1 := hi.trans_le (min_le_left _ _)
    have hi2 : i < k + 1 := hi.trans_le (min_le_right _ _)
    have e1 : k + 1 - i = k - i + 1 := by omega
    have e3 : k + 1 - (i + 1) = k - i := by omega
    rw [e1] at p2 p3
    have l1 := loss' i hi1.le
    have l2 : 0 ≤ (i : ℝ) * e := by positivity
    have hp : S.Packet ϑ (out (Q (k - i)) ν h) u (u + i * e) (v - i * e) s.1 s.2.1 := by
      refine ⟨⟨hu0, hucut⟩, ?_, ?_, p1, p2, p3⟩
      · rw [add_sub_cancel_left, abs_of_nonneg l2]; linarith
      · rw [abs_le]; constructor <;> linarith
    have hw : s.2.1 - s.1 ≤ R₀ * L := by
      refine p4.trans (le_trans ?_ w2)
      exact mul_le_of_le_one_left (by linarith) (pow_le_one₀ r0.le r1)
    obtain ⟨x, a', b', br⟩ := H (Q (k - i)) ν (hQ _ (by omega)).1 (hQ _ (by omega)).2 h hh u _ _ _ _ hp hw
    refine ⟨(a', b', x), br, br.le, ?_, ?_, ?_⟩
    · simp only [e3]; push_cast
      have := br.lower; linarith
    · simp only [e3]; push_cast
      have := br.upper; linarith
    · have k1 := br.width
      have k2 : (s.2.1 - s.1) / (c * L ^ 2) = r * (s.2.1 - s.1) := by rw [hr]; field_simp
      rw [k2] at k1
      calc b' - a' ≤ r * (s.2.1 - s.1) := k1
        _ ≤ r * (r ^ i * (b - a)) := by gcongr
        _ = _ := by ring) (a, b, 0) ⟨hab, by simpa using hu, by simpa using hvb, by simp⟩
  refine ⟨fun j => u + ((k + 1 - j : ℕ) : ℝ) * e, fun j => v - ((k + 1 - j : ℕ) : ℝ) * e, fun j => (f (k + 1 - j)).1, fun j => (f (k + 1 - j)).2.1,
    fun j => (f (k + 1 - j)).2.2, by simp, by simp, by simp [f0], by simp [f0], fun j hj hjJ => ?_⟩
  have e1 : k + 1 - (j + 1) = k - j := by omega
  have e2 : k + 1 - j = k - j + 1 := by omega
  have e3 : k - (k - j) = j := by omega
  have e4 : k + 1 - (k - j + 1) = j := by omega
  have hi : k - j < min (J + 1) (k + 1) := lt_min (by omega) (by omega)
  have br := fR (k - j) hi
  obtain ⟨p1, p2, p3, p4⟩ := fP (k - j + 1) hi
  simp only [R, e3] at br
  simp only [e4] at p2 p3
  simp only [e1, e2]
  have l1 := loss (k - j + 1) (by omega)
  have l1' := loss' (k - j + 1) (by omega)
  have l2 : 0 ≤ ((k - j + 1 : ℕ) : ℝ) * e := by positivity
  have l3 : e ≤ ((k - j + 1 : ℕ) : ℝ) * e := le_mul_of_one_le_left e0.le (by push_cast; linarith [(Nat.cast_nonneg (k - j) : (0 : ℝ) ≤ ((k - j : ℕ) : ℝ))])
  set i := k - j
  have mono := (br.strictMonoOn hS hν hc).mono (br.subset hS)
  have uv : u + ((i + 1 : ℕ) : ℝ) * e < v - ((i + 1 : ℕ) : ℝ) * e := by linarith
  have hv1 : v ≤ 1 := hvb.trans measureReal_le_one
  have v01 : v - ((i + 1 : ℕ) : ℝ) * e ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨br.mono hS (by positivity) (by linarith) C0.le (by linarith) hR₀.le (fP i hi.le).1, mono, br.image_eq hS hν hc, ?_, ?_, ?_, p2, p3,
    (isRank_Iio _).le_quantile (p2.trans_lt uv) v01.2, (isRank_Iic _).quantile_le p3 v01.1 v01.2⟩
  · refine p4.trans ?_
    have : r ≤ (C + c⁻¹ + W * c⁻¹) / L ^ 2 := by rw [hr]; gcongr; linarith
    gcongr
  · calc _ ≤ r ^ (i + 1) * (b - a) := p4
      _ ≤ r ^ 1 * (W * L⁻¹) := by
        have := pow_le_pow_of_le_one r0.le r1 (by omega : 1 ≤ i + 1)
        have : 0 ≤ b - a := by linarith
        gcongr
      _ = W * c⁻¹ * L ^ (-3 : ℤ) := by rw [hr, zpow_neg]; norm_cast; field_simp
      _ ≤ _ := by gcongr; linarith
  · rw [add_sub_cancel_left, show v - ((i + 1 : ℕ) : ℝ) * e - v = -(((i + 1 : ℕ) : ℝ) * e) by ring, abs_neg, abs_of_nonneg l2]
    have k1 : 2 * (ε * m * F) ≤ 1 * m * F := by
      have : 2 * ε ≤ 1 := by linarith
      calc 2 * (ε * m * F) = 2 * ε * m * F := by ring
        _ ≤ _ := by gcongr
    have k2 : 1 * m * F ≤ (C + c⁻¹ + W * c⁻¹) * m * F := by gcongr; linarith
    linarith

end RankData
end SGF
