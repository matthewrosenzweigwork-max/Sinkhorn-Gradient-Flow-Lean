module
public import SinkhornGradientFlow.Violation.OtherSide

/-! # Rough bounds for the two quantile functions

Manuscript, Appendix B, lines 14410–14432: the Gaussian quantile at `s_*` and the mean `c_*`. A Chebyshev bound replaces the Mills bounds of the text:
the coefficient `(1-h)^k` leaves room for it. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- Chebyshev's inequality for a quantile -/
theorem quantile_sq_le (q : PTwo ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : min s (1 - s) * q.meas.quantile s ^ 2 ≤ ∫ y, y ^ 2 ∂q.meas := by
  have hr := isRank_quantile (q := q.meas) hs
  set x := q.meas.quantile s
  have i := integrable_sq_PTwo q 0
  simp only [sub_zero] at i
  have k := mul_meas_ge_le_integral_of_nonneg (μ := q.meas) (f := fun y => y ^ 2) (ae_of_all _ fun y => sq_nonneg _) i (x ^ 2)
  refine le_trans ?_ k
  rw [mul_comm]
  gcongr
  rcases le_total 0 x with h | h
  · refine (min_le_right _ _).trans ?_
    have e : q.meas.real (Ici x) = 1 - q.meas.real (Iio x) := by rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
    have m : q.meas.real (Ici x) ≤ q.meas.real {y | x ^ 2 ≤ y ^ 2} := measureReal_mono fun y (hy : x ≤ y) => pow_le_pow_left₀ h hy 2
    linarith [hr.1]
  · refine (min_le_left _ _).trans (hr.2.trans (measureReal_mono fun y (hy : y ≤ x) => ?_))
    change x ^ 2 ≤ y ^ 2
    nlinarith

theorem abs_quantile_le (q : PTwo ℝ) {s M θ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hM : 0 ≤ M) (h : ∫ y, y ^ 2 ∂q.meas ≤ M ^ 2) (hθ : 0 < θ) (h1 : θ ^ 2 ≤ min s (1 - s)) :
    |q.meas.quantile s| ≤ M / θ := by
  have k := (quantile_sq_le q hs).trans h
  rw [le_div_iff₀ hθ]
  refine (pow_le_pow_iff_left₀ (by positivity) hM two_ne_zero).1 ?_
  rw [mul_pow, sq_abs]
  calc _ = θ ^ 2 * q.meas.quantile s ^ 2 := by ring
    _ ≤ min s (1 - s) * q.meas.quantile s ^ 2 := by gcongr
    _ ≤ _ := k

/-- the second moments of the two laws -/
theorem second_moments {S : RankData} (hS : S.Valid) {Γ : PTwo ℝ} (hΓ : Γ.meas = (gaussianReal 0 1).map fun x => x / S.τ) :
    ∫ y, y ^ 2 ∂Γ.meas ≤ (7 / S.τ) ^ 2 ∧ ∫ y, y ^ 2 ∂S.P.meas ≤ (7 / S.τ) ^ 2 := by
  have t0 := hS.tau_pos
  have e (μ : Measure ℝ) : ∫ y, y ^ 2 ∂(μ.map fun x => x / S.τ) = (∫ y, y ^ 2 ∂μ) / S.τ ^ 2 := by
    rw [integral_map (by fun_prop) (by fun_prop), ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [div_pow])
  constructor
  · have k : ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by
      have := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id.aemeasurable] at this
      simpa using this
    rw [hΓ, e, k, div_pow]; gcongr; norm_num
  · have k : ∫ y, y ^ 2 ∂S.p.meas ≤ 48 := by
      have h := hS.target.second_moment
      have i1 := integrable_id_PTwo S.p
      have i2 := integrable_sq_PTwo S.p 0
      simp only [sub_zero] at i2
      have e1 : ∫ y, (y - mode S.U) ^ 2 ∂S.p.meas = ∫ y, y ^ 2 ∂S.p.meas + mode S.U ^ 2 := by
        have : (fun y : ℝ => (y - mode S.U) ^ 2) = fun y => (y ^ 2 - 2 * mode S.U * y) + mode S.U ^ 2 := by ext y; ring
        rw [this, integral_add (f := fun y : ℝ => y ^ 2 - 2 * mode S.U * y) (i2.sub (i1.const_mul _)) (integrable_const _),
          integral_sub (f := fun y : ℝ => y ^ 2) i2 (i1.const_mul _), integral_const_mul, hS.target.centered]
        simp
      nlinarith [sq_nonneg (mode S.U)]
    have := hS.rescaled
    rw [IsRescaled] at this
    rw [this, e, div_pow]; gcongr; linarith

/-- the quantile function of the target at `s_*` is near `c_*` -/
theorem centre_near {A R₀ : ℝ} (hA : 1 ≤ A) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ}
    {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas) → Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
      |S.P.meas.quantile ss - cs| ≤ C * L := by
  obtain ⟨B, hB, H⟩ := chain_scales hA hR hP
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have cp : 0 < (A * B)⁻¹ := by positivity
  obtain ⟨C, hC, Hm⟩ := mean_near_pos 3 cp
  obtain ⟨c', hc', Hq⟩ := quantile_above_mean 3 cp
  refine ⟨2 * (C * B) + A, by positivity, ?_⟩
  filter_upwards [big_valid, H, Hm, Hq, chain_large A0 (eventually_ge_atTop 1)] with S hS H Hm Hq hL c₀ h m L cs ss Q ν k J uj vj aj bj hQ hch j h1 h2
  have L1 := hL hch
  have l0 : 0 < L := by linarith
  have h1' : j ≤ k + 1 := by omega
  have m0 := hch.m_pos hS A0
  have dA : 0 < A⁻¹ * m := by positivity
  obtain ⟨uI, vI, sI⟩ := hch.rank_mem hS h1' h2
  obtain ⟨m1, m2⟩ := hch.mid j h1' h2
  obtain ⟨sc, -⟩ := H hQ hch j h1 h2
  have uv : uj j ≤ vj j := by linarith
  obtain ⟨n0, -, mu0, -, lu⟩ := sc (uj j) ⟨le_rfl, uv⟩
  obtain ⟨n1, -⟩ := sc ss ⟨by linarith, by linarith⟩
  obtain ⟨n2, -⟩ := sc (vj j) ⟨uv, le_rfl⟩
  have w : (A * B)⁻¹ * S.mu (uj j) ≤ A⁻¹ * m := by
    calc _ ≤ (A * B)⁻¹ * (B * m) := by gcongr
      _ = _ := by field_simp
  have Lu : C * S.L (uj j) ≤ C * B * L := by rw [mul_assoc]; gcongr
  have k1 := abs_le.1 (Hm (uj j) (uj j) ss n0 n1 uI.1 sI.2.le (by linarith))
  have k2 := abs_le.1 (Hm (uj j) ss (vj j) n1 n2 sI.1.le vI.2 (by linarith))
  have k3 := abs_le.1 (Hm (uj j) (uj j) (vj j) n0 n2 uI.1 vI.2 (by linarith))
  have k4 := Hq (uj j) ss n1 uI.1 sI.2 (by linarith)
  have k5 : 0 < c' * S.L (uj j) := mul_pos hc' (hS.L_pos _)
  have k6 := quantile_le_mean hS sI (by linarith : ss < vj j) vI.2
  have z20 : L ^ (-20 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ L1 (by norm_num)
  have k7 := abs_le.1 ((hch.mean j h1' h2).trans (by calc _ ≤ A * 1 := by gcongr
                                                       _ ≤ A * L := by gcongr))
  rw [abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k7.1, k7.2]

/-- the lengths in the end cells are at least a multiple of `√n` -/
theorem end_length : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, S.n ≤ C * S.L 1 ^ 2 ∧ S.n ≤ C * S.L 0 ^ 2 := by
  obtain ⟨C, hC, N₀, -, H⟩ := end_orders
  refine ⟨C, hC, ?_⟩
  filter_upwards [big_valid, eventually_of_large (P := fun S => (N₀ : ℝ) ≤ S.n) ⟨N₀, fun S _ h => by exact_mod_cast h⟩, tendsto_K.eventually_ge_atTop 1] with S hS hn K1
  have hn' : N₀ ≤ S.n := by exact_mod_cast hn
  have n0 := hS.n_pos
  have n1 : (1 : ℝ) ≤ S.n := by have := hS.three_le; exact_mod_cast (by omega : 1 ≤ S.n)
  have key {t y : ℝ} (e : S.pos t = y) (h : lineDensity S.U y ≤ C * (Real.log S.n ^ (3 / 2 : ℝ) / S.n ^ 3)) : S.n ≤ C * S.L t ^ 2 := by
    have q0 := hS.third_pos t
    have q3 := hS.third_cube t
    rw [e] at q3
    have l1 : Real.log S.n ≤ S.n := (Real.log_le_sub_one_of_pos n0).trans (by linarith)
    have l0 : 0 ≤ Real.log S.n := Real.log_nonneg n1
    have r2 : ((S.n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = S.n ^ 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; norm_num
    have r0 : 0 < (S.n : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have k1 : S.third t ^ 3 ≤ C / S.n ^ (3 / 2 : ℝ) := by
      rw [q3]; refine h.trans ?_
      calc _ ≤ C * ((S.n : ℝ) ^ (3 / 2 : ℝ) / S.n ^ 3) := by gcongr
        _ = _ := by rw [← r2]; field_simp
    have k2 : 1 / S.third t ≤ S.L t := by rw [hS.L_eq]; gcongr
    have k3 : S.n * S.third t ^ 2 ≤ C := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by linarith) three_ne_zero).1 ?_
      calc (S.n * S.third t ^ 2) ^ 3 = ((S.n : ℝ) ^ (3 / 2 : ℝ) * S.third t ^ 3) ^ 2 := by rw [mul_pow, mul_pow, r2]; ring
        _ ≤ C ^ 2 := by gcongr; rwa [le_div_iff₀' r0] at k1
        _ ≤ _ := pow_le_pow_right₀ hC (by norm_num)
    calc (S.n : ℝ) = S.n * S.third t ^ 2 * (1 / S.third t) ^ 2 := by field_simp
      _ ≤ C * S.L t ^ 2 := by gcongr
  constructor
  · exact key (hS.pos_high (hS.cut_lt_one (by have := hS.three_le; omega)).le) (H S.U S.p hS.target S.n hn' S.z hS.coordinate.cuts _ _ (.inl ⟨rfl, rfl⟩)).2.2.2.1
  · exact key (hS.pos_low (hS.cut_pos one_pos (by have := hS.three_le; omega)).le) (H S.U S.p hS.target S.n hn' S.z hS.coordinate.cuts _ _ (.inr ⟨rfl, rfl⟩)).2.2.2.1

theorem sq_le_two_pow (N : ℕ) : N ^ 2 ≤ 4 * 2 ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rcases Nat.lt_or_ge N 3 with h | h
    · interval_cases N <;> norm_num
    · rw [pow_succ 2 N]; nlinarith

/-- lines 14423–14432: `λ_k |X_G(s_*) - c_*| = O(1/L)` for `k ≥ J_τ`, and for `s_*` in the first or last cell -/
theorem start_gap {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big,
    ∀ {h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν Γ : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, J ≤ k → h ∈ Icc (1 / 2 : ℝ) 1 → Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) →
      (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas) → Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj →
        ⌈1 / S.τ ^ 2⌉₊ ≤ k ∨ S.cut (S.n - 1) ≤ ss ∨ ss ≤ S.cut 1 → (1 - h) ^ k * |Γ.meas.quantile ss - cs| ≤ C * L⁻¹ := by
  obtain ⟨B, hB, H⟩ := chain_scales hA hR hP
  obtain ⟨D, hD, Hd⟩ := centre_near hA hR hP
  obtain ⟨E, hE, He⟩ := end_length
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have E0 : 0 < E := by linarith
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  set W := B * G with hW
  have W0 : 0 < W := by positivity
  refine ⟨4 * (14 * W + D * W) * W + (14 * W * (E * B ^ 2) ^ 3 * B + D), by positivity, ?_⟩
  filter_upwards [big_cells, H, Hd, He, chain_large A0 (eventually_ge_atTop 1), tendsto_K.eventually_ge_atTop 1] with S hc H Hd He hL K1 h m L cs ss Q ν Γ k J uj vj aj bj hJ hh hΓ hQ hch hcase
  obtain ⟨hS, hc⟩ := hc
  have L1 := hL hch
  have l0 : 0 < L := by linarith
  have m0 := hch.m_pos hS A0
  have dA : 0 < A⁻¹ * m := by positivity
  have t0 := hS.tau_pos
  have n0 := hS.n_pos
  have n1 : (1 : ℝ) ≤ S.n := by have := hS.three_le; exact_mod_cast (by omega : 1 ≤ S.n)
  have hk : k ≤ k + J := by omega
  obtain ⟨uI, vI, sI⟩ := hch.rank_mem hS (by omega : k ≤ k + 1) hk
  obtain ⟨m1, m2⟩ := hch.mid k (by omega) hk
  obtain ⟨sc, hi, -⟩ := H hQ hch k le_rfl hk
  obtain ⟨-, -, -, l1, l2⟩ := sc ss ⟨by linarith, by linarith⟩
  have near := Hd hQ hch k le_rfl hk
  have q0 := hS.third_pos ss
  -- the rough bound
  have θ : ((W * S.n ^ 2)⁻¹) ^ 2 ≤ min ss (1 - ss) := by
    refine le_trans ?_ hi
    rw [hS.mu_eq]
    have k1 := hc.one_le_nq hS ss
    have k2 : (S.n : ℝ)⁻¹ ≤ G * S.third ss := by rw [inv_le_iff_one_le_mul₀ n0]; linarith
    have k3 : ((W * S.n ^ 2)⁻¹) ^ 2 = B⁻¹ ^ 2 * (G⁻¹ ^ 2 * ((S.n : ℝ)⁻¹) ^ 2 * ((S.n : ℝ)⁻¹) ^ 2) := by rw [hW]; field_simp
    have k4 : ((S.n : ℝ)⁻¹) ^ 2 ≤ (S.n : ℝ)⁻¹ := pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ n1) two_ne_zero
    rw [k3]
    gcongr
    calc _ ≤ G⁻¹ ^ 2 * (G * S.third ss) ^ 2 * (S.n : ℝ)⁻¹ := by gcongr
      _ = _ := by field_simp
  obtain ⟨M1, M2⟩ := second_moments hS hΓ
  have g1 := abs_quantile_le Γ sI (by positivity) M1 (by positivity) θ
  have g2 := abs_quantile_le S.P sI (by positivity) M2 (by positivity) θ
  have e1 : 7 / S.τ / (W * S.n ^ 2)⁻¹ = 7 * W * (S.n ^ 2 * S.τ⁻¹) := by field_simp
  rw [e1] at g1 g2
  have gap : |Γ.meas.quantile ss - cs| ≤ 14 * W * (S.n ^ 2 * S.τ⁻¹) + D * L := by
    have : Γ.meas.quantile ss - cs = Γ.meas.quantile ss - S.P.meas.quantile ss + (S.P.meas.quantile ss - cs) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) near)
    linarith
  have h0 : 0 ≤ 1 - h := by linarith [hh.2]
  have h1 : 1 - h ≤ 1 / 2 := by linarith [hh.1]
  have pow {N : ℕ} (hN : N ≤ k) : (1 - h) ^ k ≤ (1 / 2 : ℝ) ^ N :=
    (pow_le_pow_of_le_one h0 (by linarith) hN).trans (pow_le_pow_left₀ h0 h1 N)
  have p1 : 0 ≤ (14 * W * (E * B ^ 2) ^ 3 * B + D) * L⁻¹ := by positivity
  have p2 : 0 ≤ 4 * (14 * W + D * W) * W * L⁻¹ := by positivity
  rw [add_mul]
  rcases hcase with hk1 | hk1
  · -- many steps
    refine le_trans ?_ (le_add_of_nonneg_right p1)
    set N := ⌈1 / S.τ ^ 2⌉₊ with hN
    have N1 : 1 / S.τ ^ 2 ≤ N := Nat.le_ceil _
    have t1 : S.τ ≤ 1 := by
      have := hS.tau_le.trans (min_le_left _ _)
      nlinarith
    have k1 : (1 - h) ^ k ≤ 4 * S.τ ^ 4 := by
      refine (pow hk1).trans ?_
      have a1 : (N : ℝ) ^ 2 ≤ 4 * 2 ^ N := by exact_mod_cast sq_le_two_pow N
      have a2 : (1 / S.τ ^ 2) ^ 2 ≤ 4 * 2 ^ N := (pow_le_pow_left₀ (by positivity) N1 2).trans a1
      have a3 : 1 ≤ 4 * 2 ^ N * S.τ ^ 4 := by
        calc (1 : ℝ) = (1 / S.τ ^ 2) ^ 2 * S.τ ^ 4 := by field_simp
          _ ≤ _ := by gcongr
      rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    have k2 : S.n * S.τ ≤ 1 := by
      have := hS.K_eq
      calc _ ≤ S.K * (S.n * S.τ) := le_mul_of_one_le_left (by positivity) K1
        _ = 1 := this
    have k3 : (S.n : ℝ) ≤ S.τ⁻¹ := by rw [← one_div, le_div_iff₀ t0]; exact k2
    have k4 : L * S.τ ≤ W := by
      have a1 := hc.L_le hS ss
      have a2 : L ≤ B * S.L ss := by rwa [inv_mul_le_iff₀ B0] at l1
      calc _ ≤ B * (G * S.τ⁻¹) * S.τ := by gcongr; exact a2.trans (by gcongr)
        _ = _ := by rw [hW]; field_simp
    have k5 : S.τ ≤ W * L⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ l0]; linarith
    calc _ ≤ 4 * S.τ ^ 4 * (14 * W * (S.τ⁻¹ ^ 2 * S.τ⁻¹) + D * L) := by gcongr; exact gap.trans (by gcongr)
      _ = 4 * (14 * W * S.τ + D * (L * S.τ) * S.τ ^ 3) := by field_simp
      _ ≤ 4 * (14 * W * S.τ + D * W * S.τ) := by gcongr; exact pow_le_of_le_one t0.le t1 three_ne_zero
      _ = 4 * (14 * W + D * W) * S.τ := by ring
      _ ≤ 4 * (14 * W + D * W) * (W * L⁻¹) := by gcongr
      _ = _ := by ring
  · -- the end cells
    refine le_trans ?_ (le_add_of_nonneg_left p2)
    have k1 : (S.n : ℝ) ≤ E * B ^ 2 * L ^ 2 := by
      have : (S.n : ℝ) ≤ E * S.L ss ^ 2 := by
        rcases hk1 with h2 | h2
        · rw [(hS.scales_last h2).2]; exact He.1
        · have e : S.L ss = S.L 0 := by rw [hS.L_eq, hS.L_eq, third, third, hS.pos_low h2, hS.pos_low (hS.cut_pos one_pos (by have := hS.three_le; omega)).le]
          rw [e]; exact He.2
      calc _ ≤ E * S.L ss ^ 2 := this
        _ ≤ E * (B * L) ^ 2 := by have := hS.L_pos ss; gcongr
        _ = _ := by ring
    have k2 : S.τ⁻¹ ≤ B * L * S.n := by
      have a1 := hS.K_eq
      have a2 : S.τ⁻¹ = S.K * S.n := inv_eq_of_mul_eq_one_left (by linarith)
      rw [a2]; gcongr; exact (hS.mu_mul_L_sq ss).2.1.trans l2
    have k3 : (S.n : ℝ) ^ 2 * S.τ⁻¹ ≤ (E * B ^ 2) ^ 3 * B * L ^ 7 := by
      calc _ ≤ (S.n : ℝ) ^ 2 * (B * L * S.n) := by gcongr
        _ = (S.n : ℝ) ^ 3 * (B * L) := by ring
        _ ≤ (E * B ^ 2 * L ^ 2) ^ 3 * (B * L) := by gcongr
        _ = _ := by ring
    have k4 : (1 - h) ^ k ≤ L⁻¹ ^ 10 := (pow hJ).trans (hch.steps.1.trans (by rw [inv_pow]; exact (zpow_neg L 10).le))
    have i1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
    have i0 : 0 < L⁻¹ := by positivity
    calc _ ≤ L⁻¹ ^ 10 * (14 * W * ((E * B ^ 2) ^ 3 * B * L ^ 7) + D * L) := by gcongr; exact gap.trans (by gcongr)
      _ = 14 * W * ((E * B ^ 2) ^ 3 * B) * L⁻¹ ^ 3 + D * L⁻¹ ^ 9 := by field_simp
      _ ≤ 14 * W * ((E * B ^ 2) ^ 3 * B) * L⁻¹ + D * L⁻¹ := by gcongr <;> exact pow_le_of_le_one i0.le i1 (by norm_num)
      _ = _ := by ring

end RankData
end SGF
