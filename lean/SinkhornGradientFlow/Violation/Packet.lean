module
public import SinkhornGradientFlow.Admissible.Close
public import SinkhornGradientFlow.Violation.Out

/-! # The middle ranks of the output interval

Manuscript, Appendix B, lines 13953–13983: the trimmed ranks, (sc:trim) and (sc:trimtarget). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

theorem volume_sep_ne_top (a b : ℝ) (P : ℝ → Prop) : volume {t ∈ Ioo a b | P t} ≠ ⊤ := by
  have h : {t ∈ Ioo a b | P t} ⊆ Ioo a b := fun t ht => ht.1
  exact ((measure_mono h).trans_lt measure_Ioo_lt_top).ne

theorem volume_real_le (p : ℝ → Prop) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    volume.real {t ∈ Ioo 0 1 | p t} ≤ s + volume.real {t ∈ Ioo s 1 | p t} ∧ volume.real {t ∈ Ioo 0 1 | p t} ≤ volume.real {t ∈ Ioo 0 s | p t} + (1 - s) := by
  have i1 : volume.real (Ioc 0 s) = s := by rw [Real.volume_real_Ioc_of_le hs.1, sub_zero]
  have i2 : volume.real (Ico s 1) = 1 - s := Real.volume_real_Ico_of_le hs.2
  constructor
  · have h1 : {t ∈ Ioo 0 1 | p t} ⊆ Ioc 0 s ∪ {t ∈ Ioo s 1 | p t} := fun t ht => (le_or_gt t s).imp (fun h => ⟨ht.1.1, h⟩) fun h => ⟨⟨h, ht.1.2⟩, ht.2⟩
    calc _ ≤ volume.real (Ioc 0 s ∪ {t ∈ Ioo s 1 | p t}) := measureReal_mono h1 (measure_union_ne_top measure_Ioc_lt_top.ne (volume_sep_ne_top _ _ _))
      _ ≤ _ := (measureReal_union_le _ _).trans (by rw [i1])
  · have h1 : {t ∈ Ioo 0 1 | p t} ⊆ {t ∈ Ioo 0 s | p t} ∪ Ico s 1 := fun t ht => (lt_or_ge t s).imp (fun h => ⟨⟨ht.1.1, h⟩, ht.2⟩) fun h => ⟨h, ht.1.2⟩
    calc _ ≤ volume.real ({t ∈ Ioo 0 s | p t} ∪ Ico s 1) := measureReal_mono h1 (measure_union_ne_top (volume_sep_ne_top _ _ _) measure_Ico_lt_top.ne)
      _ ≤ _ := (measureReal_union_le _ _).trans (by rw [i2])

namespace RankData

/-- `(u', v')` are ranks of positions in `I' = [a, b]` for the law `μ'`, and they differ from `u`, `F(u)` by at most `ϑ μ(u)`, where
`u ≤ s_e`: the ordinary violation, the terminal one, where `u = s_e`, `F(u) = 1`, and the perturbed ranks of l. 13955–13959 -/
structure Packet (S : RankData) (ϑ : ℝ) (μ' : Measure ℝ) (u u' v' a b : ℝ) : Prop where
  rank : u ∈ Icc 0 (S.cut (S.n - 1))
  left : |u' - u| ≤ ϑ * S.mu u
  right : |v' - S.F u| ≤ ϑ * S.mu u
  le : a ≤ b
  lower : μ'.real (Iio a) ≤ u'
  upper : v' ≤ μ'.real (Iic b)

/-- the trimmed ranks `E = [u' + α m, v' - α m]`, l. 13962 -/
@[expose] def trimmed (S : RankData) (α u u' v' : ℝ) : Set ℝ := Icc (u' + α * S.mu u) (v' - α * S.mu u)

theorem Packet.mono {S : RankData} (hS : S.Valid) {ϑ ϑ' : ℝ} (h : ϑ ≤ ϑ') {μ' : Measure ℝ} {u u' v' a b : ℝ} (hp : S.Packet ϑ μ' u u' v' a b) :
    S.Packet ϑ' μ' u u' v' a b := by
  have m := hS.mu_pos u
  exact ⟨hp.rank, hp.left.trans (by gcongr), hp.right.trans (by gcongr), hp.le, hp.lower, hp.upper⟩

theorem Packet.bounds {S : RankData} {ϑ : ℝ} {μ' : Measure ℝ} [IsProbabilityMeasure μ'] {u u' v' a b : ℝ} (hp : S.Packet ϑ μ' u u' v' a b) :
    0 ≤ u' ∧ v' ≤ 1 := ⟨measureReal_nonneg.trans hp.lower, hp.upper.trans measureReal_le_one⟩

/-- **lines 13960–13966**: the trimmed ranks have mass comparable to `m`, contain `s_* = (u+v)/2`, are interior at a fixed level, and have the
scales of `u` -/
theorem middle_ranks : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ C : ℝ, 0 < ϑ ∧ 1 ≤ C ∧ ∀ᶠ S in big,
    ∀ u u' v' : ℝ, u ∈ Icc 0 (S.cut (S.n - 1)) → 0 ≤ u' → v' ≤ 1 → |u' - u| ≤ ϑ * S.mu u → |v' - S.F u| ≤ ϑ * S.mu u →
      C⁻¹ * S.mu u ≤ (v' - α * S.mu u) - (u' + α * S.mu u) ∧ v' - u' ≤ C * S.mu u ∧
      (∀ v, |v - S.F u| ≤ ϑ * S.mu u → (u + v) / 2 ∈ trimmed S α u u' v') ∧
      ∀ s ∈ trimmed S α u u' v', s ∈ Ioo (0 : ℝ) 1 ∧ S.Interior (α / C) s ∧ S.mu s ≤ C * S.mu u ∧ S.mu u ≤ C * S.mu s ∧
        S.L s ≤ C * S.L u ∧ S.L u ≤ C * S.L s := by
  obtain ⟨M, hM, N, h⟩ := exists_moving
  have c1 := one_le_cellConst
  have M0 : 0 < M := by linarith
  refine ⟨(8 * M)⁻¹, by positivity, fun α hα hα' => ⟨α, 2 * M + (cellConst ^ (1 + 1)) ^ 2, hα, by nlinarith [sq_nonneg (cellConst ^ (1 + 1))], ?_⟩⟩
  filter_upwards [big_cells, eventually_of_large ⟨N, h⟩] with S hS h u u' v' hu hu0 hv1 h1 h2
  obtain ⟨hS, hc⟩ := hS
  have h3 := hS.three_le
  set C := 2 * M + (cellConst ^ (1 + 1)) ^ 2 with hC
  have K1 : 1 ≤ cellConst ^ (1 + 1) := one_le_pow₀ c1
  have K2 : cellConst ^ (1 + 1) ≤ (cellConst ^ (1 + 1)) ^ 2 := le_self_pow₀ K1 two_ne_zero
  have C2 : (cellConst ^ (1 + 1)) ^ 2 ≤ C := by linarith
  have C3 : 2 * M ≤ C := by linarith [sq_nonneg (cellConst ^ (1 + 1))]
  have C0 : 0 < C := by linarith
  have m0 := hS.mu_pos u
  obtain ⟨⟨m1, m2⟩, -⟩ := h u hu.1 hu.2
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  have hu1 : u ≤ 1 := hu.2.trans (hS.cut_mem (by omega)).2
  have k1 : 8 * (α * S.mu u) ≤ M⁻¹ * S.mu u := by
    have : 8 * α ≤ M⁻¹ := by rw [mul_inv] at hα'; linarith
    nlinarith
  have k2 : M⁻¹ * S.mu u ≤ M * S.mu u := by gcongr; exact (inv_le_one_of_one_le₀ hM).trans hM
  have k3 : M * S.mu u + M * S.mu u ≤ C * S.mu u := by nlinarith
  have k4 : C⁻¹ * S.mu u ≤ M⁻¹ * S.mu u / 2 := by
    calc C⁻¹ * S.mu u ≤ (2 * M)⁻¹ * S.mu u := by gcongr
      _ = _ := by rw [mul_inv]; ring
  have p := mul_pos hα m0
  refine ⟨by linarith, by linarith, fun v hv => ?_, fun s hs => ?_⟩
  · obtain ⟨c1, c2⟩ := abs_le.1 hv
    exact ⟨by linarith, by linarith⟩
  · have s0 : 0 < s := by linarith [hs.1]
    have s1 : s < 1 := by linarith [hs.2]
    have hn : S.Near 1 u s := hS.near_between (hS.near_F ⟨hu.1, hu1⟩) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have n1 := hc.near_mu hS hn
    have n2 := hc.near_mu hS hn.symm
    have n3 := hc.near_len hS hn
    have n4 := hc.near_len hS hn.symm
    have ht := hS.tau_pos
    rw [hS.len_eq, hS.len_eq, mul_left_comm] at n3 n4
    have n5 := le_of_mul_le_mul_left n3 ht
    have n6 := le_of_mul_le_mul_left n4 ht
    have ms := hS.mu_pos s
    have ls := hS.L_pos s
    have lu := hS.L_pos u
    refine ⟨⟨s0, s1⟩, ?_, n2.trans (by gcongr), n1.trans (by gcongr), n6.trans (by gcongr; linarith), n5.trans (by gcongr; linarith)⟩
    rw [Interior]
    have : α / C * S.mu s ≤ α * S.mu u := by
      calc α / C * S.mu s ≤ α / C * (C * S.mu u) := by gcongr; exact n2.trans (by gcongr)
        _ = _ := by field_simp
    exact this.trans (le_min (by linarith [hs.1]) (by linarith [hs.2]))

/-- **lines 13966–13977, (sc:trim)**: `dist(H(X(s)), I') ≤ h D_tr` on the trimmed ranks -/
theorem trim : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ D : ℝ, 0 < ϑ ∧ 0 < D ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ h ∈ Ioc (0 : ℝ) 1, ∀ u u' v' a b : ℝ, Packet S ϑ (out q ν h) u u' v' a b → ∀ s ∈ trimmed S α u u' v',
      a - h * D ≤ mapH q ν h (q.meas.quantile s) ∧ mapH q ν h (q.meas.quantile s) ≤ b + h * D := by
  obtain ⟨α₀, hα₀, H⟩ := middle_ranks
  obtain ⟨c, B, hc, hB, hsp⟩ := spill
  refine ⟨α₀, hα₀, fun α hα hα' => ?_⟩
  obtain ⟨ϑ, C, hϑ, hC, hm⟩ := H α hα hα'
  have lim : Tendsto (fun D : ℝ => B * C * Real.exp (-c * D ^ 2)) atTop (𝓝 0) := by
    have e : Tendsto (fun D : ℝ => c * D ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).const_mul_atTop hc
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp e).const_mul (B * C)
    rw [mul_zero] at this
    refine this.congr fun D => ?_
    simp only [Function.comp, neg_mul]
  obtain ⟨D, hD, hD0⟩ := ((lim.eventually (gt_mem_nhds hα)).and (eventually_gt_atTop 0)).exists
  refine ⟨ϑ, D, hϑ, hD0, fun a₀ C₀ R₀ ha hR P₂ hP => ?_⟩
  filter_upwards [big_valid, hm, hsp a₀ C₀ R₀ ha hR P₂ hP] with S hS hm hsp q ν b₀ hb ht hcl h hh u u' v' a b hp s hs
  obtain ⟨u0, v1⟩ := hp.bounds
  obtain ⟨-, -, -, hm⟩ := hm u u' v' hp.rank u0 v1 hp.left hp.right
  obtain ⟨s01, -, m1, -⟩ := hm s hs
  have mu0 := hS.mu_pos u
  have key := hsp q ν b₀ hb ht hcl h hh (q.meas.quantile s) s D (isRank_quantile s01) hD0.le
  have small : B * S.mu s * Real.exp (-c * D ^ 2) < α * S.mu u := by
    calc B * S.mu s * Real.exp (-c * D ^ 2) ≤ B * (C * S.mu u) * Real.exp (-c * D ^ 2) := by gcongr
      _ = B * C * Real.exp (-c * D ^ 2) * S.mu u := by ring
      _ < _ := by gcongr
  have s01' := Ioo_subset_Icc_self s01
  constructor
  · by_contra hne
    have hne := not_le.1 hne
    have k1 : 1 - u' ≤ (out q ν h).real (Ici a) := by
      rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]; linarith [hp.lower]
    rw [out_real q ν h measurableSet_Ici] at k1
    have k2 := (volume_real_le (fun t => mapT q ν h (q.meas.quantile t) ∈ Ici a) s01').2
    have k3 : volume.real {t ∈ Ioo 0 s | mapT q ν h (q.meas.quantile t) ∈ Ici a} ≤
        volume.real {t ∈ Ioo 0 s | mapH q ν h (q.meas.quantile s) + h * D ≤ mapT q ν h (q.meas.quantile t)} :=
      measureReal_mono (fun t ht => ⟨ht.1, (by linarith [mem_Ici.1 ht.2] : _ ≤ mapT q ν h (q.meas.quantile t))⟩) (volume_sep_ne_top _ _ _)
    have k4 := measureReal_nonneg (μ := volume) (s := {t ∈ Ioo s 1 | mapT q ν h (q.meas.quantile t) ≤ mapH q ν h (q.meas.quantile s) - h * D})
    linarith [hs.1]
  · by_contra hne
    have hne := not_le.1 hne
    have k1 := hp.upper
    rw [out_real q ν h measurableSet_Iic] at k1
    have k2 := (volume_real_le (fun t => mapT q ν h (q.meas.quantile t) ∈ Iic b) s01').1
    have k3 : volume.real {t ∈ Ioo s 1 | mapT q ν h (q.meas.quantile t) ∈ Iic b} ≤
        volume.real {t ∈ Ioo s 1 | mapT q ν h (q.meas.quantile t) ≤ mapH q ν h (q.meas.quantile s) - h * D} :=
      measureReal_mono (fun t ht => ⟨ht.1, (by linarith [mem_Iic.1 ht.2] : mapT q ν h (q.meas.quantile t) ≤ _)⟩) (volume_sep_ne_top _ _ _)
    have k4 := measureReal_nonneg (μ := volume) (s := {t ∈ Ioo 0 s | mapH q ν h (q.meas.quantile s) + h * D ≤ mapT q ν h (q.meas.quantile t)})
    linarith [hs.2]

/-- **lines 13977–13982, (sc:trimtarget)**: `c_* = mean(u, F(u)) = A(u)` -/
theorem trim_target : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ C : ℝ, 0 < ϑ ∧ 0 < C ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ u u' v' : ℝ, u ∈ Icc 0 (S.cut (S.n - 1)) → 0 ≤ u' → v' ≤ 1 → |u' - u| ≤ ϑ * S.mu u → |v' - S.F u| ≤ ϑ * S.mu u →
      ∀ s ∈ trimmed S α u u' v', |condMean unitCoeff q ν (q.meas.quantile s) - S.A u| ≤ C * S.L u := by
  obtain ⟨α₀, hα₀, H⟩ := middle_ranks
  refine ⟨min α₀ 1, by positivity, fun α hα hα' => ?_⟩
  obtain ⟨ϑ, C, hϑ, hC, hm⟩ := H α hα (hα'.trans (min_le_left _ _))
  have hαC : 0 < α / C := by positivity
  obtain ⟨I, hI, N₁, h1⟩ := interior_means hαC
  obtain ⟨V, hV, N₂, h2⟩ := exists_level hαC
  obtain ⟨M, hM, N₃, h3⟩ := rank_shift_orders
  have c1 := one_le_cellConst
  set G := cellConst ^ (3 + 1) with hG
  have G0 : 0 < G := by positivity
  refine ⟨min ϑ α, 1 + I * C + V * C + (3 + 1) * G + M, by positivity, by positivity, fun a₀ C₀ R₀ ha hR P₂ hP => ?_⟩
  filter_upwards [big_cells, hm, eventually_of_large ⟨N₁, h1⟩, eventually_of_large ⟨N₂, h2⟩, eventually_of_large ⟨N₃, h3⟩,
    close_crossNear hαC one_pos ha C₀ hR hP, eventually_L (eventually_ge_atTop 1)]
    with S hS hm h1 h2 h3 hcn hL q ν b₀ hb ht hcl u u' v' hu hu0 hv1 hl hr s hs
  obtain ⟨hS, hc⟩ := hS
  have hn3 := hS.three_le
  have m0 := hS.mu_pos u
  have hl' := hl.trans (mul_le_mul_of_nonneg_right (min_le_left ϑ α) m0.le)
  have hr' := hr.trans (mul_le_mul_of_nonneg_right (min_le_left ϑ α) m0.le)
  obtain ⟨a1, a2⟩ := abs_le.1 (hl.trans (mul_le_mul_of_nonneg_right (min_le_right ϑ α) m0.le))
  obtain ⟨b1, b2⟩ := abs_le.1 (hr.trans (mul_le_mul_of_nonneg_right (min_le_right ϑ α) m0.le))
  obtain ⟨-, -, -, hm⟩ := hm u u' v' hu hu0 hv1 hl' hr'
  obtain ⟨s01, hi, -, -, l1, -⟩ := hm s hs
  obtain ⟨x1, x2⟩ := hcn q ν b₀ hb ht hcl (q.meas.quantile s) s (isRank_quantile s01) hi
  obtain ⟨⟨-, y1⟩, -, y2⟩ := h1 s hi
  have y3 := (h2 s s01 hi).1
  have hu1 : u ≤ 1 := hu.2.trans (hS.cut_mem (by omega)).2
  have hn : S.Near 3 u s := (hS.near_between (hS.near_F ⟨hu.1, hu1⟩) ⟨by linarith [hs.1], by linarith [hs.2]⟩).mono (by norm_num)
  have y4 := (hc.near_cells hS hn).2
  obtain ⟨-, y5, -⟩ := h3 u hu.1 hu.2
  have ht := hS.tau_pos
  rw [hS.Y_clip] at y5
  have lu := hL u
  have l0 := hS.L_pos u
  -- all in the rescaled units
  have z3 : |S.P.meas.quantile s - S.pos s / S.τ| ≤ V * S.L s := by
    rw [hS.quantile_P s01.1 s01.2, ← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    rw [hS.len_eq] at y3; linarith
  have z4 : |S.pos u / S.τ - S.pos s / S.τ| ≤ (3 + 1) * G * S.L u := by
    rw [← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    rw [hS.len_eq] at y4
    calc _ ≤ _ := y4
      _ = _ := by push_cast; ring
  have e1 : I * S.L s ≤ I * C * S.L u := by rw [mul_assoc]; gcongr
  have e2 : V * S.L s ≤ V * C * S.L u := by rw [mul_assoc]; gcongr
  obtain ⟨p1, p2⟩ := abs_le.1 z3
  obtain ⟨p3, p4⟩ := abs_le.1 z4
  obtain ⟨p5, p6⟩ := abs_le.1 y5
  have : (1 + I * C + V * C + (3 + 1) * G + M) * S.L u = S.L u + I * C * S.L u + V * C * S.L u + (3 + 1) * G * S.L u + M * S.L u := by ring
  rw [this, abs_le]
  constructor <;> linarith

end RankData
end SGF
