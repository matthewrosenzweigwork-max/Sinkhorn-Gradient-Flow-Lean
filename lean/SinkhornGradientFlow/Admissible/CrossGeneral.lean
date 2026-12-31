module
public import SinkhornGradientFlow.Admissible.UnitIntervals
public import SinkhornGradientFlow.RankEstimate.CrossMean
public import SinkhornGradientFlow.RankEstimate.CrossLemma

/-! # Lemma B.1 on the scale of the cells

Manuscript, Appendix B, lines 13705–13738: (sc:Jbound) and the common application of Lemma B.1 in (sc:crossbound) and (sc:denseright). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

theorem rankMean_le_quantile (p : PTwo ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < 1) : rankMean p.meas s t ≤ p.meas.quantile t := by
  rw [rankMean, inv_mul_le_iff₀ (sub_pos.2 hst)]
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hst.le (intervalIntegrable_quantile p ⟨hs, by linarith⟩ ⟨by linarith, ht.le⟩)
    (intervalIntegrable_const (c := p.meas.quantile t)) fun u hu =>
      Measure.monotoneOn_quantile p.meas ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith, ht⟩ hu.2.le
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

theorem abs_pos_sub_mean_le (k : ℕ) {c : ℝ} (hc0 : 0 < c) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ s m : ℝ, S.Near k s (s + m) → c * S.mu s ≤ m → s + m ≤ 1 →
    |rankMean S.p.meas s (s + m) - S.pos s| ≤ C * S.len s := by
  obtain ⟨A, hA, N₁, h1⟩ := exists_moving
  obtain ⟨B, hB, N₂, h2⟩ := exists_change_of_mean (k + 2) (c := min c A⁻¹) (by positivity)
  have c1 := one_le_cellConst
  set Q := ((0 : ℕ) + 1 : ℝ) * (cellConst * (cellConst ^ (0 + 1)) ^ 2) + ((k + 2 : ℕ) + 1) * (cellConst * (cellConst ^ (k + 2 + 1)) ^ 2)
    + (k + 1) * (cellConst * (cellConst ^ (k + 1)) ^ 2) with hQ
  have Q0 : 0 < Q := by positivity
  refine ⟨B * (√Q + Q) + A, by nlinarith [mul_pos (by linarith : 0 < B) (add_pos (Real.sqrt_pos.2 Q0) Q0)], ?_⟩
  filter_upwards [big_cells, eventually_of_large ⟨N₁, h1⟩, eventually_of_large ⟨N₂, h2⟩] with S hc h1 h2 s m hn hm h1'
  obtain ⟨hS, hc⟩ := hc
  have h3 := hS.three_le
  have ms := hS.mu_pos s
  have hs : s ∈ Icc (0 : ℝ) 1 := by obtain ⟨i, j, hi, -⟩ := hn; exact hS.inCell_mem hi
  have ce := hS.cut_mem (j := S.n - 1) (by omega)
  set s' := min s (S.cut (S.n - 1))
  have n0 : S.Near 0 s s' := by
    rcases le_total s (S.cut (S.n - 1)) with h | h
    · rw [show s' = s from min_eq_left h]; exact near_self hS hs
    · rw [show s' = _ from min_eq_right h]
      have hn1 : S.n - 1 + 1 = S.n := by omega
      have c2 : S.cut S.n = 1 := hS.cut_n
      exact ⟨S.n - 1, S.n - 1, ⟨by omega, h, by rw [hn1, c2]; exact hs.2⟩, ⟨by omega, le_rfl, by rw [hn1, c2]; exact ce.2⟩, le_rfl, le_rfl⟩
  have hs' : s' ∈ Icc (0 : ℝ) 1 := hS.inCell_mem n0.symm.choose_spec.choose_spec.1
  have pe : S.pos s' = S.pos s := by
    rcases le_total s (S.cut (S.n - 1)) with h | h
    · rw [show s' = s from min_eq_left h]
    · rw [show s' = _ from min_eq_right h, hS.pos_high h, hS.pos_high le_rfl]
  have te : S.third s' = S.third s := by rw [third, pe, third]
  have me : S.mu s' = S.mu s := by rw [hS.mu_eq, te, hS.mu_eq]
  have le : S.len s' = S.len s := by rw [len, te, len]
  obtain ⟨⟨a1, -⟩, a2, -, -⟩ := h1 s' hs'.1 (min_le_right _ _)
  rw [me] at a1
  rw [pe, le] at a2
  have n1 : S.Near 2 s (S.F s') := (n0.trans hS (hS.near_F hs')).mono (by norm_num)
  have d0 := hc.near_mass_le hS n0
  have d1 := hc.near_mass_le hS n1
  have d2 := hc.near_mass_le hS hn
  have k1 := hc.near_mass_le hS (n1.mono (by omega : 2 ≤ k + 2))
  have e := h2 s s (s + m) s' (S.F s') Q ((near_self hS hs).mono (by omega)) (hn.mono (by omega)) (n0.mono (by omega)) (n1.mono (by omega))
    (by rw [add_sub_cancel_left]; exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ms.le).trans hm)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) ms.le).trans a1)
    (by rw [abs_sub_comm]; refine d0.trans (mul_le_mul_of_nonneg_right ?_ ms.le)
        have : 0 ≤ ((k + 2 : ℕ) + 1) * (cellConst * (cellConst ^ (k + 2 + 1)) ^ 2) + (k + 1) * (cellConst * (cellConst ^ (k + 1)) ^ 2) := by positivity
        rw [hQ]; push_cast at this ⊢; linarith)
    (by
        have e1 := abs_sub_le (s + m) s (S.F s')
        rw [abs_sub_comm s] at e1
        refine e1.trans ((add_le_add d2 k1).trans ?_)
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ ms.le
        have : 0 ≤ ((0 : ℕ) + 1 : ℝ) * (cellConst * (cellConst ^ (0 + 1)) ^ 2) := by positivity
        rw [hQ]; push_cast at this ⊢; linarith)
  have e2 := abs_sub_le (rankMean S.p.meas s (s + m)) (rankMean S.p.meas s' (S.F s')) (S.pos s)
  rw [add_mul]
  linarith

/-- the tangent bound of (sc:Jbound) in the original units -/
theorem expTail_le {S : RankData} (hS : S.Valid) {δ t : ℝ} (hδ : 0 < δ) (h : -(deriv S.U (S.τ * t)) ≤ δ / S.τ / 2) :
    expTail S.P.meas δ t ≤ 2 * (S.τ * lineDensity S.U (S.τ * t)) / δ := by
  have hT := hS.target
  have ht := hS.tau_pos
  set T := S.τ * t with hTd
  set a := δ / S.τ with had
  have ha : 0 < a := by positivity
  have hp := hT.density_pos T
  have e1 : expTail S.P.meas δ t = ∫ y in Ici T, Real.exp (-a * (y - T)) ∂S.p.meas := by
    rw [expTail, show S.P.meas = _ from hS.rescaled, setIntegral_map measurableSet_Ici (by fun_prop) (by fun_prop)]
    have : (fun x => x / S.τ) ⁻¹' Ici t = Ici T := by ext x; simp only [mem_preimage, mem_Ici, hTd]; rw [le_div_iff₀ ht, mul_comm]
    rw [this]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => ?_
    simp only [had, hTd]; congr 1; field_simp
  rw [e1, hT.potential.setIntegral_density measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have i1 : IntegrableOn (fun y => lineDensity S.U T * Real.exp (-(a / 2) * (y - T))) (Ioi T) := by
    have : IntegrableOn _ (Ioi T) volume := (integrableOn_exp_mul_Ioi (a := -(a / 2)) (by linarith) T).const_mul (lineDensity S.U T * Real.exp (a / 2 * T))
    refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp only; rw [mul_assoc, ← Real.exp_add]; ring_nf
  have v1 : ∫ y in Ioi T, lineDensity S.U T * Real.exp (-(a / 2) * (y - T)) = lineDensity S.U T * (2 / a) := by
    have e (y : ℝ) : lineDensity S.U T * Real.exp (-(a / 2) * (y - T)) = lineDensity S.U T * Real.exp (a / 2 * T) * Real.exp (-(a / 2) * y) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    simp_rw [e]
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_assoc]
    congr 1
    rw [neg_div_neg_eq, mul_div_assoc', ← Real.exp_add]
    have : a / 2 * T + -(a / 2) * T = 0 := by ring
    rw [this, Real.exp_zero]; field_simp
  have le (y : ℝ) (hy : y ∈ Ioi T) : Real.exp (-a * (y - T)) * lineDensity S.U y ≤ lineDensity S.U T * Real.exp (-(a / 2) * (y - T)) := by
    rw [hT.density_eq T y, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hp.le
    have k1 := (hT.taylor T y).1
    have k2 : 0 ≤ y - T := sub_nonneg.2 (le_of_lt hy)
    have k3 := mul_le_mul_of_nonneg_right h k2
    nlinarith [sq_nonneg (y - T)]
  calc _ ≤ ∫ y in Ioi T, lineDensity S.U T * Real.exp (-(a / 2) * (y - T)) := by
        refine setIntegral_mono_on (i1.mono' (by have := hT.continuous_density; fun_prop) ?_) i1 measurableSet_Ioi le
        refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hT.density_pos y).le)]
        exact le y hy
    _ = _ := by rw [v1, had]; field_simp

/-- **(sc:Jbound)**, lines 13722–13733, for every `δ ≥ C / L(s)` and all positions up to a rank in a nearby cell -/
theorem exists_Jbound (k : ℕ) {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ s r t δ : ℝ, S.Near k s r → r ∈ Ioo (0 : ℝ) 1 →
    S.pos s - R * S.len s ≤ S.τ * t → S.τ * t ≤ S.p.meas.quantile r → C ≤ δ * S.L s → expTail S.P.meas δ t ≤ C * S.density s / δ := by
  have c1 := one_le_cellConst
  set R' := max R ((k + 1) * cellConst ^ (k + 1))
  have R0 : 0 ≤ R' := le_max_of_le_left hR
  set E := Real.exp (cellConst * R' + (cellConst * R') ^ 2)
  set D := cellConst + 2 * R * cellConst ^ 2
  have hD : 0 < D := by positivity
  refine ⟨2 * E + 2 * (cellConst ^ (k + 1)) ^ 3 + 2 * D, by
    have : 1 ≤ (cellConst ^ (k + 1)) ^ 3 := one_le_pow₀ (one_le_pow₀ c1)
    have := Real.exp_pos (cellConst * R' + (cellConst * R') ^ 2)
    linarith, ?_⟩
  filter_upwards [big_cells] with S hc s r t δ hn hr h1 h2 h3
  obtain ⟨hS, hc⟩ := hc
  have hT := hS.target
  have ht := hS.tau_pos
  have hL := hS.L_pos s
  have hl := hc.len_pos hS s
  have hE : 0 < E := Real.exp_pos _
  have q3 := hS.third_pos s
  have hδ : 0 < δ := by
    by_contra h
    have : δ * S.L s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hL.le
    have : 0 < 2 * E + 2 * (cellConst ^ (k + 1)) ^ 3 + 2 * D := by positivity
    linarith
  -- the slope
  have s1 : -(deriv S.U (S.τ * t)) ≤ δ / S.τ / 2 := by
    have a1 := (hc.near hS hR (s := s) (y := S.pos s - R * S.len s) (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), len])).2
    have a2 := hT.deriv_mono h1
    have a3 := neg_abs_le (deriv S.U (S.pos s - R * S.len s))
    have a4 : D * (S.n * S.third s) ≤ δ / S.τ / 2 := by
      have : (S.n * S.third s) = (S.τ * S.L s)⁻¹ := by rw [hS.tau_mul_L, inv_inv]
      rw [this, div_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 2 * D ≤ δ * S.L s := le_trans (by linarith [show 0 < 2 * E + 2 * (cellConst ^ (k + 1)) ^ 3 by positivity]) h3
      nlinarith
    linarith
  refine (expTail_le hS hδ s1).trans ?_
  rw [hS.density_eq]
  -- the density
  have d1 : lineDensity S.U (S.τ * t) ≤ (E + (cellConst ^ (k + 1)) ^ 3) * S.third s ^ 3 := by
    rcases le_or_gt (S.τ * t) (S.pos s + R' * S.len s) with h | h
    · have := (hc.near_density hS R0 (s := s) (y := S.τ * t) (by
        rw [abs_le]
        constructor
        · have : R * S.len s ≤ R' * S.len s := by gcongr; exact le_max_left _ _
          rw [← len]; linarith
        · rw [← len]; linarith)).1
      refine this.trans ?_
      gcongr
      have : 0 ≤ (cellConst ^ (k + 1)) ^ 3 := by positivity
      linarith
    · obtain ⟨b1, b2⟩ := hc.near_cells hS hn
      have b3 := (abs_le.1 b2).1
      have b4 : ((k : ℝ) + 1) * cellConst ^ (k + 1) * S.len s ≤ R' * S.len s := by gcongr; exact le_max_right _ _
      have b5 : S.pos r < S.p.meas.quantile r := by linarith
      have h3 := hS.three_le
      have b6 : S.cut (S.n - 1) ≤ r := by
        by_contra hne
        rcases le_total (S.cut 1) r with a | a
        · rw [hS.pos_eq a (not_le.1 hne).le] at b5; exact lt_irrefl _ b5
        · have := hS.quantile_mono hr ⟨hS.cut_pos one_pos (by omega), hS.cut_lt_one (by omega)⟩ a
          rw [hS.quantile_cut one_pos (by omega), ← hS.pos_low a] at this
          linarith
      have b7 := hS.pos_high b6
      have b8 := hc.last
      have b9 : lineDensity S.U (S.τ * t) ≤ lineDensity S.U (S.pos r) := hT.density_antitone (by rw [b7]; linarith) (by linarith)
      rw [← hS.third_cube] at b9
      have q4 := hS.third_pos r
      calc _ ≤ S.third r ^ 3 := b9
        _ ≤ (cellConst ^ (k + 1) * S.third s) ^ 3 := by gcongr; exact (hc.near_cells hS hn.symm).1
        _ = (cellConst ^ (k + 1)) ^ 3 * S.third s ^ 3 := by ring
        _ ≤ _ := by gcongr; linarith
  calc _ ≤ 2 * (S.τ * ((E + (cellConst ^ (k + 1)) ^ 3) * S.third s ^ 3)) / δ := by gcongr
    _ = (2 * E + 2 * (cellConst ^ (k + 1)) ^ 3) * (S.τ * S.third s ^ 3) / δ := by ring
    _ ≤ _ := by
        have : 2 * E + 2 * (cellConst ^ (k + 1)) ^ 3 ≤ 2 * E + 2 * (cellConst ^ (k + 1)) ^ 3 + 2 * D := by linarith
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hδ.le

/-- Lemma B.1 with `Δ ≥ C / L(s)` and `m ≥ c μ(s)`, for `s + m` in a nearby cell -/
theorem cross_general (k : ℕ) {c : ℝ} (hc0 : 0 < c) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ (q : PTwo ℝ) (x s Δ m : ℝ), IsRank q.meas x s → S.Near k s (s + m) →
    c * S.mu s ≤ m → s + m ≤ 1 → C ≤ Δ * S.L s → q.meas.real (Iic (x + Δ)) ≤ s + m →
    condMean unitCoeff q S.P x ≤ rankMean S.P.meas s (s + m) + C / (Δ * √(Δ * S.L s)) := by
  obtain ⟨c₀, h0, H⟩ := cross_mean_bound
  obtain ⟨R, hR, h1⟩ := abs_pos_sub_mean_le k hc0
  obtain ⟨J, hJ, h2⟩ := exists_Jbound k (R := R) (by linarith)
  set C := 2 * J + 2 * J / (c₀ ^ 2 * c) + 8 * √(2 * J / c) with hC
  have e1 : 0 ≤ 2 * J / (c₀ ^ 2 * c) := by positivity
  have e2 : 0 ≤ 8 * √(2 * J / c) := by positivity
  refine ⟨C, by linarith, ?_⟩
  filter_upwards [big_cells, h1, h2] with S hc h1 h2 q x s Δ m hx hn hm hm1 hΔL hq
  obtain ⟨hS, hc⟩ := hc
  have ms := hS.mu_pos s
  have ht := hS.tau_pos
  have hL := hS.L_pos s
  have hm0 : 0 < m := (by positivity : 0 < c * S.mu s).trans_le hm
  have hΔ : 0 < Δ := by
    by_contra h
    have : Δ * S.L s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hL.le
    linarith
  have htp : 0 < Δ * √(Δ * S.L s) := by positivity
  obtain ⟨-, B1⟩ := H S.U S.p hS.target S.τ ht hS.tau_le S.P q hS.rescaled
  obtain ⟨B1, B2⟩ := B1 x s Δ m hx.1 hx.2 hΔ hm0 (by linarith) (by linarith)
  rcases (by linarith : m ≤ 1 - s).eq_or_lt with e | e
  · exact (B1 e).trans (le_add_of_nonneg_right (by positivity))
  rcases le_or_gt (condMean unitCoeff q S.P x) (rankMean S.P.meas s (s + m)) with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  set a := rankMean S.P.meas s (s + m)
  have hs0 := hx.mem.1
  have ha : S.τ * a = rankMean S.p.meas s (s + m) := by
    rw [show a = _ from hS.rankMean_P hs0 (by linarith) hm1]; field_simp
  have hmem : s + m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hY : S.τ * S.P.meas.quantile (s + m) = S.p.meas.quantile (s + m) := by
    rw [hS.quantile_P (by linarith) (by linarith)]; field_simp
  have ha' : S.pos s - R * S.len s ≤ S.τ * a := by
    have := (abs_le.1 (h1 s m hn hm hm1)).1
    rw [ha]; linarith
  have dens : S.density s = S.mu s / S.L s := by rw [RankData.mu]; field_simp
  have J1 (t δ : ℝ) (t1 : a ≤ t) (t2 : t ≤ S.P.meas.quantile (s + m)) (hδ : J ≤ δ * S.L s) : expTail S.P.meas δ t ≤ J * S.mu s / (δ * S.L s) := by
    refine (h2 s (s + m) t δ hn hmem (ha'.trans (by gcongr)) (by rw [← hY]; gcongr) hδ).trans (le_of_eq ?_)
    rw [dens]; field_simp
  have mm : S.mu s ≤ m / c := by rw [le_div_iff₀ hc0]; linarith
  have aY : a ≤ S.P.meas.quantile (s + m) := by
    rw [← mul_le_mul_iff_right₀ ht, ha, hY]
    exact rankMean_le_quantile S.p hs0 (by linarith) hmem.2
  rcases B2 e h with b | ⟨t, ht', b⟩
  · exfalso
    have b' : c₀ ^ 2 * m ≤ J * S.mu s / (Δ * S.L s) := b.trans (J1 a Δ le_rfl aY (by linarith))
    rw [le_div_iff₀ (by positivity)] at b'
    have b2 : J * S.mu s ≤ J * (m / c) := by gcongr
    have b3 : 2 * J / (c₀ ^ 2 * c) ≤ Δ * S.L s := by linarith
    have b4 := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ c₀ ^ 2 * m)
    have b5 : c₀ ^ 2 * m * (2 * J / (c₀ ^ 2 * c)) = 2 * (J * (m / c)) := by field_simp
    have : 0 < J * (m / c) := by positivity
    linarith
  · have b1 : expTail S.P.meas (Δ / 2) t / m ≤ 2 * J / c / (Δ * S.L s) := by
      have b2 := J1 t (Δ / 2) ht'.1 ht'.2 (by linarith)
      rw [div_le_iff₀ hm0]
      calc _ ≤ _ := b2
        _ ≤ J * (m / c) / (Δ / 2 * S.L s) := by gcongr
        _ = _ := by field_simp
    have b3 : √(expTail S.P.meas (Δ / 2) t / m) ≤ √(2 * J / c) / √(Δ * S.L s) := by
      rw [← Real.sqrt_div (by positivity)]; exact Real.sqrt_le_sqrt b1
    have b4 : 8 / Δ * √(expTail S.P.meas (Δ / 2) t / m) ≤ C / (Δ * √(Δ * S.L s)) := by
      calc _ ≤ 8 / Δ * (√(2 * J / c) / √(Δ * S.L s)) := by gcongr
        _ = 8 * √(2 * J / c) / (Δ * √(Δ * S.L s)) := by field_simp
        _ ≤ _ := by gcongr; linarith
    have b' : condMean unitCoeff q S.P x - a ≤ 8 / Δ * √(expTail S.P.meas (Δ / 2) t / m) := b
    linarith

end RankData
end SGF
