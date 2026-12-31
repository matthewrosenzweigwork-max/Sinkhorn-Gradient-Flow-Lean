module
public import SinkhornGradientFlow.Violation.LongForward
public import SinkhornGradientFlow.Violation.Distance

/-! # Reduction to a comparable length

Manuscript, Appendix B, lines 14842–14844, 14872–14894 and 14913–14918. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- lines 14872–14894: a rank whose target position is near the cross mean of a position `|y| ≤ R_τ` is not extreme, if the cross mean is known at one position -/
theorem anchored_rank (N : ℝ) (hN : 0 < N) : ∀ᶠ S in big, ∀ q : PTwo ℝ, ∀ x, |x| ≤ N * S.τ⁻¹ ^ 2 → |condMean unitCoeff q S.P x| ≤ N * S.τ⁻¹ ^ 2 → ∀ y, |y| ≤ 1 / S.τ ^ 10 →
    ∀ s ∈ Ioo (0 : ℝ) 1, |S.P.meas.quantile s - condMean unitCoeff q S.P y| ≤ 1 → Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s := by
  set C := 3 * N + 2 with hC
  have C0 : 0 < C := by positivity
  filter_upwards [big_valid, tendsto_inv_tau.eventually_ge_atTop (203 + 4 * (C + 1) ^ 2)] with S hS hu q x b1 b2 y hy
  have t0 := hS.tau_pos
  set u := S.τ⁻¹ with hu'
  have u1 : 1 ≤ u := by nlinarith [sq_nonneg (C + 1)]
  have u0 : 0 < u := by linarith
  have first : |condMean unitCoeff q S.P y| ≤ C * u ^ 12 := by
    have k := cross_mean_lipschitz hS q x y
    have e : condMean unitCoeff q S.P y = (condMean unitCoeff q S.P y - condMean unitCoeff q S.P x) + condMean unitCoeff q S.P x := by ring
    have hy' : |y| ≤ u ^ 10 := by rwa [one_div, ← inv_pow] at hy
    have d : |y - x| ≤ u ^ 10 + N * u ^ 2 := (abs_sub _ _).trans (add_le_add hy' b1)
    have p1 : u ^ 2 ≤ u ^ 12 := pow_le_pow_right₀ u1 (by norm_num)
    have p2 : u ^ 4 ≤ u ^ 12 := pow_le_pow_right₀ u1 (by norm_num)
    rw [e]
    calc _ ≤ 2 / S.τ ^ 2 * |y - x| + N * u ^ 2 := (abs_add_le _ _).trans (add_le_add k b2)
      _ = 2 * u ^ 2 * |y - x| + N * u ^ 2 := by rw [div_eq_mul_inv, ← inv_pow]
      _ ≤ 2 * u ^ 2 * (u ^ 10 + N * u ^ 2) + N * u ^ 2 := by gcongr
      _ = 2 * u ^ 12 + 2 * N * u ^ 4 + N * u ^ 2 := by ring
      _ ≤ 2 * u ^ 12 + 2 * N * u ^ 12 + N * u ^ 12 := by gcongr
      _ = C * u ^ 12 := by rw [hC]; ring
  intro s hs hY
  set z := S.p.meas.quantile s with hz
  have ez : S.P.meas.quantile s = u * z := by rw [hS.quantile_P hs.1 hs.2, div_eq_mul_inv, mul_comm]
  have z1 : u * |z| ≤ (C + 1) * u ^ 12 := by
    have a1 : |u * z| ≤ 1 + C * u ^ 12 := by
      have e : u * z = (S.P.meas.quantile s - condMean unitCoeff q S.P y) + condMean unitCoeff q S.P y := by rw [ez]; ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add hY first)
    rw [abs_mul, abs_of_pos u0] at a1
    have := one_le_pow₀ (n := 12) u1
    linarith
  have z2 : |z| ≤ (C + 1) * u ^ 11 := by
    refine le_of_mul_le_mul_left (z1.trans (le_of_eq ?_)) u0; ring
  have z3 : z ^ 2 ≤ (C + 1) ^ 2 * u ^ 22 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) z2 2).trans (le_of_eq (by ring))
  rw [← hS.target.real_Ioi_quantile hs]
  refine le_trans (Real.exp_le_exp.2 ?_) (tail_ge hS z)
  rw [one_div, ← inv_pow, neg_le_neg_iff]
  have w1 := one_le_pow₀ (n := 22) u1
  calc _ ≤ (203 + 4 * (C + 1) ^ 2) * u ^ 22 := by linarith
    _ ≤ u * u ^ 22 := by gcongr
    _ = u ^ 23 := by ring
    _ ≤ _ := pow_le_pow_right₀ u1 (by norm_num)

/-- the position `x_k` and the cross mean there, at a time `k ≥ J_τ` -/
theorem late_centre {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∃ N : ℝ, 0 < N ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ⌈1 / S.τ ^ 2⌉₊ ≤ w.k →
      |w.xk| ≤ N * S.τ⁻¹ ^ 2 ∧ |condMean unitCoeff w.q S.P w.xk| ≤ N * S.τ⁻¹ ^ 2 := by
  have A0 : 0 < A := by linarith
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  obtain ⟨B, hB, He⟩ := chain_ends hA
  obtain ⟨_, Cp, _, hCp, Hp⟩ := packet_bounds hA hc₀ hR hP
  obtain ⟨Cl, hCl, Hl⟩ := x_late hA hc₀ hR hP
  set N := 98 + 24 * G + B * G + Cp + Cl + 1 with hN
  have N0 : 0 < N := by positivity
  refine ⟨N, N0, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_cells, He, Hp a₀ C₀ ha, Hl a₀ C₀ ha, cross_transfer a₀ C₀ 0, chain_large A0 (eventually_ge_atTop 1),
    tendsto_K.eventually_ge_atTop 1, tendsto_inv_tau.eventually_ge_atTop (1 + N)] with S hc He Hp Hl Ht hL hK hu w hwS hw hk
  subst hwS
  obtain ⟨hS, hc⟩ := hc
  have t0 := hS.tau_pos
  have L1 := hL hw.chain
  have L0 : 0 < w.L := by linarith
  have Li : w.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have m0 := hw.chain.m_pos hS A0
  have hx := x_mem A0 m0 hw.chain w.k (by omega) (by omega)
  change w.xk ∈ _ at hx
  obtain ⟨-, -, hp⟩ := Hp w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.test hw.chain w.k le_rfl (by omega)
  have b2 := (hp _ hx).2.2
  change |condMean unitCoeff w.q w.ν w.xk - _| ≤ _ at b2
  have b3 := Hl w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.enough hw.test hw.chain (.inl hk)
  change |w.xk - _| ≤ _ at b3
  have b2' : |condMean unitCoeff w.q w.ν w.xk - w.cs| ≤ Cp := b2.trans (mul_le_of_le_one_right hCp.le Li)
  have b3' : |w.xk - w.cs| ≤ Cl := b3.trans (mul_le_of_le_one_right hCl.le Li)
  set u := w.S.τ⁻¹ with hu'
  have u1 : 1 ≤ u := by linarith
  have u0 : 0 < u := by linarith
  have uu : u ≤ u ^ 2 := le_self_pow₀ u1 two_ne_zero
  have u2 : 1 ≤ u ^ 2 := one_le_pow₀ u1
  -- the centre
  have hcs : |w.cs| ≤ (98 + 24 * G + B * G) * u ^ 2 := by
    obtain ⟨-, e1⟩ := He hw.chain w.k (by omega) (by omega)
    rw [hS.Y_clip] at e1
    have e2 := hc.L_le hS (w.uj w.k)
    have e3 := pos_sq_le hS hK (w.uj w.k)
    have Lp := hS.L_pos (w.uj w.k)
    have e4 : |w.S.pos (w.uj w.k)| ≤ 98 + 24 * w.S.L (w.uj w.k) := by
      refine abs_le_of_sq_le_sq (e3.trans ?_) (by positivity)
      nlinarith
    have e5 : w.cs = (w.cs - w.S.pos (w.uj w.k) / w.S.τ) + w.S.pos (w.uj w.k) * u := by rw [div_eq_mul_inv]; ring
    rw [e5]
    calc _ ≤ B * w.S.L (w.uj w.k) + (98 + 24 * w.S.L (w.uj w.k)) * u := by
          refine (abs_add_le _ _).trans (add_le_add e1 ?_)
          rw [abs_mul, abs_of_pos u0]; gcongr
      _ ≤ B * (G * u) + (98 + 24 * (G * u)) * u := by gcongr
      _ = B * G * u + 98 * u + 24 * G * u ^ 2 := by ring
      _ ≤ B * G * u ^ 2 + 98 * u ^ 2 + 24 * G * u ^ 2 := by gcongr
      _ = _ := by ring
  have x1 : |w.xk| ≤ N * u ^ 2 := by
    have e : w.xk = (w.xk - w.cs) + w.cs := by ring
    rw [e]
    calc _ ≤ Cl + (98 + 24 * G + B * G) * u ^ 2 := (abs_add_le _ _).trans (add_le_add b3' hcs)
      _ ≤ Cl * u ^ 2 + (98 + 24 * G + B * G) * u ^ 2 := by gcongr; exact le_mul_of_one_le_right hCl.le u2
      _ = (98 + 24 * G + B * G + Cl) * u ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  have x2 : InRange w.S w.ν w.xk := by
    refine .inr (x1.trans ?_)
    rw [one_div, ← inv_pow]
    calc N * u ^ 2 ≤ u * u ^ 2 := by gcongr; linarith
      _ = u ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ u1 (by norm_num)
  have x3 := Ht w.q w.ν hw.close w.xk x2 0
  rw [pow_zero, inv_one] at x3
  have x4 : |condMean unitCoeff w.q w.S.P w.xk| ≤ N * u ^ 2 := by
    have e : condMean unitCoeff w.q w.S.P w.xk = -(condMean unitCoeff w.q w.ν w.xk - condMean unitCoeff w.q w.S.P w.xk) + (condMean unitCoeff w.q w.ν w.xk - w.cs) + w.cs := by ring
    rw [e]
    calc _ ≤ 1 + Cp + (98 + 24 * G + B * G) * u ^ 2 := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ b2')) hcs)
          rw [abs_neg]; exact x3
      _ ≤ (1 + Cp) * u ^ 2 + (98 + 24 * G + B * G) * u ^ 2 := by gcongr; exact le_mul_of_one_le_right (by positivity) u2
      _ = (98 + 24 * G + B * G + (1 + Cp)) * u ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  exact ⟨x1, x4⟩

/-- the bound for the rank at a time `k ≥ J_τ` -/
theorem late_rank {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ⌈1 / S.τ ^ 2⌉₊ ≤ w.k → ∀ y, |y| ≤ 1 / S.τ ^ 10 →
      ∀ s ∈ Ioo (0 : ℝ) 1, |S.P.meas.quantile s - w.t y| ≤ 1 → Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s := by
  intro a₀ C₀ ha
  obtain ⟨N, N0, H⟩ := late_centre (c := c) (C := C) hA hc₀ hR hP
  filter_upwards [H a₀ C₀ ha, anchored_rank N N0] with S H Ha w hwS hw hk y hy
  subst hwS
  obtain ⟨x1, x4⟩ := H w rfl hw hk
  exact Ha w.q w.xk x1 x4 y hy

/-- lines 14857, 14872: the restriction on the rank holds for the rank of (sc:ys) -/
theorem Cfg.Ok.rank_ok {w : Cfg} {A c₀ c C R₀ a₀ C₀ : ℝ} {P₂ : ℕ} (hw : w.Ok A c₀ c C R₀ P₂ a₀ C₀) {y : ℝ} (hy : w.Range y) {s : ℝ}
    (h : ⌈1 / w.S.τ ^ 2⌉₊ ≤ w.k → |y| ≤ 1 / w.S.τ ^ 10 → Real.exp (-(1 / w.S.τ ^ 30)) ≤ 1 - s) :
    (w.q₀ = w.Γ ∧ w.ν = w.S.P) ∨ Real.exp (-(1 / w.S.τ ^ 30)) ≤ 1 - s := by
  rcases hy with h1 | h1
  · exact .inl h1
  rcases hw.late with h2 | h2
  · exact .inl h2
  · exact .inr (h h2 h1)

/-- **l. 14842–14844 and 14913–14918**: `ℓ ≤ R L`. The contradiction needs `𝖲(y) - y ≥ θ ℓ` with some `θ > 2/3` only, which is used at l. 15030–15036 -/
theorem comparable {A c₀ c C R₀ c₁ C₁ θ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hθ : 2 / 3 < θ) (hθ1 : θ ≤ 1)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∃ R : ℝ, 1 ≤ R ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ θ y l → l ≤ R * w.L := by
  have A0 : 0 < A := by linarith
  have θ0 : 0 < θ := by linarith
  obtain ⟨C₂, hC₂, Ht⟩ := target_rank hA hc₀ hc hC hR h₁ hC₁ θ0 hθ1 hP
  set δ := (3 * θ / 2 - 1) / 3 with hδ
  have δ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨R, hR1, Hf⟩ := long_forward (C₂ := C₂ + C₁) hA hc₀ hc hC hR (by positivity) hP δ δ0
  refine ⟨R, hR1, fun a₀ C₀ ha => ?_⟩
  obtain ⟨cp, _, Hb⟩ := branch_moment (c := c) (C := C) hA hc₀ hR hP
  filter_upwards [Ht 1 one_pos a₀ C₀ ha, Hf a₀ C₀ ha, Hb a₀ C₀ ha, late_rank (c := c) (C := C) hA hc₀ hR hP a₀ C₀ ha,
    rough_distance hA hc₀ hc hC hR h₁ hC₁ θ0 hθ1 hP δ δ0 a₀ C₀ ha, far_large A0 h₁ (eventually_ge_atTop (1 + C₂)), big_valid] with S Ht Hf Hb Hlr Hd Hl hS w hwS hw y l hlong
  subst hwS
  by_contra hne
  push Not at hne
  obtain ⟨x1, x2, m0, L1, -⟩ := Hb w rfl hw y hlong.right
  obtain ⟨-, r0, s1, k1, k2, -, -⟩ := Ht w rfl hw y l hlong
  set s := w.r y + w.dens (w.t y) / l with hs
  have L0 : 0 < w.L := by linarith
  have big := Hl hw.chain l hlong.large
  have l0 : 0 < l := by linarith
  have Li : w.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have p0 : 0 < w.dens (w.t y) / l := div_pos (rdens_pos hS _) l0
  have q1 : C₂ / l ≤ C₂ := div_le_self hC₂.le (by linarith)
  have q2 : C₂ / l ≤ 1 := by rw [div_le_one l0]; linarith
  have v1 : w.vj w.k ≤ w.r y := (hw.chain.ranks w.k (by omega) (by omega)).2.trans (measureReal_mono (Iic_subset_Iic.2 x2))
  have k3 : |w.S.P.meas.quantile s - w.t y| ≤ C₂ / l := (le_add_of_nonneg_left (abs_nonneg _)).trans k1
  have k4 : w.S.P.meas.quantile s - w.cs ≤ l + (C₂ + C₁) := by
    have a1 := (abs_le.1 k3).2
    have a2 := (abs_le.1 hlong.target).2
    have a3 : C₁ * w.L⁻¹ ≤ C₁ := mul_le_of_le_one_right hC₁.le Li
    linarith
  have hsm : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, s1⟩
  have k5 := (Hf w rfl hw l s hne.le (by linarith) s1 k4 (hw.rank_ok hlong.range fun h h' => Hlr w rfl hw h y h' s hsm (k3.trans q2))).2
  have k6 := Hd w rfl hw y l hlong
  have k7 : (θ - δ + θ / 2) * l < (1 + δ) * l := by linarith
  have k8 := lt_of_mul_lt_mul_right k7 l0.le
  rw [hδ] at k8
  linarith

end RankData
end SGF
