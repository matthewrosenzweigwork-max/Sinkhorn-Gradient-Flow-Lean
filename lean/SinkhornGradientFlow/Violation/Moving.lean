module
public import SinkhornGradientFlow.Modulus.Modulus
public import SinkhornGradientFlow.Admissible.Big
public import SinkhornGradientFlow.Admissible.Ranks

/-! # Small changes of the ranks `u` and `F(u)`

Manuscript, Appendix B, lines 14343–14349, (sc:nearunit), with the scales and the mean, from (sc:modulus) and (sc:changes-of-mean). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **lines 14343–14349**: ranks within `δ μ(u)` of `u` and `F(u)`: the scales, the errors in `F(u') = v'` and `F₋(v') = u'`, and the mean -/
theorem moving_changes : ∃ B κ : ℝ, 1 ≤ B ∧ 0 < κ ∧ ∀ᶠ S in big, ∀ u ∈ Icc 0 (S.cut (S.n - 1)), ∀ δ : ℝ, 0 < δ → δ ≤ κ → ∀ u' v' : ℝ, 0 ≤ u' → v' ≤ 1 →
    |u' - u| ≤ δ * S.mu u → |v' - S.F u| ≤ δ * S.mu u →
      (∀ t, t = u' ∨ t = v' → B⁻¹ * S.mu u ≤ S.mu t ∧ S.mu t ≤ B * S.mu u ∧ B⁻¹ * S.L u ≤ S.L t ∧ S.L t ≤ B * S.L u) ∧
      |S.F u' - v'| + |S.Fm v' - u'| ≤ B * S.L u ^ 8 * S.mu u * δ ^ (1 / 4 : ℝ) ∧
      |rankMean S.P.meas u' v' - S.A u| ≤ B * √δ * S.L u ∧ u' + B⁻¹ * S.mu u ≤ v' := by
  obtain ⟨A, δ₀, K₁, hδ, hmod⟩ := modulus
  obtain ⟨M, hM, N₃, h3⟩ := rank_shift_orders
  obtain ⟨D, hD, N₄, h4⟩ := exists_change_of_mean 3 (c := (2 * M)⁻¹) (by positivity)
  have c1 := one_le_cellConst
  set G₁ := cellConst ^ (3 + 1) with hG₁
  have G1 : 1 ≤ G₁ := one_le_pow₀ c1
  set G := G₁ ^ 2 with hG
  have G2 : 1 ≤ G := one_le_pow₀ G1
  have G12 : G₁ ≤ G := le_self_pow₀ G1 two_ne_zero
  have G0 : 0 < G := by linarith
  have G10 : 0 < G₁ := by linarith
  set B := G + (|A| * 1 + 1) + (|A| * G₁ ^ 8 * G * G + 1) + 2 * D + 2 * M with hB
  have p1 := abs_nonneg A
  have p2 : 0 ≤ |A| * G₁ ^ 8 * G * G := by positivity
  have B1 : 1 ≤ B := by linarith
  have B0 : 0 < B := by linarith
  refine ⟨B, min (min 1 (2 * cellConst ^ 3)⁻¹ / G) (min (δ₀ / G) (min δ₀ (4 * M)⁻¹)), B1, by positivity, ?_⟩
  filter_upwards [big_cells, eventually_big.2 ⟨K₁, hmod⟩, eventually_of_large ⟨N₃, h3⟩, eventually_of_large ⟨N₄, h4⟩, eventually_L (eventually_ge_atTop 1)]
    with S hS hmod h3 h4 hL u hu δ hδ0 hδk u' v' hu' hv' h1 h2
  obtain ⟨hS, hc⟩ := hS
  have n3 := hS.three_le
  have m0 := hS.mu_pos u
  have l0 := hS.L_pos u
  have L1 := hL u
  have cut1 : S.cut (S.n - 1) < 1 := hS.cut_lt_one (by omega)
  have u1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans cut1.le⟩
  obtain ⟨⟨f1, -⟩, -⟩ := h3 u hu.1 hu.2
  have k1 : δ ≤ min 1 (2 * cellConst ^ 3)⁻¹ / G := hδk.trans (min_le_left _ _)
  have k2 : δ ≤ δ₀ / G := (hδk.trans (min_le_right _ _)).trans (min_le_left _ _)
  have k3 : δ ≤ δ₀ := ((hδk.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have k4 : δ ≤ (4 * M)⁻¹ := ((hδk.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  rw [le_div_iff₀ G0] at k1 k2
  have k5 : δ * G ≤ (2 * cellConst ^ 3)⁻¹ := k1.trans (min_le_right _ _)
  have δG : δ ≤ δ * G := le_mul_of_one_le_right hδ0.le G2
  have δ1 : δ ≤ 1 := δG.trans (k1.trans (min_le_left _ _))
  have e4 : (4 * M)⁻¹ * S.mu u = M⁻¹ * S.mu u / 4 := by rw [mul_inv]; ring
  have k6 : δ * S.mu u ≤ M⁻¹ * S.mu u / 4 := by rw [← e4]; gcongr
  have Mm : 0 < M⁻¹ * S.mu u := by positivity
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  have F1 : S.F u ∈ Icc (0 : ℝ) 1 := (hS.g_F u1).1
  have gap : u' + M⁻¹ * S.mu u / 2 ≤ v' := by linarith
  have u'1 : u' ∈ Icc (0 : ℝ) 1 := ⟨hu', by linarith⟩
  have v'1 : v' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hv'⟩
  have nF := (hS.near_F u1).mono (by norm_num : 1 ≤ 3)
  have n1 : S.Near 1 u u' := hc.near_of_small hS u1 u'1 (δG.trans k5) h1
  have mF : S.mu u ≤ G * S.mu (S.F u) := hc.near_mu hS nF
  have mF' : S.mu (S.F u) ≤ G * S.mu u := hc.near_mu hS nF.symm
  have h2' : |v' - S.F u| ≤ δ * G * S.mu (S.F u) := h2.trans (by rw [mul_assoc]; gcongr)
  have n2 : S.Near 1 (S.F u) v' := hc.near_of_small hS F1 v'1 k5 h2'
  have n3 : S.Near 3 u v' := Near.trans hS (hS.near_F u1) n2
  have n1' := n1.mono (by norm_num : 1 ≤ 3)
  have LF : S.L (S.F u) ≤ G₁ * S.L u := by
    have k := hc.near_len hS nF.symm
    rw [hS.len_eq, hS.len_eq] at k
    exact le_of_mul_le_mul_left (by linarith : S.τ * S.L (S.F u) ≤ S.τ * (G₁ * S.L u)) hS.tau_pos
  have scal (t : ℝ) (hn : S.Near 3 u t) : B⁻¹ * S.mu u ≤ S.mu t ∧ S.mu t ≤ B * S.mu u ∧ B⁻¹ * S.L u ≤ S.L t ∧ S.L t ≤ B * S.L u := by
    have GB : G ≤ B := by linarith
    have t1 : S.mu u ≤ G * S.mu t := hc.near_mu hS hn
    have t2 : S.mu t ≤ G * S.mu u := hc.near_mu hS hn.symm
    have t3 := hc.near_len hS hn
    have t4 := hc.near_len hS hn.symm
    rw [hS.len_eq, hS.len_eq] at t3 t4
    have t5 : S.L u ≤ G₁ * S.L t := le_of_mul_le_mul_left (by linarith : S.τ * S.L u ≤ S.τ * (G₁ * S.L t)) hS.tau_pos
    have t6 : S.L t ≤ G₁ * S.L u := le_of_mul_le_mul_left (by linarith : S.τ * S.L t ≤ S.τ * (G₁ * S.L u)) hS.tau_pos
    have mt := hS.mu_pos t
    have lt := hS.L_pos t
    refine ⟨?_, t2.trans (by gcongr), ?_, t6.trans (by gcongr; exact G12.trans GB)⟩
    · rw [inv_mul_le_iff₀ B0]; exact t1.trans (by gcongr)
    · rw [inv_mul_le_iff₀ B0]; exact t5.trans (by gcongr; exact G12.trans GB)
  have rδ : 0 < δ ^ (1 / 4 : ℝ) := by positivity
  have δr : δ ≤ δ ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hδ0 δ1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have L8 : 1 ≤ S.L u ^ 8 := one_le_pow₀ L1
  have e8 (x : ℝ) : x ^ (8 : ℝ) = x ^ 8 := by norm_num
  refine ⟨fun t ht => ?_, ?_, ?_, ?_⟩
  · rcases ht with rfl | rfl
    · exact scal _ n1'
    · exact scal _ n3
  · have q1 := hmod δ hδ0 k3 u u1 u' u'1 h1
    have q2 := hmod (δ * G) (by positivity) k2 (S.F u) F1 v' v'1 h2'
    rw [e8] at q1 q2
    rw [hS.Fm_F hu.1 hu.2] at q2
    have small : δ * S.mu u ≤ S.L u ^ 8 * S.mu u * δ ^ (1 / 4 : ℝ) := by
      calc δ * S.mu u = 1 * S.mu u * δ := by ring
        _ ≤ _ := by gcongr
    have r1 : |S.F u' - v'| ≤ (|A| * 1 + 1) * (S.L u ^ 8 * S.mu u * δ ^ (1 / 4 : ℝ)) := by
      have s1 : |S.F u' - v'| ≤ |S.F u' - S.F u| + |v' - S.F u| := by rw [abs_sub_comm v']; exact abs_sub_le _ _ _
      have s2 : A * S.L u ^ 8 * S.mu u * δ ^ (1 / 4 : ℝ) ≤ |A| * S.L u ^ 8 * S.mu u * δ ^ (1 / 4 : ℝ) := by gcongr; exact le_abs_self A
      linarith [abs_nonneg (S.Fm u' - S.Fm u)]
    have r2 : |S.Fm v' - u'| ≤ (|A| * G₁ ^ 8 * G * G + 1) * (S.L u ^ 8 * S.mu u * δ ^ (1 / 4 : ℝ)) := by
      have s1 : |S.Fm v' - u'| ≤ |S.Fm v' - u| + |u' - u| := by rw [abs_sub_comm u']; exact abs_sub_le _ _ _
      have Gr : G ^ (1 / 4 : ℝ) ≤ G := by
        have := Real.rpow_le_rpow_of_exponent_le G2 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at this
      have mF0 := hS.mu_pos (S.F u)
      have lF0 := hS.L_pos (S.F u)
      have s2 : A * S.L (S.F u) ^ 8 * S.mu (S.F u) * (δ * G) ^ (1 / 4 : ℝ) ≤ |A| * G₁ ^ 8 * G * G * (S.L u ^ 8 * S.mu u * δ ^ (1 / 4 : ℝ)) := by
        rw [Real.mul_rpow hδ0.le G0.le]
        calc _ ≤ |A| * S.L (S.F u) ^ 8 * S.mu (S.F u) * (δ ^ (1 / 4 : ℝ) * G ^ (1 / 4 : ℝ)) := by gcongr; exact le_abs_self A
          _ ≤ |A| * (G₁ * S.L u) ^ 8 * (G * S.mu u) * (δ ^ (1 / 4 : ℝ) * G) := by gcongr
          _ = _ := by ring
      linarith [abs_nonneg (S.F v' - S.F (S.F u))]
    have r3 : 0 ≤ S.L u ^ 8 * S.mu u * δ ^ (1 / 4 : ℝ) := by positivity
    calc _ ≤ ((|A| * 1 + 1) + (|A| * G₁ ^ 8 * G * G + 1)) * (S.L u ^ 8 * S.mu u * δ ^ (1 / 4 : ℝ)) := by rw [add_mul]; exact add_le_add r1 r2
      _ ≤ B * (S.L u ^ 8 * S.mu u * δ ^ (1 / 4 : ℝ)) := by gcongr; linarith
      _ = _ := by ring
  · have e2 : (2 * M)⁻¹ * S.mu u = M⁻¹ * S.mu u / 2 := by rw [mul_inv]; ring
    have k := h4 u u' v' u (S.F u) δ n1' n3 ((near_self hS u1).mono (by norm_num)) nF (by rw [e2]; linarith) (by rw [e2]; linarith) h1 h2
    have ht := hS.tau_pos
    rw [RankData.A, hS.rankMean_P hu' (by linarith) hv', hS.rankMean_P hu.1 (by linarith) F1.2, ← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    rw [hS.len_eq] at k
    have sq : δ ≤ √δ := by
      have := Real.sq_sqrt hδ0.le
      have s1 : √δ ≤ 1 := Real.sqrt_le_one.2 δ1
      nlinarith [Real.sqrt_nonneg δ]
    refine k.trans ?_
    calc _ ≤ D * (√δ + √δ) * (S.τ * S.L u) := by gcongr
      _ = 2 * D * (√δ * S.L u * S.τ) := by ring
      _ ≤ B * (√δ * S.L u * S.τ) := by gcongr; linarith
      _ = _ := by ring
  · have : B⁻¹ ≤ (2 * M)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_right this m0.le
    rw [mul_inv] at this
    linarith

end RankData
end SGF
