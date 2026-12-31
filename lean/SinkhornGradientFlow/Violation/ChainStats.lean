module
public import SinkhornGradientFlow.Violation.FarStats

/-! # The statistics of the target in terms of the chain

Manuscript, Appendix B, lines 14784–14788, (sc:stats), with both logarithms on both sides. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- two comparable positive numbers have a bounded log ratio -/
theorem abs_log_div_le {x y K : ℝ} (hx : 0 < x) (hy : 0 < y) (hK : 0 < K) (h1 : x ≤ K * y) (h2 : y ≤ K * x) : |Real.log (x / y)| ≤ Real.log K := by
  rw [abs_le]
  constructor
  · rw [← Real.log_inv]
    refine Real.log_le_log (inv_pos.2 hK) ?_
    rw [inv_eq_one_div, div_le_div_iff₀ hK hy]; linarith
  · refine Real.log_le_log (by positivity) ?_
    rwa [div_le_iff₀ hy]

/-- N350, l. 14784-14788, (sc:stats): both logarithms at `t`, on both sides, with `m`, `L`, `c_*` of the chain, and the bound `o(ℓ²)` for
`ℓ ≥ c₁ L`, `|t - c_*| ≤ D ℓ` -/
theorem chain_stats {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    (∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj →
      ∀ t : ℝ, |Real.log (S.τ * lineDensity S.U (S.τ * t) / (m / L))| + |Real.log (S.mu (S.P.meas.real (Iic t)) / m)| ≤
        C * (1 + |t - cs| / L + S.τ ^ 2 * (t - cs) ^ 2)) ∧
    ∀ c₁ D : ℝ, 0 < c₁ → 0 < D → ∀ ε > 0, ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ},
      Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ t l : ℝ, c₁ * L ≤ l → |t - cs| ≤ D * l →
        C * (1 + |t - cs| / L + S.τ ^ 2 * (t - cs) ^ 2) ≤ ε * l ^ 2 := by
  have A0 : 0 < A := by linarith
  obtain ⟨B, hB, He⟩ := chain_ends hA
  obtain ⟨C, hC, Ht⟩ := target_stats hB.le
  have lA : 0 ≤ Real.log (A ^ 2) := Real.log_nonneg (one_le_pow₀ hA)
  set E := C * A + 2 * Real.log (A ^ 2) with hE
  have E0 : 0 < E := by positivity
  refine ⟨E, E0, ?_, fun c₁ D h₁ hD ε hε => ?_⟩
  · filter_upwards [big_valid, He, Ht, chain_large A0 (eventually_ge_atTop 1)] with S hS He Ht hL c₀ h m L cs ss Q ν k J uj vj aj bj hc t
    have L1 := hL hc
    have L0 : 0 < L := by linarith
    have m0 := hc.m_pos hS A0
    have t0 := hS.tau_pos
    obtain ⟨m1, m2, L2, L3⟩ := hc.scales k (by omega) (by omega) _ (.inl rfl)
    obtain ⟨-, e1⟩ := He hc k (by omega) (by omega)
    have mem := (hc.rank_mem hS (by omega : k ≤ k + 1) (by omega)).1
    set s₀ := uj k
    have L4 := hS.L_pos s₀
    have m4 := hS.mu_pos s₀
    have e2 : |S.τ * cs - S.pos s₀| ≤ B * S.len s₀ := by
      rw [hS.Y_clip] at e1
      have : S.τ * cs - S.pos s₀ = S.τ * (cs - S.pos s₀ / S.τ) := by field_simp
      rw [this, abs_mul, abs_of_pos t0, hS.len_eq]
      calc _ ≤ S.τ * (B * S.L s₀) := by gcongr
        _ = _ := by ring
    have k2 := (Ht s₀ mem cs e2 t).2
    have iL : (S.L s₀)⁻¹ ≤ A * L⁻¹ := by
      have := inv_anti₀ (by positivity) L2
      rwa [mul_inv, inv_inv] at this
    have T0 := abs_nonneg (t - cs)
    have k3 : C * (1 + |t - cs| / S.L s₀ + S.τ ^ 2 * (t - cs) ^ 2) ≤ C * A * (1 + |t - cs| / L + S.τ ^ 2 * (t - cs) ^ 2) := by
      have b1 : |t - cs| / S.L s₀ ≤ A * (|t - cs| / L) := by
        rw [div_eq_mul_inv]
        calc _ ≤ |t - cs| * (A * L⁻¹) := by gcongr
          _ = _ := by ring
      have b2 : 0 ≤ S.τ ^ 2 * (t - cs) ^ 2 := by positivity
      rw [mul_assoc]
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.2 hA) b2]
    have pp : 0 < S.τ * lineDensity S.U (S.τ * t) := rdens_pos hS t
    have pr := hS.mu_pos (S.P.meas.real (Iic t))
    have r0 : 0 < S.mu s₀ / S.L s₀ := div_pos m4 L4
    have q0 : 0 < m / L := div_pos m0 L0
    have A2 : 0 < A ^ 2 := by positivity
    have AA : A ≤ A ^ 2 := le_self_pow₀ hA two_ne_zero
    have r1 : S.mu s₀ / S.L s₀ ≤ A ^ 2 * (m / L) := by
      calc _ ≤ A * m / (A⁻¹ * L) := by gcongr
        _ = _ := by field_simp
    have r2 : m / L ≤ A ^ 2 * (S.mu s₀ / S.L s₀) := by
      calc _ = A ^ 2 * (A⁻¹ * m / (A * L)) := by field_simp
        _ ≤ _ := by gcongr
    have r3 : S.mu s₀ ≤ A ^ 2 * m := m2.trans (by gcongr)
    have r4 : m ≤ A ^ 2 * S.mu s₀ := by
      rw [inv_mul_le_iff₀ A0] at m1
      exact m1.trans (by gcongr)
    have a1 := abs_log_div_le r0 q0 A2 r1 r2
    have a2 := abs_log_div_le m4 m0 A2 r3 r4
    have s1 : Real.log (S.τ * lineDensity S.U (S.τ * t) / (m / L)) =
        Real.log (S.τ * lineDensity S.U (S.τ * t) / (S.mu s₀ / S.L s₀)) + Real.log (S.mu s₀ / S.L s₀ / (m / L)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have s2 : Real.log (S.mu (S.P.meas.real (Iic t)) / m) = Real.log (S.mu (S.P.meas.real (Iic t)) / S.mu s₀) + Real.log (S.mu s₀ / m) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    rw [s1, s2]
    have one : 1 ≤ 1 + |t - cs| / L + S.τ ^ 2 * (t - cs) ^ 2 := by
      have b1 : 0 ≤ |t - cs| / L := by positivity
      have b2 : 0 ≤ S.τ ^ 2 * (t - cs) ^ 2 := by positivity
      linarith
    have b3 : 2 * Real.log (A ^ 2) ≤ 2 * Real.log (A ^ 2) * (1 + |t - cs| / L + S.τ ^ 2 * (t - cs) ^ 2) := le_mul_of_one_le_right (by positivity) one
    rw [hE, add_mul]
    have c1 := abs_add_le (Real.log (S.τ * lineDensity S.U (S.τ * t) / (S.mu s₀ / S.L s₀))) (Real.log (S.mu s₀ / S.L s₀ / (m / L)))
    have c2 := abs_add_le (Real.log (S.mu (S.P.meas.real (Iic t)) / S.mu s₀)) (Real.log (S.mu s₀ / m))
    linarith
  · filter_upwards [big_valid, chain_large A0 (eventually_ge_atTop (1 + (c₁⁻¹) ^ 2 + 2 * (E * (1 + D)) / ε)),
      tendsto_inv_tau.eventually_ge_atTop (1 + 2 * (E * D ^ 2) / ε)] with S hS hL hu c₀ h m L cs ss Q ν k J uj vj aj bj hc t l hl ht
    have big := hL hc
    have t0 := hS.tau_pos
    have p1 : 0 < 2 * (E * (1 + D)) / ε := by positivity
    have p2 : 0 < 2 * (E * D ^ 2) / ε := by positivity
    have L1 : 1 ≤ L := by nlinarith [sq_nonneg c₁⁻¹]
    have L0 : 0 < L := by linarith
    have l0 : 0 < l := (by positivity : 0 < c₁ * L).trans_le hl
    have lL : L ≤ l ^ 2 := by
      have a1 : c₁⁻¹ ^ 2 ≤ L := by linarith
      calc L = c₁ ^ 2 * (c₁⁻¹ ^ 2 * L) := by field_simp
        _ ≤ c₁ ^ 2 * (L * L) := by gcongr
        _ = (c₁ * L) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have l1 : 1 ≤ l := by nlinarith
    have τ1 : S.τ ≤ 1 := by
      have : 1 ≤ S.τ⁻¹ := by linarith
      exact (one_le_inv₀ t0).1 this
    have T0 := abs_nonneg (t - cs)
    have f1 : E * (1 + D) * L⁻¹ ≤ ε / 2 := by
      have : 2 * (E * (1 + D)) / ε ≤ L := by nlinarith [sq_nonneg c₁⁻¹]
      rw [div_le_iff₀ hε] at this
      rw [← div_eq_mul_inv, div_le_iff₀ L0]; linarith
    have f2 : E * D ^ 2 * S.τ ^ 2 ≤ ε / 2 := by
      have : 2 * (E * D ^ 2) / ε ≤ S.τ⁻¹ := by linarith
      rw [div_le_iff₀ hε, inv_mul_eq_div, le_div_iff₀ t0] at this
      have a1 : S.τ ^ 2 ≤ S.τ := by nlinarith
      calc _ ≤ E * D ^ 2 * S.τ := by gcongr
        _ ≤ _ := by linarith
    have b1 : |t - cs| / L ≤ D * L⁻¹ * l ^ 2 := by
      rw [div_eq_mul_inv]
      calc _ ≤ D * l * L⁻¹ := by gcongr
        _ = D * L⁻¹ * (l * 1) := by ring
        _ ≤ D * L⁻¹ * (l * l) := by gcongr
        _ = _ := by ring
    have b2 : (t - cs) ^ 2 ≤ D ^ 2 * l ^ 2 := by rw [← sq_abs, ← mul_pow]; gcongr
    have b3 : 1 ≤ L⁻¹ * l ^ 2 := by rw [← inv_mul_cancel₀ L0.ne']; gcongr
    calc _ ≤ E * (L⁻¹ * l ^ 2 + D * L⁻¹ * l ^ 2 + S.τ ^ 2 * (D ^ 2 * l ^ 2)) := by gcongr
      _ = (E * (1 + D) * L⁻¹ + E * D ^ 2 * S.τ ^ 2) * l ^ 2 := by ring
      _ ≤ (ε / 2 + ε / 2) * l ^ 2 := by gcongr
      _ = _ := by ring

end RankData
end SGF
