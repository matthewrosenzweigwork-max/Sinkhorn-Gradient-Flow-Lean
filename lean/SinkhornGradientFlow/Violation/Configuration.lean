module
public import SinkhornGradientFlow.Violation.CentreBranch
public import SinkhornGradientFlow.Violation.Chain
public import SinkhornGradientFlow.Violation.StepLow

/-! # The configuration of a violation

Manuscript, Appendix B, lines 13920–13947, 14178–14198 and 14654–14698: a violation at time `k + 1` gives the data of Subsection `sc:remote`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the constants of a chain may be relaxed -/
theorem Chain.mono {S : RankData} {A A' c₀ c₀' h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ} (hA : 0 < A) (hAA : A ≤ A')
    (hc : c₀' ≤ c₀) (m0 : 0 < m) (L0 : 0 < L) (H : Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj) : Chain S A' c₀' Q ν h k J m L cs ss uj vj aj bj := by
  have i : A'⁻¹ ≤ A⁻¹ := inv_anti₀ hA hAA
  have A0 : 0 < A' := by linarith
  have im : A'⁻¹ * m ≤ A⁻¹ * m := by gcongr
  refine ⟨H.steps, H.mem, fun j h1 h2 t ht => ?_, fun j h1 h2 => (H.near j h1 h2).trans (by gcongr), fun j h1 h2 => (H.mean j h1 h2).trans (by gcongr),
    fun i h1 h2 j h3 h4 => (H.stay i h1 h2 j h3 h4).trans (by gcongr), fun j h1 h2 => ?_, H.le, H.ranks, H.image, fun j h1 h2 => (H.width j h1 h2).trans (by gcongr),
    H.last.trans (by gcongr)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := H.scales j h1 h2 t ht
    exact ⟨im.trans a1, a2.trans (by gcongr), le_trans (by gcongr) a3, a4.trans (by gcongr)⟩
  · obtain ⟨a1, a2⟩ := H.mid j h1 h2
    exact ⟨by linarith, by linarith⟩

/-- lines 14178–14198 and 14654–14698: the configuration at time `k` of a violation at time `k + 1` -/
theorem exists_cfg : ∃ A c₀ c C ρ₀ : ℝ, 1 ≤ A ∧ 0 < c₀ ∧ 0 < c ∧ 1 ≤ C ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ →
    ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ → ∀ bₑ κ₀ a₀ C₀ : ℝ, 0 < bₑ → bₑ ≤ 2 → 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h →
      ∀ k : ℕ, (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → ((q₀ = Γ ∧ ν = S.P) ∨ ⌈1 / S.τ ^ 2⌉₊ ≤ k) →
        ∀ u v a b : ℝ, Violation S R₀ bₑ κ₀ P₂ H₁ (orbit ν q₀ h (k + 1)).meas u v a b → backSteps S u ≤ k →
          ∃ w : Cfg, w.S = S ∧ w.q = orbit ν q₀ h k ∧ w.ν = ν ∧ w.h = h ∧ w.k = k ∧ ((q₀ = Γ ∧ ν = S.P) → w.q₀ = w.Γ ∧ w.ν = w.S.P) ∧
            w.Ok A c₀ c C R₀ P₂ a₀ C₀ ∧ w.uj (w.k + 1) = u ∧ w.vj (w.k + 1) = v ∧ w.aj (w.k + 1) = a ∧ w.bj (w.k + 1) = b ∧
            w.m = S.mu u ∧ w.L = S.L u ∧ w.cs = S.A u ∧
            ((0 ≤ u ∧ u < S.cut (S.n - 1) ∧ S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a) < v - S.F u ∧ 0 < v - S.F u ∧ v - S.F u ≤ A * w.m * Real.exp (-(c₀ * w.L ^ 2))) ∨
              w.Terminal bₑ κ₀ H₁) := by
  obtain ⟨α₁, hα₁, H1⟩ := chain
  obtain ⟨α₂, hα₂, H2⟩ := centre
  obtain ⟨c, C, A, c₀, ρ₁, hc, hC, hA, hc₀, hρ₁, hρ₁1, H1⟩ := H1 (min α₁ α₂) (by positivity) (min_le_left _ _)
  obtain ⟨ϑ, C', hϑ, hC', H2⟩ := H2 (min α₁ α₂) (by positivity) (min_le_right _ _) c C hc hC
  obtain ⟨c₃, C₃, W, ρ₃, hc₃, hC₃, _, hρ₃, _, H3⟩ := violation_bounds
  refine ⟨A + C₃, min c₀ c₃, c, C', min ρ₁ ρ₃, by linarith, by positivity, hc, hC', by positivity, (min_le_left _ _).trans hρ₁1,
    fun R₀ hR₀ hR P₂ H₁ hH hP bₑ κ₀ a₀ C₀ hb0 hb2 ha => ?_⟩
  filter_upwards [big_valid, H1 R₀ hR₀ (hR.trans (min_le_left _ _)) P₂ H₁ hH hP bₑ κ₀ a₀ C₀ hb0 hb2 ha,
    H2 R₀ hR₀ ((hR.trans (min_le_left _ _)).trans hρ₁1) P₂ (by omega) a₀ C₀ ha,
    H3 R₀ hR₀ (hR.trans (min_le_right _ _)) P₂ H₁ (by omega) (by omega) bₑ κ₀ a₀ C₀ hb0 hb2 ha, violation_end, eventually_L (eventually_ge_atTop (1 + ϑ⁻¹))]
    with S hS H1 H2 H3 He hL Γ q₀ ν h hd k hQ hlate u v a b hv hJ
  obtain ⟨uj, vj, aj, bj, xj, e1, e2, e3, e4, hch, hbr⟩ := H1 Γ q₀ ν h hd k hQ u v a b hv
  obtain ⟨hu, -, -, hsmall⟩ := H3 (orbit ν q₀ h k) ν (hQ k le_rfl) (hd.close k) h hd.step u v a b hv
  have he := He R₀ bₑ κ₀ P₂ H₁ _ u v a b hH hP hv
  have big := hL u
  have iϑ : 0 < ϑ⁻¹ := by positivity
  have m0 := hS.mu_pos u
  have l0 := hS.L_pos u
  have iL : (S.L u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have small : (S.L u)⁻¹ ^ 300 / 2 ≤ ϑ := by
    have a1 : (S.L u)⁻¹ ^ 300 ≤ (S.L u)⁻¹ := pow_le_of_le_one (by positivity) iL (by norm_num)
    have a2 : (S.L u)⁻¹ ≤ ϑ := inv_le_of_inv_le₀ hϑ (by linarith)
    have a3 : 0 < (S.L u)⁻¹ ^ 300 := by positivity
    linarith
  have hb := hbr k le_rfl (by omega)
  have hcen := H2 (orbit ν q₀ h k) ν (hQ k le_rfl) (hd.close k) h hd.step u (uj (k + 1)) (vj (k + 1)) (aj (k + 1)) (bj (k + 1)) (xj k) (aj k) (bj k)
    ⟨hu, by rw [e1, sub_self, abs_zero]; positivity, by rw [e2]; exact he.trans (by gcongr), by rw [e3, e4]; exact hv.1, by rw [e3, e1]; exact hv.2.1, by rw [e4, e2]; exact hv.2.2.1⟩ hb
  refine ⟨⟨S, Γ, q₀, ν, h, k, backSteps S u, S.mu u, S.L u, S.A u, (u + v) / 2, xj k, uj, vj, aj, bj⟩, rfl, rfl, rfl, rfl, rfl, id,
    ⟨hd, hQ, hch.mono (by linarith) (by linarith) (min_le_left _ _) m0 l0, hJ, hlate, hcen⟩, e1, e2, e3, e4, rfl, rfl, rfl, ?_⟩
  obtain ⟨-, -, -, hv⟩ := hv
  rcases hv with ⟨v1, v2, -, v4, -⟩ | ⟨v1, v2, v3, v4⟩
  · obtain ⟨-, s1, s2⟩ := hsmall v2
    refine .inl ⟨v1, v2, v4, s1, s2.trans ?_⟩
    change _ ≤ (A + C₃) * S.mu u * Real.exp (-(min c₀ c₃ * S.L u ^ 2))
    gcongr
    · linarith
    · exact min_le_right _ _
  · subst v1
    exact .inr ⟨⟨e1, e2.trans v2⟩, ⟨rfl, rfl, rfl⟩, by change bj (k + 1) - aj (k + 1) ≤ _; rw [e3, e4]; exact v3, v4⟩

/-- the low test for all laws, without a moment of `q`: the proof of `step_low` does not use it -/
theorem step_low' (a₀ C₀ : ℝ) (ha : 0 < a₀) : ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → b₀ ≤ 1 → S.TestLow b₀ q.meas →
    CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (0 : ℝ) (1 / 2), S.TestLow b₀ (step unitCoeff ν h q).meas := by
  filter_upwards [big_valid, no_first_low ha C₀, big_reflect (no_first_low ha C₀)] with S hS H H' q ν b₀ hb0 hb1 hq hcl h hh
  rcases hh.1.eq_or_lt with rfl | h0
  · have := out_zero q ν; rw [out] at this; rwa [this]
  by_contra hne
  obtain ⟨S', q', hS', hq', a, b, u, v, hab, hw, hu, hv, hu0, hucut, h1, h2⟩ := first_low hS (q := step unitCoeff ν h q) hne
  rcases hq' with ⟨rfl, rfl⟩ | ⟨hr, rfl⟩
  · exact H q ν b₀ hb0 hb1 hq hcl h ⟨h0, hh.2⟩ a b u v hab hw hu hv hu0 hucut h1 h2
  · rw [← out_neg] at hu hv
    exact H' S' hS' hr (negLaw q) (negLaw ν) b₀ hb0 hb1 (hq.neg hS hS' hr) (hcl.neg hS hr) h ⟨h0, hh.2⟩ a b u v hab hw hu hv hu0 hucut h1 h2

end RankData
end SGF
