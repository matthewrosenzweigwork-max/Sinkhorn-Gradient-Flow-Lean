module
public import SinkhornGradientFlow.Violation.RoughQuantile
import SinkhornGradientFlow.Flow.ScalarDelay

/-! # Iterating back from a coarse bound

Manuscript, Appendix B, lines 14410–14439 and 14632–14650: (sc:xposition) and (sc:sharpquant) at time `k` from a bound `|X_{k-J}(s) - X̄_{k-J}(s)| ≤ D L(s)`
at time `k - J`, for the ranks interior at some level. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- iteration of `x_{j+1} ≤ θ x_j + e`, `θ ≤ 1/2` -/
theorem iterate_bound {θ e : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (he : 0 ≤ e) {E : ℕ → ℝ} {J : ℕ} (h : ∀ i < J, E i ≤ θ * E (i + 1) + e) : E 0 ≤ θ ^ J * E J + 2 * e := by
  have k : ∀ i ≤ J, E 0 ≤ θ ^ i * E i + 2 * (1 - (1 / 2) ^ i) * e := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have a1 := mul_le_mul_of_nonneg_left (h i (by omega)) (pow_nonneg h0 i)
      have a2 : θ ^ i * e ≤ (1 / 2) ^ i * e := by gcongr
      have a3 := ih (by omega)
      have a4 : θ ^ i * (θ * E (i + 1) + e) = θ ^ (i + 1) * E (i + 1) + θ ^ i * e := by ring
      have a5 : 2 * (1 - (1 / 2 : ℝ) ^ (i + 1)) * e = 2 * (1 - (1 / 2) ^ i) * e + (1 / 2) ^ i * e := by ring
      rw [a5]; linarith
  have a6 : 0 ≤ (1 / 2 : ℝ) ^ J * e := by positivity
  linarith [k J le_rfl]

/-- the Gaussian quantiles increase at most in proportion to the quantiles of the target, (sc:gausslip) -/
theorem gaussian_increment_le : ∃ C : ℝ, 0 < C ∧ ∀ S : RankData, S.Valid → ∀ Γ : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) →
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s ≤ t →
    Γ.meas.quantile t - Γ.meas.quantile s ≤ C * (S.P.meas.quantile t - S.P.meas.quantile s) := by
  obtain ⟨c, C, hc, h⟩ := quantile_derivatives
  refine ⟨max C 1, by positivity, fun S hS Γ hΓ s hs t ht hst => ?_⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : PTwo ℝ, γ.meas = gaussianReal 0 1 := exists_standard_line
  have ht0 := hS.tau_pos
  have e {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : Γ.meas.quantile u = S.τ⁻¹ * γ.meas.quantile u := by
    rw [hΓ, ← hγ, Measure.quantile_map_of_monotone (g := fun x => x / S.τ) (fun x y hxy => by simp only; gcongr) (by fun_prop) hu.1 hu.2, div_eq_inv_mul]
  have hd := h S.U S.p S.P γ S.τ hS.target ht0 hS.rescaled hγ
  have hm : MonotoneOn (fun u => max C 1 * S.P.meas.quantile u - S.τ⁻¹ * γ.meas.quantile u) (Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) (fun u hu => ?_) (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨d1, a, d2, -⟩ := hd u hu
      exact ((d1.const_mul _).sub d2).continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hu
      obtain ⟨d1, a, d2, -⟩ := hd u hu
      exact ((d1.const_mul _).sub d2).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hu
      obtain ⟨d1, a, d2, -, d3⟩ := hd u hu
      have := ((d1.const_mul (max C 1)).sub d2).deriv
      simp only [Pi.sub_def] at this
      have p : 0 < (S.τ * lineDensity S.U (S.p.meas.quantile u))⁻¹ := by have := hS.target.density_pos (S.p.meas.quantile u); positivity
      have k := mul_le_mul_of_nonneg_right (le_max_left C 1) p.le
      rw [this]; linarith
  have := hm hs ht hst
  rw [e hs, e ht]
  simp only at this
  linarith

/-- lines 14410–14422 from the coarse bound at time `k - J` -/
theorem x_position_coarse {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ), J ≤ k →
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj →
        (∀ s, S.Interior α₁ s → |(orbit ν q₀ h (k - J)).meas.quantile s - barX S Γ h (k - J) s| ≤ D * S.L s) →
          |(orbit ν q₀ h k).meas.quantile ss - (1 - h) ^ k * Γ.meas.quantile ss - (1 - (1 - h) ^ k) * cs| ≤ C * L⁻¹ := by
  have A0 : 0 < A := by linarith
  obtain ⟨B, hB, H⟩ := chain_scales hA hR hP
  have B0 : 0 < B := by linarith
  obtain ⟨E, hE, He⟩ := centre_near hA hR hP
  obtain ⟨C, hC, Hr⟩ := recurrence hA hc hR hP
  refine ⟨B⁻¹ ^ 2, by positivity, fun D hD => ⟨D * B + E + 2 * C, by positivity, fun a₀ C₀ ha => ?_⟩⟩
  filter_upwards [big_valid, H, He, Hr a₀ C₀ ha, chain_large A0 (eventually_ge_atTop 1)] with S hS H He Hr hL Γ q₀ ν h hd k J m L cs ss uj vj aj bj hJ hQ hch coarse
  have L1 := hL hch
  have l0 : 0 < L := by linarith
  have m0 := hch.m_pos hS A0
  have dA : 0 < A⁻¹ * m := by positivity
  have hh := hd.step
  have h0 : 0 ≤ 1 - h := by linarith [hh.2]
  have h1 : 1 - h ≤ 1 / 2 := by linarith [hh.1]
  have hk : k ≤ (k - J) + J := by omega
  obtain ⟨m1, m2⟩ := hch.mid (k - J) (by omega) hk
  obtain ⟨sc, hi, -⟩ := H hQ hch (k - J) (by omega) hk
  obtain ⟨-, -, -, -, l2⟩ := sc ss ⟨by linarith, by linarith⟩
  have near := He hQ hch (k - J) (by omega) hk
  have k1 := coarse ss hi
  set lam := (1 - h) ^ (k - J) with hlam
  have lam0 : 0 ≤ lam := pow_nonneg h0 _
  have lam1 : lam ≤ 1 := pow_le_one₀ h0 (by linarith)
  -- the start
  have start : |(orbit ν q₀ h (k - J)).meas.quantile ss - cs - lam * (Γ.meas.quantile ss - cs)| ≤ (D * B + E) * L := by
    have e : (orbit ν q₀ h (k - J)).meas.quantile ss - cs - lam * (Γ.meas.quantile ss - cs) =
        ((orbit ν q₀ h (k - J)).meas.quantile ss - barX S Γ h (k - J) ss) + (1 - lam) * (S.P.meas.quantile ss - cs) := by rw [barX, ← hlam]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - lam)]
    have a1 : (1 - lam) * |S.P.meas.quantile ss - cs| ≤ 1 * (E * L) := mul_le_mul (by linarith) near (abs_nonneg _) one_pos.le
    have a2 : D * S.L ss ≤ D * (B * L) := by gcongr
    linarith
  -- the iteration
  set w : ℕ → ℝ := fun i => |(orbit ν q₀ h (k - i)).meas.quantile ss - cs - (1 - h) ^ (k - i) * (Γ.meas.quantile ss - cs)| with hw
  have it := iterate_bound h0 h1 (by positivity : 0 ≤ C * L⁻¹) (E := w) (J := J) fun i hi => by
    have r := Hr Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch (k - (i + 1)) (by omega) (by omega)
    have ei : k - (i + 1) + 1 = k - i := by omega
    rw [ei] at r
    have ep : (1 - h) ^ (k - i) = (1 - h) * (1 - h) ^ (k - (i + 1)) := by rw [← ei, pow_succ]; ring
    have e : (orbit ν q₀ h (k - i)).meas.quantile ss - cs - (1 - h) ^ (k - i) * (Γ.meas.quantile ss - cs) =
        (1 - h) * ((orbit ν q₀ h (k - (i + 1))).meas.quantile ss - cs - (1 - h) ^ (k - (i + 1)) * (Γ.meas.quantile ss - cs)) +
        ((orbit ν q₀ h (k - i)).meas.quantile ss - (1 - h) * (orbit ν q₀ h (k - (i + 1))).meas.quantile ss - h * cs) := by rw [ep]; ring
    simp only [hw]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0]
    linarith
  simp only [hw, Nat.sub_zero] at it
  have pw : (1 - h) ^ J ≤ L⁻¹ ^ 10 := (pow_le_pow_left₀ h0 h1 J).trans (hch.steps.1.trans (by rw [inv_pow]; exact (zpow_neg L 10).le))
  have i1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have i0 : 0 < L⁻¹ := by positivity
  have fin : (1 - h) ^ J * |(orbit ν q₀ h (k - J)).meas.quantile ss - cs - (1 - h) ^ (k - J) * (Γ.meas.quantile ss - cs)| ≤ (D * B + E) * L⁻¹ := by
    calc _ ≤ L⁻¹ ^ 10 * ((D * B + E) * L) := mul_le_mul pw start (abs_nonneg _) (by positivity)
      _ = (D * B + E) * L⁻¹ ^ 9 := by field_simp
      _ ≤ _ := by gcongr; exact pow_le_of_le_one i0.le i1 (by norm_num)
  have e : (orbit ν q₀ h k).meas.quantile ss - (1 - h) ^ k * Γ.meas.quantile ss - (1 - (1 - h) ^ k) * cs =
      (orbit ν q₀ h k).meas.quantile ss - cs - (1 - h) ^ k * (Γ.meas.quantile ss - cs) := by ring
  rw [e]
  linarith

/-- lines 14632–14650 from the coarse bound at time `k - J` -/
theorem sharp_quant_coarse {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ α₁ : ℝ, 0 < α₁ ∧
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ), J ≤ k →
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj →
        (∀ s, S.Interior α₁ s → |(orbit ν q₀ h (k - J)).meas.quantile s - barX S Γ h (k - J) s| ≤ D * S.L s) →
        ∀ s : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L →
          (orbit ν q₀ h k).meas.quantile s - (orbit ν q₀ h k).meas.quantile ss ≤ 2 * (S.P.meas.quantile s - cs) + C * L⁻¹ := by
  have A0 : 0 < A := by linarith
  have R0 : 0 < R := by linarith
  obtain ⟨B, hB, H⟩ := chain_scales hA hR₀ hP
  have B0 : 0 < B := by linarith
  obtain ⟨E, hE, He⟩ := centre_near hA hR₀ hP
  obtain ⟨G, hG, Hg⟩ := gaussian_increment_le
  obtain ⟨c', C₁, hc', hcc, hC₁, H1⟩ := rearranged_step_rate hA hc hR hR₀ hP
  obtain ⟨κ, C₂, hκ, hC₂, H2⟩ := good_ranks hA hc hR
  have C20 : 0 < C₂ := by linarith
  obtain ⟨C₃, hC₃, H3⟩ := rank_steps hA hc hR
  refine ⟨min (B⁻¹ ^ 2) (C₂ ^ 2)⁻¹, by positivity, fun D hD => ⟨(G + 1) * (C₃ + R + E) + D * C₂ + D * B + 2 * C₁, by positivity, fun a₀ C₀ ha => ?_⟩⟩
  filter_upwards [big_valid, H, He, H1 a₀ C₀ ha, H2, H3 κ c' hκ hc' hcc, chain_large A0 (eventually_ge_atTop 1)]
    with S hS H He H1 H2 H3 hL Γ q₀ ν h hd k J m L cs ss uj vj aj bj hJ hQ hch coarse s hs s1 hY
  have L1 := hL hch
  have l0 : 0 < L := by linarith
  have m0 := hch.m_pos hS A0
  have dA : 0 < A⁻¹ * m := by positivity
  have hh := hd.step
  have h0 : 0 ≤ 1 - h := by linarith [hh.2]
  have h1 : 1 - h ≤ 1 / 2 := by linarith [hh.1]
  obtain ⟨uI, vI, ssI⟩ := hch.rank_mem hS (by omega : k ≤ k + 1) (by omega)
  obtain ⟨m1, m2⟩ := hch.mid k (by omega) (by omega)
  obtain ⟨sc, hi, -⟩ := H hQ hch k le_rfl (by omega)
  obtain ⟨-, -, -, -, l2⟩ := sc ss ⟨by linarith, by linarith⟩
  have near := abs_le.1 (He hQ hch k le_rfl (by omega))
  obtain ⟨sI, yp, -, H3⟩ := H3 hch k le_rfl (by omega) s hs s1 hY
  obtain ⟨a1, tI, a2⟩ := H3 J le_rfl
  have H1 := H1 Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch
  set δ := m * Real.exp (-(c' * L ^ 2))
  have δ0 : 0 < δ := mul_pos m0 (Real.exp_pos _)
  set t := s + J * δ with ht
  obtain ⟨-, -, t2, -, t4, t5, -⟩ := H2 _ ν h k J m L cs ss uj vj aj bj hch k le_rfl (by omega) s hs s1 hY s t (.inl rfl) a1
  have st : s ≤ t := le_add_of_nonneg_right (by positivity)
  -- the iteration
  set d := S.P.meas.quantile s - cs with hd'
  have it := iterate_bound h0 h1 (by positivity : 0 ≤ C₁ * L⁻¹) (J := J)
    (E := fun i => (orbit ν q₀ h (k - i)).meas.quantile (s + i * δ) - (orbit ν q₀ h (k - i)).meas.quantile ss - 2 * d) fun i hi => by
      have r := H1 (k - (i + 1)) (by omega) (by omega) s hs s1 hY i hi
      have ei : k - (i + 1) + 1 = k - i := by omega
      rw [ei] at r
      have es : s + ((i + 1 : ℕ) : ℝ) * δ = s + i * δ + δ := by push_cast; ring
      simp only [es]
      linarith
  simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at it
  -- the start
  have it2 : S.Interior (min (B⁻¹ ^ 2) (C₂ ^ 2)⁻¹) t := by
    rw [Interior]; refine le_trans ?_ t5
    calc _ ≤ (C₂ ^ 2)⁻¹ * (C₂ * m) := by have := hS.mu_pos t; gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have is2 : S.Interior (min (B⁻¹ ^ 2) (C₂ ^ 2)⁻¹) ss := by
    rw [Interior] at hi ⊢; refine le_trans ?_ hi
    have := hS.mu_pos ss; gcongr; exact min_le_left _ _
  have k1 := abs_le.1 (coarse t it2)
  have k2 := abs_le.1 (coarse ss is2)
  set lam := (1 - h) ^ (k - J) with hlam
  have lam0 : 0 ≤ lam := pow_nonneg h0 _
  have lam1 : lam ≤ 1 := pow_le_one₀ h0 (by linarith)
  have sst : ss ≤ t := by linarith
  have g1 := Hg S hS Γ hd.gauss ss ssI t tI sst
  have g2 := position_mono S.P ssI tI sst
  have iL : L⁻¹ ≤ L := (inv_le_one_of_one_le₀ L1).trans L1
  have i0 : 0 < L⁻¹ := by positivity
  have g3 : S.P.meas.quantile t - S.P.meas.quantile ss ≤ (C₃ + R + E) * L := by
    have : C₃ * L⁻¹ ≤ C₃ * L := by gcongr
    linarith [(abs_le.1 hY).2, near.1]
  have g4 : barX S Γ h (k - J) t - barX S Γ h (k - J) ss ≤ (G + 1) * ((C₃ + R + E) * L) := by
    have e : barX S Γ h (k - J) t - barX S Γ h (k - J) ss = lam * (Γ.meas.quantile t - Γ.meas.quantile ss) + (1 - lam) * (S.P.meas.quantile t - S.P.meas.quantile ss) := by
      rw [barX, barX, ← hlam]; ring
    set y := S.P.meas.quantile t - S.P.meas.quantile ss
    have y0 : 0 ≤ y := by linarith
    have b1 : lam * (Γ.meas.quantile t - Γ.meas.quantile ss) ≤ 1 * (G * y) := (mul_le_mul_of_nonneg_left g1 lam0).trans (mul_le_mul_of_nonneg_right lam1 (by positivity))
    have b2 : (1 - lam) * y ≤ 1 * y := by gcongr; linarith
    have b3 : (G + 1) * y ≤ (G + 1) * ((C₃ + R + E) * L) := by gcongr
    rw [e]; linarith
  set W := (G + 1) * (C₃ + R + E) + D * C₂ + D * B with hW
  have W0 : 0 < W := by positivity
  have start : (orbit ν q₀ h (k - J)).meas.quantile t - (orbit ν q₀ h (k - J)).meas.quantile ss - 2 * d ≤ W * L := by
    have b1 : D * S.L t ≤ D * (C₂ * L) := by gcongr
    have b2 : D * S.L ss ≤ D * (B * L) := by gcongr
    have b3 : W * L = (G + 1) * ((C₃ + R + E) * L) + D * (C₂ * L) + D * (B * L) := by rw [hW]; ring
    linarith
  have pw : (1 - h) ^ J ≤ L⁻¹ ^ 10 := (pow_le_pow_left₀ h0 h1 J).trans (hch.steps.1.trans (by rw [inv_pow]; exact (zpow_neg L 10).le))
  have i1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have fin : (1 - h) ^ J * ((orbit ν q₀ h (k - J)).meas.quantile t - (orbit ν q₀ h (k - J)).meas.quantile ss - 2 * d) ≤ W * L⁻¹ := by
    calc _ ≤ (1 - h) ^ J * (W * L) := mul_le_mul_of_nonneg_left start (pow_nonneg h0 _)
      _ ≤ L⁻¹ ^ 10 * (W * L) := by gcongr
      _ = W * L⁻¹ ^ 9 := by field_simp
      _ ≤ _ := by gcongr; exact pow_le_of_le_one i0.le i1 (by norm_num)
  rw [add_mul]
  linarith

end RankData
end SGF
