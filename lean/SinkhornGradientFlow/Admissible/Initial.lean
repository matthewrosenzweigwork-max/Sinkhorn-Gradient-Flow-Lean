module
public import SinkhornGradientFlow.Admissible.Gaussian

/-! # The initial Gaussian law is admissible

Manuscript, Appendix B, lines 13441–13453. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- a violation of the forward bound for the Gaussian law has width at least `c L(u)` -/
theorem gaussian_forward : ∃ c : ℝ, 0 < c ∧ ∀ᶠ S in big, ∀ Γ : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) →
    ∀ a b u v : ℝ, Γ.meas.real (Iio a) ≤ u → u < v → v ≤ Γ.meas.real (Iic b) → S.F u < v → c * S.L u ≤ b - a := by
  obtain ⟨c, hc, h⟩ := gaussian_widths
  have c1 := one_le_cellConst
  refine ⟨c / cellConst ^ 2, by positivity, ?_⟩
  filter_upwards [big_cells, h 1 le_rfl] with S hS h Γ hΓ a b u v hu huv hv hF
  obtain ⟨hS, hc'⟩ := hS
  obtain ⟨h1, -⟩ := h Γ hΓ
  have h3 := hS.three_le
  have hu0 : 0 ≤ u := measureReal_nonneg.trans hu
  have hv1 : v ≤ 1 := hv.trans measureReal_le_one
  have hu1 : u ∈ Ico (0 : ℝ) 1 := ⟨hu0, huv.trans_le hv1⟩
  have ue : u < S.cut (S.n - 1) := by
    by_contra hne
    rw [hS.F_eq_one (not_lt.1 hne) hu1.2.le] at hF
    linarith
  have hlt := hS.lt_F hu1
  -- a rank slightly above `u`
  have hcont : Tendsto S.F (𝓝[>] u) (𝓝 (S.F u)) := by
    have := (hS.F_continuousOn u ⟨hu1.1, hu1.2.le⟩).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hu0) : Ioo u 1 ⊆ Icc 0 1)
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hu1.2] at this
  obtain ⟨r, hr1, hr2, hr3⟩ := ((hcont.eventually (gt_mem_nhds hF)).and (Ioo_mem_nhdsGT (lt_min ue hlt))).exists
  have re := hr3.trans_le (min_le_left _ _)
  have rF := hr3.trans_le (min_le_right _ _)
  have r0 : 0 < r := hu0.trans_lt hr2
  have r1 : r < 1 := by linarith
  have k1 := h1 r ⟨r0, re⟩
  have k2 : a ≤ Γ.meas.quantile r := (isRank_Iio a).le_quantile (hu.trans_lt hr2) r1
  have k3 : Γ.meas.quantile (S.F r) ≤ b := (isRank_Iic b).quantile_le (hr1.le.trans hv) (r0.trans (hS.lt_F ⟨r0.le, r1⟩)) (by linarith)
  have k4 := hc'.near_len hS (hS.near_between (hS.near_F ⟨hu1.1, hu1.2.le⟩) ⟨hr2.le, rF.le⟩)
  rw [hS.len_eq, hS.len_eq, mul_left_comm] at k4
  have k5 := le_of_mul_le_mul_left k4 hS.tau_pos
  calc c / cellConst ^ 2 * S.L u ≤ c / cellConst ^ 2 * (cellConst ^ (1 + 1) * S.L r) := by gcongr
    _ = c * S.L r := by field_simp
    _ ≤ b - a := by linarith

/-- **lines 13441–13453**: the initial Gaussian law is admissible at every step -/
theorem gaussian_admissible : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ κ₀ : ℝ) (H₁ P₁ : ℕ), 0 < ρ → ρ ≤ ρ₀ → 1 ≤ H₁ → ∀ᶠ S in big, ∀ Γ : PTwo ℝ,
    Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → ∀ h : ℝ, S.AdmissiblePop ρ κ₀ H₁ P₁ h Γ.meas := by
  obtain ⟨c, hc, hf⟩ := gaussian_forward
  obtain ⟨c', hc', hw⟩ := gaussian_widths
  refine ⟨c / 2, by positivity, fun ρ κ₀ H₁ P₁ hρ hρ' hH => ?_⟩
  filter_upwards [big_valid, hf, big_reflect hf, hw H₁ hH, eventually_L (eventually_ge_atTop (1 + 2 / c + 3 / c'))] with S hS f1 f2 w hL Γ hΓ h
  obtain ⟨S', hS', h'⟩ := hS.exists_reflection
  have fwd (a b u v : ℝ) (hu : Γ.meas.real (Iio a) ≤ u) (huv : u < v) (hv : v ≤ Γ.meas.real (Iic b)) (hw : b - a < c * S.L u) : v ≤ S.F u := by
    by_contra hne
    linarith [f1 Γ hΓ a b u v hu huv hv (not_le.1 hne)]
  have bwd (a b u v : ℝ) (hu : Γ.meas.real (Iio a) ≤ u) (huv : u < v) (hv : v ≤ Γ.meas.real (Iic b)) (hw : b - a < c * S.L v) : S.Fm v ≤ u := by
    by_contra hne
    have hv0 : v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [measureReal_nonneg.trans hu], hv.trans measureReal_le_one⟩
    have e1 := negLaw_Iio Γ b
    have e2 := negLaw_Iic Γ a
    rw [gaussian_neg hΓ] at e1 e2
    have k := f2 S' hS' h' Γ (by rw [hΓ, h'.2.1]) (-b) (-a) (1 - v) (1 - u) (by rw [e1]; linarith) (by linarith) (by rw [e2]; linarith)
      (by rw [hS.F_neg hS' h' ⟨by linarith [hv0.2], by linarith [hv0.1]⟩, sub_sub_cancel]; linarith [not_le.1 hne])
    rw [hS.L_neg hS' h', sub_sub_cancel] at k
    linarith
  have L1 (s : ℝ) : 1 < c * S.L s ∧ ρ * S.L s < c * S.L s := by
    have := hL s
    have l := hS.L_pos s
    have p1 : 0 < 3 / c' := by positivity
    have : c * (2 / c) < c * S.L s := by gcongr; linarith
    rw [mul_div_cancel₀ _ hc.ne'] at this
    exact ⟨by linarith, by gcongr; linarith⟩
  have low : S.TestLow 1 Γ.meas := fun a b u v hu huv hv _ hw => ⟨fwd a b u v hu huv hv (hw.trans_lt (L1 u).1), bwd a b u v hu huv hv (hw.trans_lt (L1 v).1)⟩
  have high : S.TestHigh ρ (P₁ + 1) Γ.meas := fun a b u v hu huv hv hab => by
    have m (r : ℝ) : 0 ≤ S.mu r * S.L r ^ (-((P₁ + 1 : ℕ) : ℤ)) * (b - a) :=
      mul_nonneg (mul_nonneg (hS.mu_pos r).le (zpow_nonneg (hS.L_pos r).le _)) (by linarith)
    exact ⟨fun hw => by linarith [m u, fwd a b u v hu huv hv (hw.trans_lt (L1 u).2)], fun hw => by linarith [m v, bwd a b u v hu huv hv (hw.trans_lt (L1 v).2)]⟩
  obtain ⟨-, -, w1, w2⟩ := w Γ hΓ
  have term (s : ℝ) {D : ℝ≥0∞} (hD : ENNReal.ofReal (c' * S.L s) ≤ D) : ¬ D ≤ ENNReal.ofReal (2 / S.L s) := fun h => by
    have l := hS.L_pos s
    have := hL s
    have p : 0 < 2 / c := by positivity
    have p' : 0 < 3 / c' := by positivity
    have k := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hD.trans h)
    rw [le_div_iff₀ l] at k
    have k2 : c' * (3 / c') < c' * S.L s := by gcongr; linarith
    rw [mul_div_cancel₀ _ hc'.ne'] at k2
    nlinarith
  exact ⟨fun _ => shortIntervals_low_iff.2 low, fun _ => ⟨(shortIntervals_high_iff hS).2 high, fun h => term 1 w1 h.1, fun h => term 0 w2 h.1⟩⟩

end RankData
end SGF
