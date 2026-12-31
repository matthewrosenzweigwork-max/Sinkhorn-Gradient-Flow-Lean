module
public import SinkhornGradientFlow.Background.CutRowFactor
public import SinkhornGradientFlow.Background.CutHigh
public import SinkhornGradientFlow.Background.CutJets
import SinkhornGradientFlow.Background.Exterior

/-! # The array: high frequencies and the limit of the heat transform

Manuscript, l. 6366-6425 (N139): the estimate (eq:high), the Gaussian tail on the support of the multiplier, and `ρ_X → H u` with all derivatives. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- (eq:high) without the power of `a⁻¹` -/
theorem exists_high (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ 1 ∧ ∀ X, D.IsMotion a X → ∀ i ≤ j, ∀ y,
    ‖iteratedFDeriv ℝ i (fun y => heat 1 (fun w => D.u w * D.Tμ ϑ a X w) y - D.ρ a X y) y‖ ≤ C * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW⟩ := hD.exists_node
  obtain ⟨ν, θ, K, hu⟩ := hD.exists_rep
  obtain ⟨C, a₀, hC, ha₀, -, h⟩ := Cut.high_frequency (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W hϑ hD.θ₀_pos hD.θ₀_lt K j
  refine ⟨C * ν.real univ, mul_nonneg hC.le measureReal_nonneg, ?_⟩
  filter_upwards [hW, eventually_small ha₀] with a ⟨ha, ha1, _, hw, hXa⟩ ⟨_, h2⟩
  exact ⟨ha, ha1, fun X hX i hi y => h a ha h2 ν θ D.u hu (D.wt (D.t a)) X hw (hXa X hX) i hi y⟩

/-- **l. 6366–6371, (eq:high)** -/
theorem high_frequency (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (j : ℕ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ i ≤ j, ∀ y,
    ‖iteratedFDeriv ℝ i (fun y => heat 1 (fun w => D.u w * D.Tμ ϑ a X w) y - D.ρ a X y) y‖ ≤ C * a⁻¹ ^ C * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) := by
  obtain ⟨C, hC, h⟩ := exists_high hD hϑ j
  refine ⟨C, h.mono fun a ⟨ha, ha1, h⟩ X hX i hi y => (h X hX i hi y).trans ?_⟩
  gcongr; exact coeff_le hC le_rfl ha ha1

/-- **l. 6400–6410**: the Gaussian tail with a shift `|η| ≤ K` -/
theorem high_tail {θ₀ θ₁ K : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ < θ₁) (n : ℕ) : ∃ C C' : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ η : E d, ‖η‖ ≤ K →
    ∫ ξ in {ξ : E d | θ₁ / a ≤ ‖ξ‖}, (1 + ‖ξ‖) ^ n * Real.exp (-‖ξ + η‖ ^ 2 / 2) ≤
        C * ∫ v in {v : E d | (θ₁ + θ₀) / (2 * a) ≤ ‖v‖}, (1 + ‖v‖) ^ n * Real.exp (-‖v‖ ^ 2 / 2) ∧
      C * ∫ v in {v : E d | (θ₁ + θ₀) / (2 * a) ≤ ‖v‖}, (1 + ‖v‖) ^ n * Real.exp (-‖v‖ ^ 2 / 2) ≤ C' * Real.exp (-(θ₀ ^ 2 / (2 * a ^ 2))) := by
  have h2 : 0 < θ₁ + θ₀ := by linarith
  set κ := (2 * θ₀ / (θ₁ + θ₀)) ^ 2 with hκ
  have hκ1 : κ < 1 := by
    have : 2 * θ₀ / (θ₁ + θ₀) < 1 := (div_lt_one h2).2 (by linarith)
    rw [hκ]; exact pow_lt_one₀ (by positivity) this two_ne_zero
  set c := (1 - κ) / 4 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  -- a polynomial against a Gaussian
  have hpoly : ∀ v : E d, (1 + ‖v‖) ^ n * Real.exp (-(2 * c * ‖v‖ ^ 2)) ≤ n.factorial * Real.exp (1 + 1 / (4 * c)) * Real.exp (-(c * ‖v‖ ^ 2)) := fun v => by
    have h3 : (1 + ‖v‖) ^ n ≤ n.factorial * Real.exp (1 + ‖v‖) := by
      have := Real.pow_div_factorial_le_exp (1 + ‖v‖) (by positivity) n
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    calc _ ≤ n.factorial * Real.exp (1 + ‖v‖) * Real.exp (-(2 * c * ‖v‖ ^ 2)) := by gcongr
      _ = n.factorial * Real.exp (1 + ‖v‖ - 2 * c * ‖v‖ ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2
      _ ≤ n.factorial * Real.exp (1 + 1 / (4 * c) + -(c * ‖v‖ ^ 2)) := by
          gcongr
          have h4 : ‖v‖ ≤ 1 / (4 * c) + c * ‖v‖ ^ 2 := by
            rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
            nlinarith [sq_nonneg (2 * c * ‖v‖ - 1)]
          linarith
      _ = _ := by rw [Real.exp_add, mul_assoc]
  have hcont : Continuous fun v : E d => (1 + ‖v‖) ^ n * Real.exp (-(2 * c * ‖v‖ ^ 2)) := by fun_prop
  have hI : Integrable fun v : E d => (1 + ‖v‖) ^ n * Real.exp (-(2 * c * ‖v‖ ^ 2)) :=
    ((integrable_exp_neg_mul_sq hc0).const_mul _).mono' hcont.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpoly v)
  set I := ∫ v : E d, (1 + ‖v‖) ^ n * Real.exp (-(2 * c * ‖v‖ ^ 2)) with hIe
  have hI0 : 0 ≤ I := integral_nonneg fun v => by positivity
  have hG : Integrable fun v : E d => (1 + ‖v‖) ^ n * Real.exp (-‖v‖ ^ 2 / 2) := by
    refine hI.mono' (by fun_prop) (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    have : 0 ≤ κ := sq_nonneg _
    rw [hc]; nlinarith [sq_nonneg ‖v‖]
  refine ⟨(1 + |K|) ^ n, (1 + |K|) ^ n * I, ?_⟩
  filter_upwards [eventually_small (show 0 < (θ₁ - θ₀) / (2 * (|K| + 1)) from div_pos (by linarith) (by positivity))] with a ⟨ha, ha2⟩ η hη
  have hK : ‖η‖ ≤ |K| := hη.trans (le_abs_self K)
  have ha3 : |K| ≤ (θ₁ - θ₀) / (2 * a) := by
    rw [le_div_iff₀ (by positivity)] at ha2 ⊢; nlinarith [abs_nonneg K]
  have hm1 : MeasurableSet {ξ : E d | θ₁ / a ≤ ‖ξ‖} := measurableSet_le measurable_const measurable_norm
  have hm2 : MeasurableSet {v : E d | (θ₁ + θ₀) / (2 * a) ≤ ‖v‖} := measurableSet_le measurable_const measurable_norm
  constructor
  · rw [← integral_indicator hm1, ← integral_indicator hm2, ← integral_const_mul]
    rw [← integral_add_right_eq_self (μ := volume) (fun ξ => (1 + |K|) ^ n * {v : E d | (θ₁ + θ₀) / (2 * a) ≤ ‖v‖}.indicator (fun v => (1 + ‖v‖) ^ n * Real.exp (-‖v‖ ^ 2 / 2)) ξ) η]
    refine integral_mono_of_nonneg (ae_of_all _ fun ξ => indicator_nonneg (fun ξ _ => by positivity) _) (((hG.indicator hm2).const_mul _).comp_add_right η) (ae_of_all _ fun ξ => ?_)
    by_cases hξ : θ₁ / a ≤ ‖ξ‖
    · have h3 : ‖ξ‖ ≤ ‖ξ + η‖ + |K| := by have := norm_sub_le (ξ + η) η; rw [add_sub_cancel_right] at this; linarith
      have h4 : (θ₁ + θ₀) / (2 * a) ≤ ‖ξ + η‖ := by
        have : θ₁ / a = (θ₁ + θ₀) / (2 * a) + (θ₁ - θ₀) / (2 * a) := by field_simp; ring
        linarith
      simp only [indicator, mem_ofPred_eq, ite_eq_left hξ, ite_eq_left h4]
      rw [← mul_assoc, ← mul_pow]
      gcongr
      nlinarith [norm_nonneg (ξ + η), abs_nonneg K]
    · simp only [indicator, mem_ofPred_eq, ite_eq_right hξ]
      split_ifs <;> positivity
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hIe, ← integral_mul_const, ← integral_indicator hm2]
    refine integral_mono_of_nonneg (ae_of_all _ fun ξ => indicator_nonneg (fun ξ _ => by positivity) _) (hI.mul_const _) (ae_of_all _ fun v => ?_)
    by_cases hv : (θ₁ + θ₀) / (2 * a) ≤ ‖v‖
    · simp only [indicator, mem_ofPred_eq, ite_eq_left hv]
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      have h3 : θ₀ / a ≤ 2 * θ₀ / (θ₁ + θ₀) * ‖v‖ := by
        calc _ = 2 * θ₀ / (θ₁ + θ₀) * ((θ₁ + θ₀) / (2 * a)) := by field_simp
          _ ≤ _ := by gcongr
      have h4 : θ₀ ^ 2 / a ^ 2 ≤ κ * ‖v‖ ^ 2 := by
        rw [← div_pow, hκ, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h3 2
      have h5 : θ₀ ^ 2 / (2 * a ^ 2) = θ₀ ^ 2 / a ^ 2 / 2 := by rw [div_div, mul_comm]
      rw [h5, hc]; linarith
    · simp only [indicator, mem_ofPred_eq, ite_eq_right hv]; positivity

/-- **l. 6416–6419**: the decomposition of `ρ_X - H u` and `ρ_X → H u` in every `C_b^j`, uniformly in the motions -/
theorem heat_array_limit (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) :
    (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ y, D.ρ a X y - heat 1 D.u y =
        heat 1 (fun w => D.u w * (D.Tμ ϑ a X w - 1)) y - (heat 1 (fun w => D.u w * D.Tμ ϑ a X w) y - D.ρ a X y)) ∧
      ∀ (j : ℕ) (η : ℝ), 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ y, ‖iteratedFDeriv ℝ j (fun y => D.ρ a X y - heat 1 D.u y) y‖ ≤ η := by
  obtain ⟨ν, θ, K, hu⟩ := hD.exists_rep
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  have hK := hu.K_nonneg
  have hub := hu.hasBand
  have hid : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → (∃ m, 0 ≤ m ∧ HasBand (D.θ₂ / a) m (D.Tμ ϑ a X)) ∧ ∀ y, D.ρ a X y - heat 1 D.u y =
        heat 1 (fun w => D.u w * (D.Tμ ϑ a X w - 1)) y - (heat 1 (fun w => D.u w * D.Tμ ϑ a X w) y - D.ρ a X y) := by
    filter_upwards [hD.exists_band_smooth hϑ, self_mem_nhdsWithin] with a h (ha : 0 < a) X hX
    obtain ⟨m, hm, hT⟩ := h X hX
    refine ⟨⟨m, hm, hT⟩, fun y => ?_⟩
    have hθ := hD.θ₂_pos
    have h1 := hub.mul hT hν hm
    have h2 := heat_add (f := fun w => D.u w * D.Tμ ϑ a X w) (g := fun w => -1 * D.u w) (h1.contDiff (n := 0)).continuous (continuous_const.mul (hub.contDiff (n := 0)).continuous)
      (fun w => h1.abs_le (by positivity) (by positivity) w) (fun w => by rw [norm_mul, norm_neg, norm_one, one_mul]; exact hub.abs_le hK hν w) y
    rw [heat_const_mul] at h2
    have e : (fun w => D.u w * (D.Tμ ϑ a X w - 1)) = fun w => D.u w * D.Tμ ϑ a X w + -1 * D.u w := by funext w; ring
    rw [e, h2]; ring
  refine ⟨hid.mono fun a h X hX => (h X hX).2, fun j η hη => ?_⟩
  set A := (1 + K) ^ j * ν.real univ with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨C, hC, hh⟩ := exists_high hD hϑ j
  have hl : Tendsto (fun a : ℝ => C * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_power_exp 0 0 (c := D.θ₀ ^ 2 / 2) (by have := hD.θ₀_pos; positivity)).const_mul C
    rw [mul_zero] at h
    exact h.congr fun a => by rw [Real.rpow_zero, zero_div, Real.exp_zero, one_mul, one_mul, div_div]
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW⟩ := hD.exists_node
  obtain ⟨C₂, -, hsm⟩ := Cut.heatSum_bound (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W 0
  filter_upwards [hid, eventually_Tμ_near hD hϑ j (show 0 < η / 2 / (2 ^ j * (A + 1)) by positivity), hh, hl.eventually_le_const (half_pos hη), hW]
    with a h1 h2 ⟨ha, ha1, h3⟩ h4 ⟨_, _, _, hw, hXa⟩ X hX y
  obtain ⟨⟨m, hm, hT⟩, h5⟩ := h1 X hX
  have hθ := hD.θ₂_pos
  have hcu : ContDiff ℝ ∞ D.u := hub.contDiff
  have hcT : ContDiff ℝ ∞ fun y => D.Tμ ϑ a X y - 1 := hT.contDiff.sub contDiff_const
  have hcf : ContDiff ℝ ∞ fun w => D.u w * (D.Tμ ϑ a X w - 1) := hcu.mul hcT
  have hub1 : ∀ n : ℕ, ∀ i ≤ n, ∀ w, ‖iteratedFDeriv ℝ i D.u w‖ ≤ (1 + K) ^ n * ν.real univ := fun n i hi w => (hub.norm_iteratedFDeriv_le hK hν i w).trans (by
    gcongr
    calc K ^ i ≤ (1 + K) ^ i := by gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hi)
  have hTb : ∀ n : ℕ, ∃ B : ℝ, ∀ i ≤ n, ∀ w, ‖iteratedFDeriv ℝ i (fun y => D.Tμ ϑ a X y - 1) w‖ ≤ B := fun n => by
    refine ⟨(1 + D.θ₂ / a) ^ n * m + 1, fun i hi w => ?_⟩
    have e : (fun y => D.Tμ ϑ a X y - 1) = D.Tμ ϑ a X + fun _ => (-1 : ℝ) := by funext y; simp [sub_eq_add_neg]
    rw [e, iteratedFDeriv_add_apply hT.contDiff.contDiffAt contDiff_const.contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add ((hT.norm_iteratedFDeriv_le (by positivity) hm i w).trans ?_) ?_)
    · gcongr
      have h0 : 0 ≤ D.θ₂ / a := by positivity
      calc (D.θ₂ / a) ^ i ≤ (1 + D.θ₂ / a) ^ i := by gcongr; linarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hi
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · rw [iteratedFDeriv_const_of_ne hi0.ne']; simp
  have hfb : ∀ n : ℕ, ∃ B : ℝ, ∀ w, ‖iteratedFDeriv ℝ n (fun w => D.u w * (D.Tμ ϑ a X w - 1)) w‖ ≤ B := fun n => by
    obtain ⟨B, hB⟩ := hTb n
    exact ⟨_, fun w => norm_iteratedFDeriv_mul_le_pow (hcu.of_le (by exact_mod_cast le_top)) (hcT.of_le (by exact_mod_cast le_top)) (by positivity) (fun i hi => hub1 n i hi w)
      (fun i hi => hB i hi w) le_rfl⟩
  have hsmooth : ContDiff ℝ ∞ (D.ρ a X) := (hsm a ha ha1 D.u (ν.real univ) hu.abs_le (D.wt (D.t a)) X hw (hXa X hX)).1
  have hfirst := Cut.contDiff_heat hcf hfb
  have hprod := hub.mul hT hν hm
  have hcp : ContDiff ℝ ∞ (heat 1 fun w => D.u w * D.Tμ ϑ a X w) := (hprod.heat (by positivity)).contDiff
  have e : (fun y => D.ρ a X y - heat 1 D.u y) = heat 1 (fun w => D.u w * (D.Tμ ϑ a X w - 1)) - fun y => heat 1 (fun w => D.u w * D.Tμ ϑ a X w) y - D.ρ a X y := funext h5
  rw [e, iteratedFDeriv_sub_apply (hfirst.of_le (by exact_mod_cast le_top)).contDiffAt ((hcp.sub hsmooth).of_le (by exact_mod_cast le_top)).contDiffAt]
  refine (norm_sub_le _ _).trans ?_
  have h6 : ‖iteratedFDeriv ℝ j (heat 1 fun w => D.u w * (D.Tμ ϑ a X w - 1)) y‖ ≤ η / 2 := by
    refine Cut.norm_iteratedFDeriv_heat_le hcf hfb (fun w => ?_) y
    refine (norm_iteratedFDeriv_mul_le_pow (hcu.of_le (by exact_mod_cast le_top)) (hcT.of_le (by exact_mod_cast le_top)) hA0 (fun i hi => hub1 j i hi w)
      (fun i hi => h2 X hX i hi w) le_rfl).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [show 0 < (2 : ℝ) ^ j * η by positivity]
  linarith [(h3 X hX j le_rfl y).trans h4]
end SGF.Arr
