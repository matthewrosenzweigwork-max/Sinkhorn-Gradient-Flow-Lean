module
public import SinkhornGradientFlow.Independent.CutRatioSites
public import SinkhornGradientFlow.Background.CutRowAux
public import SinkhornGradientFlow.Background.CutQuotient

/-! # The ratio `L/L₀` is near one with all derivatives

Manuscript, l. 6621-6650 (row N143): `L` and `L₀` are positive sums of exponentials with the same frequencies `A z_i` and coefficients that differ by
the factor `G/F` at the sites. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

theorem ratio_bound_tendsto (hD : D.OK) (k : ℕ) : Tendsto (fun a => D.R a ^ k * D.l a * (D.t a)⁻¹ ^ D.J) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < D.B - (D.J : ℝ) := by have := hD.B_gt; linarith
  have h1 := (hD.tendsto_t_rpow k 0 hp).const_mul (D.B₀ ^ k)
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have hR : 0 ≤ D.R a := (div_pos hD.B₀_pos ha).le
    have := D.l_pos a
    have := D.t_pos a
    positivity
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have ht := D.t_pos a
    have hB := hD.B₀_pos
    have h2 : D.l a * (D.t a)⁻¹ ^ D.J ≤ D.t a ^ (D.B - D.J) := by
      have h3 : D.t a ^ (D.B - D.J) = D.t a ^ D.B * (D.t a)⁻¹ ^ D.J := by
        rw [Real.rpow_sub ht, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
      rw [h3, Data.l]
      refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) ?_) (by positivity)
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    rw [zero_div, Real.exp_zero, mul_one, Real.rpow_natCast, Data.R, div_eq_mul_inv, mul_pow, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)

/-- the frequencies `A z_i` -/
theorem L₀_eq_sum (hD : D.OK) {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) (w : E d) :
    D.L₀ a X w = ∑ j ∈ (hD.finite_ret ha).toFinset, (D.mass a j * (g (D.pos a X j) * D.u (D.pos a X j))) * Real.exp ⟪dg D.α (D.pos a X j), w⟫ := by
  rw [Data.L₀, hD.SR_eq_sum ha]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Data.Az, inner_dg]; ring

theorem L_eq_sum (hD : D.OK) {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (w : E d) :
    D.L ϑ a X e w = ∑ j ∈ (hD.finite_ret ha).toFinset, (D.mass a j * (g (D.pos a X j) * D.u (D.pos a X j))) *
      (D.GD a X (D.pos a X j) / D.FD ϑ a X e (D.pos a X j)) * Real.exp ⟪dg D.α (D.pos a X j), w⟫ := by
  rw [Data.L, hD.SR_eq_sum ha]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Data.Az, inner_dg]; ring

theorem contDiff_L₀ (hD : D.OK) {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) : ContDiff ℝ ∞ (D.L₀ a X) := by
  rw [show D.L₀ a X = _ from funext fun w => L₀_eq_sum hD ha X w]
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.inner ℝ contDiff_id).exp

theorem contDiff_L (hD : D.OK) {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) : ContDiff ℝ ∞ (D.L ϑ a X e) := by
  rw [show D.L ϑ a X e = _ from funext fun w => L_eq_sum hD ha X e w]
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.inner ℝ contDiff_id).exp

/-- some site is retained for small `a` -/
theorem eventually_ret_nonempty (hD : D.OK) : ∀ᶠ a in 𝓝[>] (0 : ℝ), (D.ret a).Nonempty := by
  obtain ⟨W, hW, h⟩ := hD.exists_scale
  have hB := hD.B₀_pos
  have hN : Nonempty (Fin N) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    simpa using hD.cubature.sum_one
  obtain ⟨k⟩ := hN
  filter_upwards [h, eventually_small (show 0 < min 1 (D.B₀ / W) from lt_min one_pos (div_pos hB hW))] with a ⟨ha, ha1, _, _, hw, _⟩ ⟨_, hs⟩
  refine ⟨(k, 0), fun i => ?_⟩
  have h1 : |D.wt (D.t a) k i| ≤ W := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ i).trans (hw k)
  have h2 : D.pos0 a (k, 0) i = a * D.wt (D.t a) k i := by
    rw [Data.pos0]; simp
  rw [h2, abs_mul, abs_of_pos ha, Data.R, le_div_iff₀ ha]
  have h3 : a * W ≤ D.B₀ := (le_div_iff₀ hW).1 (hs.trans (min_le_right _ _))
  calc a * |D.wt (D.t a) k i| * a ≤ a * W * 1 := by gcongr
    _ ≤ D.B₀ := by rwa [mul_one]

/-- the frequencies are of size `R` -/
theorem eventually_norm_freq (hD : D.OK) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ j ∈ D.ret a, ‖dg D.α (D.pos a X j)‖ ≤ (√d + 1) * D.R a := by
  have hB := hD.B₀_pos
  filter_upwards [hD.r_le_id, eventually_small (show 0 < min 1 D.B₀ from lt_min one_pos hB)] with a hr ⟨ha, hs⟩ X hX j hj
  have hR : 0 ≤ D.R a := (div_pos hB ha).le
  have h1 : ‖D.pos a X j‖ ≤ (√d + 1) * D.R a := by
    have h2 := D.norm_pos0_le hj
    rw [abs_of_nonneg hR] at h2
    have h3 : a ≤ D.R a := by
      rw [Data.R, le_div_iff₀ ha]
      calc a * a ≤ 1 * D.B₀ := mul_le_mul (hs.trans (min_le_left _ _)) (hs.trans (min_le_right _ _)) ha.le zero_le_one
        _ = D.B₀ := one_mul _
    have h4 := (hX.1 j).trans (hr.trans h3)
    rw [Data.pos, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add h2 h4)
  have h5 := norm_dg_le (a := D.α) zero_le_one (fun i => (abs_of_pos (hD.α_mem i).1).le.trans (hD.α_mem i).2.le) (D.pos a X j)
  rw [one_mul] at h5
  exact h5.trans h1

theorem ratio_near_one (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) (k : ℕ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∀ e, D.IsInverse χ a X e → (∀ j ∈ D.ret a, |D.GD a X (D.pos a X j) / D.FD ϑ a X e (D.pos a X j) - 1| ≤ C * D.l a * (D.t a)⁻¹ ^ D.J) ∧
      ∀ w, |D.L ϑ a X e w / D.L₀ a X w - 1| ≤ C * D.l a * (D.t a)⁻¹ ^ D.J ∧
        ‖iteratedFDeriv ℝ k (fun w => D.L ϑ a X e w - D.L₀ a X w) w‖ ≤ C * D.R a ^ k * D.l a * (D.t a)⁻¹ ^ D.J * D.L₀ a X w ∧
        ‖iteratedFDeriv ℝ k (D.L₀ a X) w‖ ≤ C * D.R a ^ k * D.L₀ a X w ∧
        ‖iteratedFDeriv ℝ k (fun w => D.L ϑ a X e w / D.L₀ a X w - 1) w‖ + ‖iteratedFDeriv ℝ k (fun w => Real.log (D.L ϑ a X e w / D.L₀ a X w)) w‖ ≤
          C * D.R a ^ k * D.l a * (D.t a)⁻¹ ^ D.J := by
  have hD := hF.ok
  obtain ⟨C₀, h0⟩ := ratio_at_sites hF hR
  obtain ⟨C₁, hC₁, hq⟩ := Cut.quotient_of_sums (d := d) k
  set C₂ := max C₀ 0 with hC₂
  set P : ℝ := (√d + 1) ^ k with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by linarith [Real.sqrt_nonneg d])
  have hC₂0 : 0 ≤ C₂ := le_max_right _ _
  set C : ℝ := (2 * C₁ + 1) * (C₂ + 1) * P with hC
  have c1 : C₂ ≤ C := by
    have : C₂ + 1 ≤ C := by
      calc C₂ + 1 = 1 * (C₂ + 1) * 1 := by ring
        _ ≤ C := by rw [hC]; gcongr; linarith
    linarith
  have c2 : C₁ * C₂ ≤ C := by
    calc C₁ * C₂ = C₁ * C₂ * 1 := by ring
      _ ≤ C := by rw [hC]; gcongr <;> linarith
  have c3 : P * C₂ ≤ C := by
    calc P * C₂ = 1 * C₂ * P := by ring
      _ ≤ C := by rw [hC]; gcongr <;> linarith
  have c4 : P ≤ C := by
    calc P = 1 * 1 * P := by ring
      _ ≤ C := by rw [hC]; gcongr <;> linarith
  have c5 : 2 * (C₁ * P * C₂) ≤ C := by
    calc 2 * (C₁ * P * C₂) = (2 * C₁) * C₂ * P := by ring
      _ ≤ C := by rw [hC]; gcongr <;> linarith
  have hsmall : Tendsto (fun a => C₂ * (D.l a * (D.t a)⁻¹ ^ D.J)) (𝓝[>] 0) (𝓝 0) := by
    have := (ratio_bound_tendsto hD 0).const_mul C₂
    simpa using this
  refine ⟨C, ?_⟩
  filter_upwards [h0, eventually_ret_nonempty hD, eventually_norm_freq hD, self_mem_nhdsWithin,
    hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with a h1 hne hfreq (ha : 0 < a) hτ X hX e he
  have ht := D.t_pos a
  have hl := D.l_pos a
  have hR0 : 0 < D.R a := div_pos hD.B₀_pos ha
  set Q := D.l a * (D.t a)⁻¹ ^ D.J with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hsite : ∀ j ∈ D.ret a, |D.GD a X (D.pos a X j) / D.FD ϑ a X e (D.pos a X j) - 1| ≤ C₂ * Q := fun j hj =>
    (h1 X hX e he j hj).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hQ0)
  refine ⟨fun j hj => (hsite j hj).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right c1 hQ0), fun w => ?_⟩
  have hmem : ∀ j ∈ (hD.finite_ret ha).toFinset, j ∈ D.ret a := fun j hj => (hD.finite_ret ha).mem_toFinset.1 hj
  have key := hq (hD.finite_ret ha).toFinset (fun j => D.mass a j * (g (D.pos a X j) * D.u (D.pos a X j)))
    (fun j => D.GD a X (D.pos a X j) / D.FD ϑ a X e (D.pos a X j)) (fun j => dg D.α (D.pos a X j)) ((√d + 1) * D.R a) (C₂ * Q)
    (by simpa using hne) (fun j _ => mul_pos (hD.mass_pos ha j) (mul_pos (g_pos _) (hD.factor_pos _)))
    (mul_pos (by positivity) hR0) (fun j hj => hfreq X hX j (hmem j hj)) (mul_nonneg hC₂0 hQ0) (fun j hj => hsite j (hmem j hj))
  have eL0 : D.L₀ a X = _ := funext fun w => L₀_eq_sum hD ha X w
  obtain ⟨-, -, z3, -⟩ := key 0 (Nat.zero_le _) w
  obtain ⟨k1, k2, k3, k4⟩ := key k le_rfl w
  simp only [← L₀_eq_sum hD ha X, ← L_eq_sum (ϑ := ϑ) hD ha X e] at k1 k2 k3 k4 z3
  have k4' := k4 hτ
  have hL0 : 0 ≤ D.L₀ a X w := by
    rw [eL0]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hD.mass_pos ha j).le (mul_nonneg (g_pos _).le (hD.factor_pos _).le)) (Real.exp_pos _).le
  have hM : ((√d + 1) * D.R a) ^ k = P * D.R a ^ k := mul_pow _ _ _
  rw [hM] at k1 k2 k3 k4'
  have hRk : 0 ≤ D.R a ^ k := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at z3
    rw [mul_assoc C]
    refine z3.trans ?_
    rw [← mul_assoc C₁]; exact mul_le_mul_of_nonneg_right c2 hQ0
  · refine k2.trans (mul_le_mul_of_nonneg_right ?_ hL0)
    calc P * D.R a ^ k * (C₂ * Q) = (P * C₂) * (D.R a ^ k * Q) := by ring
      _ ≤ C * (D.R a ^ k * Q) := mul_le_mul_of_nonneg_right c3 (mul_nonneg hRk hQ0)
      _ = _ := by rw [hQ]; ring
  · exact k1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c4 hRk) hL0)
  · refine (add_le_add k3 k4').trans ?_
    calc C₁ * (P * D.R a ^ k) * (C₂ * Q) + C₁ * (P * D.R a ^ k) * (C₂ * Q) = 2 * (C₁ * P * C₂) * (D.R a ^ k * Q) := by ring
      _ ≤ C * (D.R a ^ k * Q) := mul_le_mul_of_nonneg_right c5 (mul_nonneg hRk hQ0)
      _ = _ := by rw [hQ]; ring
end SGF.Arr
