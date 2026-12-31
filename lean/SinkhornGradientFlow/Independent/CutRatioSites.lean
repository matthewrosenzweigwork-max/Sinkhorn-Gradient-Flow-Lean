module
public import SinkhornGradientFlow.Background.CutMassC

/-! # The quotient `G/F` at the retained sites

Manuscript, l. 6621-6630 (row N143): the small residual makes `h = (F - G)/G` of size `ℓ_a t^{-J}` on the box, which holds the retained sites. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

theorem ratio_at_sites (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    ∀ j ∈ D.ret a, |D.GD a X (D.pos a X j) / D.FD ϑ a X e (D.pos a X j) - 1| ≤ C * D.l a * (D.t a)⁻¹ ^ D.J := by
  have hD := hF.ok
  have hC0 := hD.C_pos
  refine ⟨2 * (D.C + 1), ?_⟩
  have htend : Tendsto (fun a => (D.C + 1) * D.t a ^ (D.B - D.J)) (𝓝[>] 0) (𝓝 0) := by
    have hp : 0 < D.B - (D.J : ℝ) := by have := hD.B_gt; linarith
    simpa using (hD.tendsto_t_rpow 0 0 hp).const_mul (D.C + 1)
  filter_upwards [hR 1 one_pos, hD.interp_t, hD.exists_scale.choose_spec.2, htend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with a hres hint ⟨ha, ha1, hra, ht1, _, _⟩ hsmall X hX e he j hj
  have ht := D.t_pos a
  have hl := D.l_pos a
  have hr := D.r_pos a
  set z := D.pos a X j with hz
  -- the site lies in the box
  have hbox : z ∈ D.box a := fun i => by
    have h1 : |X j i| ≤ D.r a := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (X j) i).trans (hX.1 j)
    have h2 : z i = D.pos0 a j i + X j i := by rw [hz, Data.pos]; rfl
    rw [h2]
    exact (abs_add_le _ _).trans (by linarith [hj i])
  -- the polynomial
  have hPa : |D.Pa a z| ≤ D.C * (D.t a)⁻¹ ^ D.J := by
    obtain ⟨Fr, c, -, hc, hP⟩ := hint.1
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Data.Pa, hP]
    refine (norm_sum_le _ _).trans (le_of_eq_of_le (Finset.sum_congr rfl fun l _ => ?_) hc)
    rw [norm_mul, mul_comm (Complex.I), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hh := hres X hX e he z hbox 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, one_mul] at hh
  have hti : 1 ≤ (D.t a)⁻¹ ^ D.J := one_le_pow₀ ((one_le_inv₀ ht).2 ht1)
  have hr1 : D.r a ^ 2 ≤ 1 := pow_le_one₀ hr.le (hra.trans ha1)
  have hhX : |D.hX ϑ a X e z| ≤ (D.C + 1) * D.l a * (D.t a)⁻¹ ^ D.J := by
    have h1 : |D.hX ϑ a X e z| ≤ |D.hX ϑ a X e z - D.l a * D.Pa a z| + |D.l a * D.Pa a z| := by
      simpa using abs_add_le (D.hX ϑ a X e z - D.l a * D.Pa a z) (D.l a * D.Pa a z)
    rw [abs_mul, abs_of_pos hl] at h1
    have h2 : D.l a * D.r a ^ 2 ≤ D.l a * (D.t a)⁻¹ ^ D.J := mul_le_mul_of_nonneg_left (hr1.trans hti) hl.le
    have h3 := mul_le_mul_of_nonneg_left hPa hl.le
    nlinarith
  have hhalf : |D.hX ϑ a X e z| ≤ 1 / 2 := by
    refine hhX.trans (le_trans ?_ hsmall)
    have h1 : D.l a * (D.t a)⁻¹ ^ D.J ≤ D.t a ^ (D.B - D.J) := by
      have h2 : D.t a ^ (D.B - D.J) = D.t a ^ D.B * (D.t a)⁻¹ ^ D.J := by
        rw [Real.rpow_sub ht, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
      rw [h2, Data.l]
      refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) ?_) (by positivity)
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by linarith)
  -- `G` is positive
  have hG : 0 < D.GD a X z := by
    rw [Data.GD, hD.SR_eq_sum ha]
    refine Finset.sum_pos (fun i _ => ?_) ⟨j, (hD.finite_ret ha).mem_toFinset.2 hj⟩
    exact mul_pos (hD.mass_pos ha i) (mul_pos (mul_pos (g_pos _) (hD.factor_pos _)) (Real.exp_pos _))
  have hF' : D.GD a X z / D.FD ϑ a X e z = (1 + D.hX ϑ a X e z)⁻¹ := by
    rw [Data.hX, show 1 + (D.FD ϑ a X e z - D.GD a X z) / D.GD a X z = D.FD ϑ a X e z / D.GD a X z by field_simp; ring, inv_div]
  set h := D.hX ϑ a X e z with hhdef
  have h1 := abs_le.1 hhalf
  have h2 : 0 < 1 + h := by linarith [h1.1]
  rw [hF', show (1 + h)⁻¹ - 1 = -h / (1 + h) by field_simp; ring, abs_div, abs_neg, abs_of_pos h2, div_le_iff₀ h2]
  have h3 : 0 ≤ 2 * (D.C + 1) * D.l a * (D.t a)⁻¹ ^ D.J := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 + h by linarith [h1.1]) h3
  linarith
end SGF.Arr
