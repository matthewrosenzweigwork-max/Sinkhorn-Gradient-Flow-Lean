module
public import SinkhornGradientFlow.Background.CutSumsC
public import SinkhornGradientFlow.Background.CutRowPair
public import SinkhornGradientFlow.Independent.CutRatioSites
import SinkhornGradientFlow.Strip.Nonzero

/-! # N153: the quotient of (eq:physical-target) on bounded complex sets

Manuscript, l. 7855-7864. Numerator and denominator are the common factor `e^{(Aw)·(Aw)/2}` times the Gaussian sums over the retained
sites with the factors `u G/F` and `u`. The difference of the sums is at most the sup of `|G/F - 1|` at the sites, times
`e^{|Im Aw|²/2} ρ_R(Re Aw)`. Where `H u` has no zeros, the denominator is bounded below by `complex_sums`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
open SGF.Strip (imC reC heatC)
open SGF.Cut (sumC sumC_toC)
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-! ### finite sums -/

theorem differentiable_sumC_fintype {ι : Type} [Fintype ι] (m : ι → ℝ) (z : ι → E d) (v : E d → ℝ) : Differentiable ℂ (sumC m z v) := by
  have h := differentiable_gaussC (d := d)
  have e : sumC m z v = fun w => ∑ j, (m j : ℂ) * ((v (z j) : ℂ) * ((gaussConst (E d) : ℂ) * gaussC (w - toC (z j)))) := by
    funext w; rw [sumC, tsum_fintype]
  rw [e]; fun_prop

theorem norm_sumC_fintype_le {ι : Type} [Fintype ι] {m : ι → ℝ} (hm : ∀ j, 0 ≤ m j) (z : ι → E d) (v : E d → ℝ) (w : CE d) :
    ‖sumC m z v w‖ ≤ Real.exp (‖imC w‖ ^ 2 / 2) * ∑ j, m j * (|v (z j)| * g (reC w - z j)) := by
  rw [sumC, tsum_fintype, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => le_of_eq ?_
  rw [norm_mul, norm_mul, norm_mul, Cut.norm_gaussC_sub, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hm j),
    Real.norm_of_nonneg (gaussConst_pos (V := E d)).le, Real.norm_eq_abs, Cut.g_eq_gaussConst]
  ring

theorem sumC_sub_fintype {ι : Type} [Fintype ι] (m : ι → ℝ) (z : ι → E d) (v v' : E d → ℝ) (w : CE d) :
    sumC m z v w - sumC m z v' w = sumC m z (fun x => v x - v' x) w := by
  rw [sumC, sumC, sumC, tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

/-! ### the common factor -/

/-- `e^{z·z/2}`, bilinear -/
def sqExp (z : CE d) : ℂ := Complex.exp ((∑ i, z i ^ 2) / 2)

theorem sqExp_ne_zero (z : CE d) : sqExp z ≠ 0 := Complex.exp_ne_zero _

theorem differentiable_sqExp : Differentiable ℂ (sqExp (d := d)) := by unfold sqExp; fun_prop

theorem sqExp_toC (y : E d) : sqExp (toC y) = ((Real.exp (‖y‖ ^ 2 / 2) : ℝ) : ℂ) := by
  rw [sqExp, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, toC_apply]
  push_cast; rfl

theorem scaleC_toC_Az (w : E d) : scaleC D.α (toC w) = toC (D.Az w) := by rw [scaleC_toC]; rfl

/-- the extension of a sum `∑ m_j g(z_j) v(z_j) e^{⟨z_j, Aw⟩}` over the retained sites -/
theorem Data.OK.entire_factor (hD : D.OK) {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) (v : E d → ℝ) :
    IsEntireExt (fun w => D.SR a X fun z => g z * v z * Real.exp ⟪z, D.Az w⟫)
      (fun w => sqExp (scaleC D.α w) * sumC (fun j : D.ret a => D.mass a j) (fun j : D.ret a => D.pos a X j) v (scaleC D.α w)) := by
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  refine ⟨(differentiable_sqExp.comp (differentiable_scaleC _)).mul ((differentiable_sumC_fintype _ _ _).comp (differentiable_scaleC _)), fun w => ?_⟩
  simp only [scaleC_toC_Az, sqExp_toC, sumC_toC]
  rw [← Complex.ofReal_mul, ← tsum_mul_left, Data.SR]
  congr 1
  refine tsum_congr fun j => ?_
  calc _ = D.mass a j * (v (D.pos a X j) * (Real.exp (‖D.Az w‖ ^ 2 / 2) * g (D.Az w - D.pos a X j))) := by ring
    _ = _ := by rw [← g_mul_exp]; ring

/-- the entire extensions of `L`, `L₀`, `ρ_R` as sums over the retained sites, and the bound of the difference -/
theorem quotient_sums (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    ∃ S ΦR : CE d → ℂ, IsEntireExt (D.L ϑ a X e) (fun w => sqExp (scaleC D.α w) * S (scaleC D.α w)) ∧
      IsEntireExt (D.L₀ a X) (fun w => sqExp (scaleC D.α w) * ΦR (scaleC D.α w)) ∧ IsEntireExt (D.ρR a X) ΦR ∧
      ∀ z, ‖S z - ΦR z‖ ≤ C * D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (‖imC z‖ ^ 2 / 2) * D.ρR a X (reC z) := by
  have hD := hF.ok
  obtain ⟨C, hC⟩ := ratio_at_sites hF hR
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin, hD.entire_sums] with a h1 (ha : 0 < a) h2 X hX e he
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  obtain ⟨q, hq⟩ : ∃ q : E d → ℝ, q = fun z => D.GD a X z / D.FD ϑ a X e z := ⟨_, rfl⟩
  have e1 := hD.entire_factor ha X fun z => D.u z * q z
  simp only [← mul_assoc, hq] at e1
  refine ⟨_, _, e1, hD.entire_factor ha X D.u, (h2 X hX).2, fun z => ?_⟩
  have hm : ∀ j : D.ret a, 0 ≤ D.mass a j := fun j => hD.mass_nonneg ha.le j
  rw [sumC_sub_fintype]
  refine (norm_sumC_fintype_le hm _ _ z).trans ?_
  rw [mul_comm _ (Real.exp _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Data.ρR, Data.SR, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hu := (hD.factor_pos (D.pos a X j)).le
  have h3 : |D.u (D.pos a X j) * (D.GD a X (D.pos a X j) / D.FD ϑ a X e (D.pos a X j)) - D.u (D.pos a X j)| ≤
      D.u (D.pos a X j) * (C * D.l a * (D.t a)⁻¹ ^ D.J) := by
    rw [← mul_sub_one, abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (h1 X hX e he j j.2) hu
  calc _ ≤ D.mass a j * (D.u (D.pos a X j) * (C * D.l a * (D.t a)⁻¹ ^ D.J) * g (reC z - D.pos a X j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (g_pos _).le) (hm j)
    _ = _ := by ring

/-- **l. 7855–7862**: the numerator and the denominator of (eq:physical-target) at complex points. The factor `e^{(Aw)·(Aw)/2}` is removed from both, the
denominator becomes `ρ_R(Aw)`, and the difference is bounded by (eq:residual) -/
theorem complex_quotient (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    ∃ Λ Λ₀ ΦR : CE d → ℂ, IsEntireExt (D.L ϑ a X e) Λ ∧ IsEntireExt (D.L₀ a X) Λ₀ ∧ IsEntireExt (D.ρR a X) ΦR ∧ ∀ w : CE d,
      Λ₀ w = Complex.exp ((∑ i, scaleC D.α w i ^ 2) / 2) * ΦR (scaleC D.α w) ∧
      ‖Complex.exp (-(∑ i, scaleC D.α w i ^ 2) / 2) * (Λ w - Λ₀ w)‖ ≤ C * D.l a * (D.t a)⁻¹ ^ D.J *
        Real.exp ((∑ i, (scaleC D.α w i).im ^ 2) / 2) * D.ρR a X (WithLp.toLp 2 fun i => (scaleC D.α w i).re) := by
  obtain ⟨C, hC⟩ := quotient_sums hF hR
  refine ⟨C, hC.mono fun a h X hX e he => ?_⟩
  obtain ⟨S, ΦR, h1, h2, h3, h4⟩ := h X hX e he
  refine ⟨_, _, ΦR, h1, h2, h3, fun w => ⟨rfl, ?_⟩⟩
  have e1 : Complex.exp (-(∑ i, scaleC D.α w i ^ 2) / 2) * (sqExp (scaleC D.α w) * S (scaleC D.α w) - sqExp (scaleC D.α w) * ΦR (scaleC D.α w)) =
      S (scaleC D.α w) - ΦR (scaleC D.α w) := by
    rw [← mul_sub, ← mul_assoc, sqExp, ← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero, one_mul]
  have e2 : (∑ i, (scaleC D.α w i).im ^ 2) = ‖imC (scaleC D.α w)‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  rw [e1, e2]
  exact h4 _

/-- the size of `G/F - 1` tends to zero -/
theorem Data.OK.tendsto_ratio (hD : D.OK) (C : ℝ) : Tendsto (fun a => C * D.l a * (D.t a)⁻¹ ^ D.J) (𝓝[>] 0) (𝓝 0) := by
  have hBJ : 0 < D.B - D.J := by linarith [hD.B_gt]
  have hus := hD.us_pos
  have h1 := hD.tendsto_t_rpow 0 0 hBJ
  have h2 : Tendsto (fun a => D.l a * (D.t a)⁻¹ ^ D.J) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero (fun a => mul_nonneg (D.l_pos a).le (pow_nonneg (inv_pos.2 (D.t_pos a)).le _)) (fun a => ?_) h1
    have h3 : Real.exp (-(D.us ^ 2 / (2 * a ^ 2))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h4 : D.t a ^ D.B * (D.t a)⁻¹ ^ D.J = D.t a ^ (D.B - D.J) := by
      rw [Real.rpow_sub (D.t_pos a), Real.rpow_natCast, inv_pow, div_eq_mul_inv]
    have h5 := (Real.rpow_pos_of_pos (D.t_pos a) (D.B - D.J)).le
    rw [Data.l, mul_assoc, h4, Real.rpow_zero, zero_div, Real.exp_zero, mul_one]
    exact mul_le_mul_of_nonneg_right h3 h5
  simpa [mul_assoc] using h2.const_mul C

/-- **l. 7862–7864**: where the limit has no zeros the denominator has none and the quotient tends to one, uniformly -/
theorem complex_quotient_limit (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) {ℋ : CE d → ℂ} (hℋ : IsEntireExt (heat 1 D.u) ℋ) {K : Set (CE d)} (hK : IsCompact K)
    (h0 : ∀ w ∈ K, ℋ (scaleC D.α w) ≠ 0) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
      ∃ Λ Λ₀ : CE d → ℂ, IsEntireExt (D.L ϑ a X e) Λ ∧ IsEntireExt (D.L₀ a X) Λ₀ ∧ ∀ w ∈ K, Λ₀ w ≠ 0 ∧ ‖Λ w / Λ₀ w - 1‖ ≤ η := by
  have hD := hF.ok
  obtain ⟨cu, -, ⟨U, hU⟩, -⟩ := Strip.exists_entire_of_isFactor hD.factor
  obtain ⟨C, hC⟩ := quotient_sums hF hR
  have hsc := differentiable_scaleC (d := d) D.α
  -- a lower bound of `|ℋ(Aw)|` and an upper bound of `|Aw|` on `K`
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ w ∈ K, c ≤ ‖ℋ (scaleC D.α w)‖ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨w₀, hw₀, h⟩ := hK.exists_isMinOn hne ((hℋ.1.comp hsc).continuous.norm.continuousOn)
      exact ⟨_, norm_pos_iff.2 (h0 w₀ hw₀), fun w hw => h hw⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ w ∈ K, ‖scaleC D.α w‖ ≤ M := by
    obtain ⟨M, h⟩ := (hK.image hsc.continuous).isBounded.exists_norm_le
    exact ⟨M, fun w hw => h _ ⟨w, hw, rfl⟩⟩
  have hH (y : E d) : ‖ℋ (toC y)‖ ≤ U := by
    rw [hℋ.2, Complex.norm_real, heat]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hU _)).trans_eq (by rw [probReal_univ, mul_one])
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hH 0)
  have l1 : Tendsto (fun a => |C| * D.l a * (D.t a)⁻¹ ^ D.J * (Real.exp (M ^ 2 / 2) * (U + c / 2) / (c / 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hD.tendsto_ratio |C|).mul_const (Real.exp (M ^ 2 / 2) * (U + c / 2) / (c / 2))
  filter_upwards [hC, complex_sums hF hℋ M (half_pos hc), l1.eventually_le_const hη] with a h1 h2 h3 X hX e he
  obtain ⟨S, ΦR, k1, k2, k3, k4⟩ := h1 X hX e he
  obtain ⟨Φ, ΦR', -, k5, k6⟩ := h2 X hX
  obtain rfl : ΦR = ΦR' := k3.unique k5
  refine ⟨_, _, k1, k2, fun w hw => ?_⟩
  have hs := sqExp_ne_zero (scaleC D.α w)
  have g1 : c / 2 ≤ ‖ΦR (scaleC D.α w)‖ := by
    have h4 := (k6 _ (hM w hw)).2
    have h5 := norm_sub_norm_le (ℋ (scaleC D.α w)) (ΦR (scaleC D.α w))
    rw [norm_sub_rev] at h5
    linarith [hcK w hw]
  have g0 : ΦR (scaleC D.α w) ≠ 0 := norm_pos_iff.1 ((half_pos hc).trans_le g1)
  refine ⟨mul_ne_zero hs g0, ?_⟩
  have e1 : sqExp (scaleC D.α w) * S (scaleC D.α w) / (sqExp (scaleC D.α w) * ΦR (scaleC D.α w)) - 1 =
      (S (scaleC D.α w) - ΦR (scaleC D.α w)) / ΦR (scaleC D.α w) := by
    rw [mul_div_mul_left _ _ hs, sub_div, div_self g0]
  have hre : ‖toC (reC (scaleC D.α w))‖ ≤ M := (norm_toC _).trans_le ((Strip.norm_reC_le _).trans (hM w hw))
  have g2 : |D.ρR a X (reC (scaleC D.α w))| ≤ U + c / 2 := by
    have h4 := (k6 _ hre).2
    have h5 := norm_sub_norm_le (ΦR (toC (reC (scaleC D.α w)))) (ℋ (toC (reC (scaleC D.α w))))
    have h6 := hH (reC (scaleC D.α w))
    rw [k5.2, Complex.norm_real, Real.norm_eq_abs, ← k5.2] at h5
    linarith
  have hl : 0 ≤ D.l a * (D.t a)⁻¹ ^ D.J := mul_nonneg (D.l_pos a).le (pow_nonneg (inv_pos.2 (D.t_pos a)).le _)
  have him : ‖imC (scaleC D.α w)‖ ≤ M := (Strip.norm_imC_le _).trans (hM w hw)
  have hUc : 0 ≤ U + c / 2 := by positivity
  rw [e1, norm_div]
  calc _ ≤ |C| * D.l a * (D.t a)⁻¹ ^ D.J * (Real.exp (M ^ 2 / 2) * (U + c / 2)) / (c / 2) := by
        refine div_le_div₀ (by rw [mul_assoc |C|]; positivity) ((k4 _).trans ?_) (half_pos hc) g1
        calc _ ≤ |C * D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (‖imC (scaleC D.α w)‖ ^ 2 / 2) * D.ρR a X (reC (scaleC D.α w))| := le_abs_self _
          _ = |C| * (D.l a * (D.t a)⁻¹ ^ D.J) * (Real.exp (‖imC (scaleC D.α w)‖ ^ 2 / 2) * |D.ρR a X (reC (scaleC D.α w))|) := by
            rw [mul_assoc C, abs_mul, abs_mul, abs_mul, abs_of_nonneg hl, abs_of_pos (Real.exp_pos _)]; ring
          _ ≤ |C| * (D.l a * (D.t a)⁻¹ ^ D.J) * (Real.exp (M ^ 2 / 2) * (U + c / 2)) := by gcongr
          _ = _ := by ring
    _ = _ := by ring
    _ ≤ η := h3

end SGF.Arr
