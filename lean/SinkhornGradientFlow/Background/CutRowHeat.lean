module
public import SinkhornGradientFlow.Background.CutRowTail
import SinkhornGradientFlow.Independent.CutExterior
import SinkhornGradientFlow.Background.FactorJets

/-! # The truncated heat integral

Manuscript, l. 6500-6540 (N141): the first transform after completing the square is the full heat integral of `c_X` up to `O(a^{-d} e^{-cR²})` in
`C²` on the box, by the truncation error in the interior and the lower bound of `ρ_R` outside. The constants do not depend on `B₀`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- a number between the `α_i` and `1` -/
theorem exists_between_α (hF : Full D ϑ χ) : ∃ α' : ℝ, (∀ i, D.α i < α') ∧ 0 < α' ∧ α' < 1 := by
  obtain ⟨h0, h1, h2⟩ := α_sup hF
  exact ⟨((⨆ i, D.α i) + 1) / 2, fun i => by linarith [h2 i], by linarith, by linarith⟩

/-- **l. 6505–6540**: `e^{-|Az|²/2} F(Dz)` is the full heat integral `(H c_X)(Az)` up to `O(a^{-d} e^{-cR²})` in `C²`, uniformly on the box; `β` has a
Gaussian moment. The constants do not depend on `B₀` -/
theorem truncated_heat (hF : Full D ϑ χ) {v : ℝ} (hv : 1 < v) (hvα : ∀ i, v * D.α i < 1) : ∃ c C : ℝ, 0 < c ∧ ∀ B₀ : ℝ, 0 < B₀ → ∀ᶠ a in 𝓝[>] (0 : ℝ),
    ∀ X, (D.withB B₀).IsMotion a X → ∀ e, (D.withB B₀).IsInverse χ a X e →
      (∃ b : ℝ, 0 < b ∧ Integrable fun w => (D.withB B₀).βd ϑ a X e w * Real.exp (b * ‖w‖ ^ 2)) ∧ ∀ z ∈ (D.withB B₀).box a,
      (∀ w : E d, (∃ i, v * (D.withB B₀).R a < |w i|) → c * (D.withB B₀).R a ≤ ‖w - D.Az z‖) ∧
      ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun z => Real.exp (-‖D.Az z‖ ^ 2 / 2) * (D.withB B₀).FD ϑ a X e z - heat 1 ((D.withB B₀).cX ϑ a X e) (D.Az z)) z‖ ≤
        C * a⁻¹ ^ d * Real.exp (-(c * (D.withB B₀).R a ^ 2)) := by
  have hD := hF.ok
  obtain ⟨-, U, -, -, hU⟩ := hD.exists_u_bound
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  obtain ⟨ν, θ, K, hrep⟩ := hD.exists_rep
  obtain ⟨α', hα, hα0, hα1⟩ := exists_between_α hF
  obtain ⟨c₁, C₁, m, hc₁, hm, hint⟩ := truncation_interior hF hv hvα
  obtain ⟨c₀, C₀, hc₀, hC₀, hlow⟩ := truncated_lower_bound hF
  obtain ⟨C', hext⟩ := (exterior_inequalities hF hα hα0 hα1).2.1 C₀ hC₀
  set κ : ℝ := (1 - α' ^ 2) / 4 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; nlinarith
  obtain ⟨I, hI, hjet⟩ := Cut.exists_jets_gconv (d := d) 2 hκ0
  have hv' : 0 < v - 1 := sub_pos.2 hv
  set c₂ : ℝ := (v - 1) / 2 with hc₂
  have hc₂0 : 0 < c₂ := half_pos hv'
  have hgc := gaussConst_pos (V := E d)
  set c : ℝ := min c₁ (min (κ * c₂ ^ 2) c₂) with hc
  have hc0 : 0 < c := lt_min hc₁ (lt_min (by positivity) hc₂0)
  set M : ℝ := gaussConst (E d) * (U + 1) * (|C₁| + (U + 1)) * (c₀⁻¹ * Real.exp (C' / 2)) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨c, I * M, hc0, fun B₀ hB => ?_⟩
  have hF' : Full (D.withB B₀) ϑ χ := hF.withB hB
  have hD' := hF'.ok
  obtain ⟨C₃, hsf⟩ := hD'.sums_facts
  filter_upwards [hint B₀ hB, hlow B₀ hB, hext B₀ hB, heat_difference hF', exterior_far hF' hv, cX_facts hF' hU, hsf,
    (heat_array_limit hD' hF'.symϑ).2 0 1 one_pos, self_mem_nhdsWithin] with a h1 h2 h3 h4 h5 h6 ⟨_, m', R', hm', _, h7⟩ h8 (ha : 0 < a) X hX e he
  obtain ⟨k1, k2, k3⟩ := h4 X hX e he
  obtain ⟨-, -, k4⟩ := h6 X hX e he
  obtain ⟨-, -, r3, r4, -⟩ := h7 X hX
  have hR : 0 < (D.withB B₀).R a := div_pos hB ha
  have hρ : ∀ y, 0 < (D.withB B₀).ρR a X y := fun y => (mul_pos hm' (Real.exp_pos _)).trans_le (r3 y)
  have hρU : ∀ y, (D.withB B₀).ρ a X y ≤ U + 1 := fun y => by
    have q1 := h8 X hX y
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at q1
    have q2 : |heat 1 (D.withB B₀).u y| ≤ U := (heat_mem_Icc (hrep.hasBand.contDiff (n := 0)).continuous (c := -U) (fun w => (abs_le.1 (hU w)).1) hU y).2
    linarith [(abs_le.1 q1).2, (abs_le.1 q2).2]
  refine ⟨k1, fun z hz => ⟨fun w hw => ?_, fun i hi => ?_⟩⟩
  · refine le_trans ?_ (h5 z hz w hw)
    gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
  set y := D.Az z with hy
  set T := truncError (dgL (D.withB B₀).α) ((D.withB B₀).cX ϑ a X e) ((D.withB B₀).ρ a X) ((D.withB B₀).ρR a X) with hT
  -- the pointwise bound
  have key : ∀ w, gauss (y - w) * |T w| ≤ M * a⁻¹ ^ d * Real.exp (-(c * (D.withB B₀).R a ^ 2)) * Real.exp (-(κ * ‖w - y‖ ^ 2)) := fun w => by
    have q0 := hρ (D.Az w)
    have q1 : ((D.withB B₀).ρR a X (D.Az w))⁻¹ ≤ c₀⁻¹ * a⁻¹ ^ d * Real.exp ((α' ^ 2 * ‖w - y‖ ^ 2 + C') / 2) := by
      have := h2 X hX w
      have h9 := h3 z hz w
      rw [inv_le_comm₀ q0 (by positivity), mul_inv, mul_inv, inv_inv, ← Real.exp_neg, ← inv_pow, inv_inv]
      refine le_trans ?_ this
      gcongr
      linarith
    have q2 : |(D.withB B₀).ρ a X (D.Az w) - (D.withB B₀).ρR a X (D.Az w)| * Real.exp (-(κ * ‖w - y‖ ^ 2)) ≤
        (|C₁| + (U + 1)) * Real.exp (-(c * (D.withB B₀).R a ^ 2)) := by
      by_cases hw : ∀ i, |w i| ≤ v * (D.withB B₀).R a
      · have q3 := (((h1 X hX).2 w hw).2) 0 (Nat.zero_le _)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_sub_comm] at q3
        have q4 : Real.exp (-(κ * ‖w - y‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by simp; positivity)
        calc _ ≤ C₁ * Real.exp (-(c₁ * (D.withB B₀).R a ^ 2)) * 1 := mul_le_mul q3 q4 (Real.exp_pos _).le ((abs_nonneg _).trans q3)
          _ ≤ |C₁| * Real.exp (-(c * (D.withB B₀).R a ^ 2)) := by
            rw [mul_one]
            refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (abs_nonneg _)
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
          _ ≤ _ := by gcongr; linarith
      · push Not at hw
        have q3 := h5 z hz w hw
        have q4 : |(D.withB B₀).ρ a X (D.Az w) - (D.withB B₀).ρR a X (D.Az w)| ≤ U + 1 := by
          rw [abs_of_nonneg (sub_nonneg.2 (r4 _))]; linarith [hρU (D.Az w)]
        have q5 : c * (D.withB B₀).R a ^ 2 ≤ κ * ‖w - y‖ ^ 2 := by
          calc _ ≤ κ * c₂ ^ 2 * (D.withB B₀).R a ^ 2 := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _)
            _ = κ * (c₂ * (D.withB B₀).R a) ^ 2 := by ring
            _ ≤ _ := by gcongr; exact q3
        calc _ ≤ (U + 1) * Real.exp (-(c * (D.withB B₀).R a ^ 2)) := by gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg C₁)) (Real.exp_pos _).le
    have q6 : |T w| = gaussConst (E d) * (|(D.withB B₀).cX ϑ a X e w| * (|(D.withB B₀).ρ a X (D.Az w) - (D.withB B₀).ρR a X (D.Az w)| *
        ((D.withB B₀).ρR a X (D.Az w))⁻¹)) := by
      rw [hT, truncError, abs_mul, abs_mul, abs_div, abs_of_pos hgc]
      have e4 : dgL (D.withB B₀).α w = D.Az w := rfl
      rw [e4, abs_of_pos q0, div_eq_mul_inv]
    have q7 : gauss (y - w) * Real.exp ((α' ^ 2 * ‖w - y‖ ^ 2 + C') / 2) = Real.exp (C' / 2) * Real.exp (-(κ * ‖w - y‖ ^ 2)) * Real.exp (-(κ * ‖w - y‖ ^ 2)) := by
      rw [gauss, norm_sub_rev, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hκ]; congr 1; ring
    set Δ := |(D.withB B₀).ρ a X (D.Az w) - (D.withB B₀).ρR a X (D.Az w)|
    have hg0 := (gauss_pos (y - w)).le
    rw [q6]
    calc _ ≤ gauss (y - w) * (gaussConst (E d) * ((U + 1) * (Δ * (c₀⁻¹ * a⁻¹ ^ d * Real.exp ((α' ^ 2 * ‖w - y‖ ^ 2 + C') / 2))))) := by
          gcongr; exact k4 w
      _ = gaussConst (E d) * (U + 1) * (c₀⁻¹ * a⁻¹ ^ d) * Δ * (gauss (y - w) * Real.exp ((α' ^ 2 * ‖w - y‖ ^ 2 + C') / 2)) := by ring
      _ = gaussConst (E d) * (U + 1) * (c₀⁻¹ * a⁻¹ ^ d) * Real.exp (C' / 2) * Real.exp (-(κ * ‖w - y‖ ^ 2)) * (Δ * Real.exp (-(κ * ‖w - y‖ ^ 2))) := by rw [q7]; ring
      _ ≤ gaussConst (E d) * (U + 1) * (c₀⁻¹ * a⁻¹ ^ d) * Real.exp (C' / 2) * Real.exp (-(κ * ‖w - y‖ ^ 2)) *
          ((|C₁| + (U + 1)) * Real.exp (-(c * (D.withB B₀).R a ^ 2))) := by gcongr
      _ = _ := by rw [hM]; ring
  have e5 : (fun z => Real.exp (-‖D.Az z‖ ^ 2 / 2) * (D.withB B₀).FD ϑ a X e z - heat 1 ((D.withB B₀).cX ϑ a X e) (D.Az z)) =
      fun z => gconv volume (fun w => w) T (D.Az z) := funext k3
  rw [e5]
  refine (norm_iteratedFDeriv_comp_Az_le hD (contDiff_gconv k2) z).trans ((hjet T k2 _ y key i hi).trans_eq ?_)
  ring
end SGF.Arr
