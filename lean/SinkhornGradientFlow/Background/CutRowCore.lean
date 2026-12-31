module
public import SinkhornGradientFlow.Background.CutRowHeat
public import SinkhornGradientFlow.Background.CutRowFourier
public import SinkhornGradientFlow.Background.Jets
import SinkhornGradientFlow.Background.FactorJets

/-! # The oscillatory difference with its error

Manuscript, l. 6541-6560 (N141): for `B₀` large, `e^{-|Az|²/2}(F-G)(Dz) = ℓ_a Ψ_X(Az) P_t(z/a) + E(z)`, where `E` is small in `C²` on the box. Here
the four parts of the error are put together; the texts follow in the next file. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- `H c_X = H(u T_a μ_X) + ℓ_a Ψ_X P_t(A^{-1} ·/a)` at `A z` -/
theorem heat_cX_eq (hF : Full D ϑ χ) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ContDiff ℝ ∞ (heat 1 fun w => D.u w * D.Tμ ϑ a X w) ∧
    ∀ e, D.IsInverse χ a X e → ∀ z, heat 1 (D.cX ϑ a X e) (D.Az z) =
      heat 1 (fun w => D.u w * D.Tμ ϑ a X w) (D.Az z) + D.l a * D.Ψ χ a X (D.Az z) * D.Pa a z := by
  have hD := hF.ok
  obtain ⟨ν, θ, K, hu⟩ := hD.exists_rep
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  have hθ := hD.θ₂_pos
  have hK := hu.K_nonneg
  filter_upwards [hD.exists_band_smooth hF.symϑ, self_mem_nhdsWithin] with a h (ha : 0 < a) X hX
  obtain ⟨m, hm, hT⟩ := h X hX
  have h1 := hu.hasBand.mul hT hν hm
  refine ⟨(h1.heat (by positivity)).contDiff, fun e he z => ?_⟩
  obtain ⟨⟨K', m', hb⟩, he2⟩ := he
  have h2 := heat_add (f := fun w => D.u w * D.Tμ ϑ a X w) (g := fun w => D.l a * e w) (h1.contDiff (n := 0)).continuous
    (continuous_const.mul (hb.contDiff (n := 0)).continuous) (b := ν.real univ * m) (b' := |D.l a| * max m' 0)
    (fun w => h1.abs_le (by positivity) (by positivity) w) (fun w => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hb.mono (le_max_left K' 0) (le_max_left m' 0)).abs_le (le_max_right _ _) (le_max_right _ _) w) (abs_nonneg _)) (D.Az z)
  have h3 : (dg (fun i => (D.α i)⁻¹) (D.Az z)) = z := by
    ext i; rw [dg_apply, Data.Az, dg_apply, inv_mul_cancel_left₀ (hD.α_mem i).1.ne']
  rw [heat_const_mul, he2, Data.bracket, h3] at h2
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  · rw [Data.Pa]; ring

/-- the exponential of the truncation is below any `e^{-q/a²}` once `B₀` is large -/
theorem exp_trunc_le {c q B₀ a : ℝ} (hc : 0 < c) (hB1 : 1 ≤ B₀) (hB : q ≤ c * B₀) (ha : 0 < a) :
    Real.exp (-(c * (D.withB B₀).R a ^ 2)) ≤ Real.exp (-(q / a ^ 2)) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have e : c * (D.withB B₀).R a ^ 2 = c * B₀ ^ 2 / a ^ 2 := by
    have : (D.withB B₀).R a = B₀ / a := rfl
    rw [this, div_pow, mul_div_assoc]
  rw [e]
  gcongr
  exact hB.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hB1 two_ne_zero) hc.le)

/-- **l. 6541–6560**: the oscillatory difference, with one error that is smooth and small in `C²` on the box -/
theorem exists_core (hF : Full D ϑ χ) : ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B₀ : ℝ, B₁ ≤ B₀ → ∃ C m : ℝ, 1 ≤ C ∧ 0 < m ∧ m ≤ 1 ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ 1 ∧
    ∀ X, (D.withB B₀).IsMotion a X → ∀ e, (D.withB B₀).IsInverse χ a X e →
      ContDiff ℝ ∞ (fun z => (D.withB B₀).ρR a X (D.Az z)) ∧ (∀ z, 0 < (D.withB B₀).ρR a X (D.Az z)) ∧ ContDiff ℝ ∞ (fun z => (D.withB B₀).Ψ χ a X (D.Az z)) ∧
      ∃ Er : E d → ℝ, ContDiff ℝ ∞ Er ∧
        (∀ z, Real.exp (-‖D.Az z‖ ^ 2 / 2) * ((D.withB B₀).FD ϑ a X e z - (D.withB B₀).GD a X z) =
          D.l a * (D.withB B₀).Ψ χ a X (D.Az z) * D.Pa a z + Er z) ∧
        ∀ z ∈ (D.withB B₀).box a, m ≤ (D.withB B₀).ρR a X (D.Az z) ∧ JetLe 2 (fun z => (D.withB B₀).ρR a X (D.Az z)) z C ∧
          JetLe 2 Er z (C * a⁻¹ ^ d * Real.exp (-(D.θ₀ ^ 2 / 2 / a ^ 2))) ∧
          JetLe 2 (fun z => (D.withB B₀).Ψ χ a X (D.Az z) - (D.withB B₀).ρR a X (D.Az z)) z (C * a⁻¹ ^ C * Real.exp (-(D.δ ^ 2 / 16 / a ^ 2))) := by
  have hD := hF.ok
  obtain ⟨hs0, hs1, hs⟩ := α_sup hF
  obtain ⟨α', hα, hα0, hα1⟩ := exists_between_α hF
  -- the number `v`
  have hv : 1 < α'⁻¹ := (one_lt_inv₀ hα0).2 hα1
  have hvα : ∀ i, α'⁻¹ * D.α i < 1 := fun i => by rw [inv_mul_lt_iff₀ hα0, mul_one]; exact hα i
  obtain ⟨c₁, C₁, hc₁, hheat⟩ := truncated_heat hF hv hvα
  obtain ⟨c₃, C₃, m, hc₃, hm, hint⟩ := truncation_interior hF hv hvα
  obtain ⟨ν, θ, K, hu⟩ := hD.exists_rep
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  have hK := hu.K_nonneg
  set q₁ := D.θ₀ ^ 2 / 2 with hq₁
  set q₂ := D.δ ^ 2 / 16 with hq₂
  set c := min c₁ c₃ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₃
  refine ⟨1 + (q₁ + q₂) / c, by positivity, fun B₀ hB => ?_⟩
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hq₂0 : 0 ≤ q₂ := by positivity
  have hB1 : 1 ≤ B₀ := le_trans (le_add_of_nonneg_right (by positivity)) hB
  have hB0 : 0 < B₀ := one_pos.trans_le hB1
  have hcB : q₁ + q₂ ≤ c * B₀ := by
    have : (q₁ + q₂) / c ≤ B₀ := by linarith
    rwa [div_le_iff₀ hc0, mul_comm] at this
  have hF' : Full (D.withB B₀) ϑ χ := hF.withB hB0
  have hD' := hF'.ok
  obtain ⟨C₂, hC₂, hhigh⟩ := exists_high hD' hF'.symϑ 2
  obtain ⟨C₄, hcut⟩ := cutoff_heat_array hD' hF'.symχ 2
  obtain ⟨C₅, hC₅, hband⟩ := exists_band_Ψ hD' hF'.symχ
  obtain ⟨C₆, hsf⟩ := hD'.sums_facts
  -- the constants
  set A₀ := (1 + K) ^ 2 * ν.real univ with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  set C := 1 + |C₁| + C₂ + 2 * |C₃| + |C₄| + (1 + A₀) + d with hCdef
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hC1 : 1 ≤ C := by rw [hCdef]; linarith [abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄]
  refine ⟨C, min 1 (m / 2), hC1, lt_min one_pos (half_pos hm), min_le_left _ _, ?_⟩
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), |C₃| * Real.exp (-(c₃ * (D.withB B₀).R a ^ 2)) ≤ min 1 (m / 2) := by
    have h := (tendsto_power_exp 0 0 (c := c₃ * B₀ ^ 2) (by positivity)).const_mul |C₃|
    rw [mul_zero] at h
    filter_upwards [h.eventually_le_const (lt_min one_pos (half_pos hm))] with a ha
    have e : c₃ * (D.withB B₀).R a ^ 2 = c₃ * B₀ ^ 2 / a ^ 2 := by
      have : (D.withB B₀).R a = B₀ / a := rfl
      rw [this, div_pow, mul_div_assoc]
    rwa [Real.rpow_zero, zero_div, Real.exp_zero, one_mul, one_mul, ← e] at ha
  have hbox : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ z ∈ (D.withB B₀).box a, ∀ i, |z i| ≤ α'⁻¹ * (D.withB B₀).R a := by
    obtain ⟨W, hW⟩ := hD.exists_node
    have hv0 : 0 < α'⁻¹ - 1 := sub_pos.2 hv
    filter_upwards [hW, eventually_small (show 0 < (α'⁻¹ - 1) * B₀ / 2 by positivity)] with a ⟨ha, ha1, hr, _, _⟩ h1 z hz i
    have h2 : 2 ≤ (α'⁻¹ - 1) * (D.withB B₀).R a := by
      have : (D.withB B₀).R a = B₀ / a := rfl
      rw [this, ← mul_div_assoc, le_div_iff₀ ha]; linarith [h1.2]
    have h3 : |z i| ≤ (D.withB B₀).R a + 2 * D.r a := hz i
    linarith
  have hlim := heat_array_limit hD' hF'.symϑ
  filter_upwards [hheat B₀ hB0, hint B₀ hB0, hhigh, hcut, hband, hsf, heat_cX_eq hF', heat_difference hF', hsmall, hbox, hlim.2 0 1 one_pos, hlim.2 1 1 one_pos,
    hlim.2 2 1 one_pos] with a h1 h2 ⟨ha, ha1, h3⟩ h4 ⟨_, _, h5⟩ ⟨_, m', R', hm', _, h6⟩ h7 h8 h9 h10 l0 l1 l2
  refine ⟨ha, ha1, fun X hX e he => ?_⟩
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  obtain ⟨r1, r2, r3, -, -⟩ := h6 X hX
  obtain ⟨cH, h7⟩ := h7 X hX
  obtain ⟨-, k2, k3⟩ := h8 X hX e he
  have hA : ContDiff ℝ ∞ D.Az := (dgL D.α).contDiff
  have cR : ContDiff ℝ ∞ fun z => (D.withB B₀).ρR a X (D.Az z) := r2.contDiff.comp hA
  have cρ : ContDiff ℝ ∞ fun z => (D.withB B₀).ρ a X (D.Az z) := r1.contDiff.comp hA
  have cΨ : ContDiff ℝ ∞ ((D.withB B₀).Ψ χ a X) := (h5 X hX).contDiff
  have cU : ContDiff ℝ ∞ (heat 1 D.u) := (hu.hasBand.heat hν).contDiff
  have hR0 : ∀ y, 0 < (D.withB B₀).ρR a X y := fun y => (mul_pos hm' (Real.exp_pos _)).trans_le (r3 y)
  -- the three parts of the error
  set f₁ : E d → ℝ := fun z => Real.exp (-‖D.Az z‖ ^ 2 / 2) * (D.withB B₀).FD ϑ a X e z - heat 1 ((D.withB B₀).cX ϑ a X e) (D.Az z) with hf₁
  set f₂ : E d → ℝ := fun z => heat 1 (fun w => (D.withB B₀).u w * (D.withB B₀).Tμ ϑ a X w) (D.Az z) - (D.withB B₀).ρ a X (D.Az z) with hf₂
  set f₃ : E d → ℝ := fun z => (D.withB B₀).ρR a X (D.Az z) - (D.withB B₀).ρ a X (D.Az z) with hf₃
  have c1 : ContDiff ℝ ∞ f₁ := by
    have e1 : f₁ = fun z => gconv volume (fun w => w) (truncError (dgL (D.withB B₀).α) ((D.withB B₀).cX ϑ a X e) ((D.withB B₀).ρ a X) ((D.withB B₀).ρR a X)) (D.Az z) := funext k3
    rw [e1]; exact (contDiff_gconv k2).comp hA
  have c2 : ContDiff ℝ ∞ f₂ := (cH.comp hA).sub cρ
  have c3 : ContDiff ℝ ∞ f₃ := cR.sub cρ
  refine ⟨cR, fun z => hR0 _, cΨ.comp hA, fun z => f₁ z + f₂ z - f₃ z, (c1.add c2).sub c3, fun z => ?_, fun z hz => ?_⟩
  · have e2 := h7 e he z
    have e3 : (D.withB B₀).GD a X z = Real.exp (‖D.Az z‖ ^ 2 / 2) * (D.withB B₀).ρR a X (D.Az z) := hD'.GD_eq_ρR X z
    have e4 : Real.exp (-‖D.Az z‖ ^ 2 / 2) * Real.exp (‖D.Az z‖ ^ 2 / 2) = 1 := by rw [← Real.exp_add]; simp [neg_div]
    have e5 : heat 1 ((D.withB B₀).cX ϑ a X e) (D.Az z) =
      heat 1 (fun w => (D.withB B₀).u w * (D.withB B₀).Tμ ϑ a X w) (D.Az z) + D.l a * (D.withB B₀).Ψ χ a X (D.Az z) * D.Pa a z := e2
    simp only [hf₁, hf₂, hf₃]
    rw [e5, e3]
    linear_combination (-(D.withB B₀).ρR a X (D.Az z)) * e4
  have hbz := h10 z hz
  have hE1 : Real.exp (-(c₁ * (D.withB B₀).R a ^ 2)) ≤ Real.exp (-(q₁ / a ^ 2)) :=
    exp_trunc_le hc₁ hB1 (by have : c * B₀ ≤ c₁ * B₀ := mul_le_mul_of_nonneg_right (min_le_left _ _) hB0.le; linarith) ha
  have hE3 : ∀ q, q ≤ q₁ + q₂ → Real.exp (-(c₃ * (D.withB B₀).R a ^ 2)) ≤ Real.exp (-(q / a ^ 2)) := fun q hq =>
    exp_trunc_le hc₃ hB1 (by have : c * B₀ ≤ c₃ * B₀ := mul_le_mul_of_nonneg_right (min_le_right _ _) hB0.le; linarith) ha
  have j3 : JetLe 2 f₃ z (|C₃| * Real.exp (-(c₃ * (D.withB B₀).R a ^ 2))) := fun i hi =>
    (((h2 X hX).2 z hbz).2 i hi).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have j1 : JetLe 2 f₁ z (|C₁| * a⁻¹ ^ d * Real.exp (-(q₁ / a ^ 2))) := fun i hi =>
    (((h1 X hX e he).2 z hz).2 i hi).trans (by gcongr; exact le_abs_self _)
  have j2 : JetLe 2 f₂ z (C₂ * Real.exp (-(q₁ / a ^ 2))) := fun i hi => by
    have h11 := h3 X hX i hi (D.Az z)
    have e6 : (D.withB B₀).θ₀ ^ 2 / (2 * a ^ 2) = q₁ / a ^ 2 := by
      have : (D.withB B₀).θ₀ = D.θ₀ := rfl
      rw [this, hq₁, div_div]
    rw [e6] at h11
    exact (norm_iteratedFDeriv_comp_Az_le hD (f := fun y => heat 1 (fun w => (D.withB B₀).u w * (D.withB B₀).Tμ ϑ a X w) y - (D.withB B₀).ρ a X y) (cH.sub r1.contDiff) z).trans h11
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h11 := (h2 X hX).1 (D.Az z)
    have h12 := (abs_le.1 (j3.abs_le.trans h9)).1
    have h13 : f₃ z = (D.withB B₀).ρR a X (D.Az z) - (D.withB B₀).ρ a X (D.Az z) := rfl
    have h14 := min_le_right 1 (m / 2)
    linarith
  · have h11 : JetLe 2 (fun z => (D.withB B₀).ρ a X (D.Az z) - heat 1 D.u (D.Az z)) z 1 := fun i hi => by
      refine (norm_iteratedFDeriv_comp_Az_le hD (f := fun y => (D.withB B₀).ρ a X y - heat 1 D.u y) (r1.contDiff.sub cU) z).trans ?_
      interval_cases i
      exacts [l0 X hX _, l1 X hX _, l2 X hX _]
    have h12 : JetLe 2 (fun z => heat 1 D.u (D.Az z)) z A₀ := fun i hi => by
      refine (norm_iteratedFDeriv_comp_Az_le hD cU z).trans (((hu.hasBand.heat hν).norm_iteratedFDeriv_le hK hν i _).trans ?_)
      rw [hA₀]; gcongr
      calc K ^ i ≤ (1 + K) ^ i := by gcongr; linarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hi
    have h13 := ((j3.mono (h9.trans (min_le_left _ _))).add (h11.add h12 (cρ.sub (cU.comp hA)) (cU.comp hA)) c3 ((cρ.sub (cU.comp hA)).add (cU.comp hA))).mono
      (C' := C) (by rw [hCdef]; linarith [abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄])
    have e7 : (fun z => (D.withB B₀).ρR a X (D.Az z)) = fun z => f₃ z + ((D.withB B₀).ρ a X (D.Az z) - heat 1 D.u (D.Az z) + heat 1 D.u (D.Az z)) := by
      funext z; simp only [hf₃]; ring
    rw [e7]; exact h13
  · refine ((j1.add j2 c1 c2).sub (j3.mono (mul_le_mul_of_nonneg_left (hE3 q₁ (by linarith)) (abs_nonneg _))) (c1.add c2) c3).mono ?_
    have h11 : 1 ≤ a⁻¹ ^ d := one_le_pow₀ hai
    have h12 := (Real.exp_pos (-(q₁ / a ^ 2))).le
    calc _ = (|C₁| * a⁻¹ ^ d + (C₂ + |C₃|)) * Real.exp (-(q₁ / a ^ 2)) := by ring
      _ ≤ (|C₁| * a⁻¹ ^ d + (C₂ + |C₃|) * a⁻¹ ^ d) * Real.exp (-(q₁ / a ^ 2)) := by
        gcongr; exact le_mul_of_one_le_right (by positivity) h11
      _ = (|C₁| + (C₂ + |C₃|)) * a⁻¹ ^ d * Real.exp (-(q₁ / a ^ 2)) := by ring
      _ ≤ _ := by gcongr; rw [hCdef]; linarith [abs_nonneg C₃, abs_nonneg C₄]
  · have j4 : JetLe 2 (fun z => (D.withB B₀).Ψ χ a X (D.Az z) - (D.withB B₀).ρ a X (D.Az z)) z (|C₄| * a⁻¹ ^ |C₄| * Real.exp (-(q₂ / a ^ 2))) := fun i hi => by
      have h11 := h4 X hX i hi (D.Az z)
      have e6 : (D.withB B₀).δ ^ 2 / (16 * a ^ 2) = q₂ / a ^ 2 := by
        have : (D.withB B₀).δ = D.δ := rfl
        rw [this, hq₂, div_div]
      rw [e6] at h11
      refine (norm_iteratedFDeriv_comp_Az_le hD (f := fun y => (D.withB B₀).Ψ χ a X y - (D.withB B₀).ρ a X y) (cΨ.sub r1.contDiff) z).trans (h11.trans ?_)
      gcongr ?_ * _
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hai (le_abs_self _)) (by positivity) (abs_nonneg _)
    have h12 := j4.sub (j3.mono (mul_le_mul_of_nonneg_left (hE3 q₂ (by linarith)) (abs_nonneg _))) ((cΨ.comp hA).sub cρ) c3
    have e8 : (fun z => (D.withB B₀).Ψ χ a X (D.Az z) - (D.withB B₀).ρR a X (D.Az z)) =
        fun z => ((D.withB B₀).Ψ χ a X (D.Az z) - (D.withB B₀).ρ a X (D.Az z)) - f₃ z := by funext z; simp only [hf₃]; ring
    rw [e8]
    refine h12.mono ?_
    have h13 : |C₄| ≤ C := by rw [hCdef]; linarith [abs_nonneg C₁, abs_nonneg C₃]
    have h14 : a⁻¹ ^ |C₄| ≤ a⁻¹ ^ C := Real.rpow_le_rpow_of_exponent_le hai h13
    have h15 : 1 ≤ a⁻¹ ^ C := Real.one_le_rpow hai (by linarith)
    have h16 := (Real.exp_pos (-(q₂ / a ^ 2))).le
    calc _ ≤ |C₄| * a⁻¹ ^ C * Real.exp (-(q₂ / a ^ 2)) + |C₃| * a⁻¹ ^ C * Real.exp (-(q₂ / a ^ 2)) := by
          gcongr; exact le_mul_of_one_le_right (abs_nonneg _) h15
      _ = (|C₄| + |C₃|) * a⁻¹ ^ C * Real.exp (-(q₂ / a ^ 2)) := by ring
      _ ≤ _ := by gcongr; rw [hCdef]; linarith [abs_nonneg C₁, abs_nonneg C₃]
end SGF.Arr
