module
public import SinkhornGradientFlow.Nested.MeshSites
import SinkhornGradientFlow.Nested.MeshMass
import SinkhornGradientFlow.Nested.MeshBasic
import SinkhornGradientFlow.Nested.MeshLow
import SinkhornGradientFlow.Nested.MeshLower
import SinkhornGradientFlow.Background.CutHigh
import SinkhornGradientFlow.Background.CutScale

/-! # N217: high frequencies, the inverse of the heat flow, and the change of the second factor

Manuscript, l. 10066-10069 and 10084-10096. The shared estimates have no power of `a⁻¹` in the high frequencies. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

/-- powers of `a⁻¹` are absorbed by a smaller exponent -/
theorem eventually_pow_exp (n : ℕ) {c c' : ℝ} (h : c' < c) : ∀ᶠ a in 𝓝[>] (0 : ℝ), a⁻¹ ^ n * Real.exp (-(c / a ^ 2)) ≤ Real.exp (-(c' / a ^ 2)) := by
  have h1 := Arr.tendsto_power_exp n 0 (sub_pos.2 h)
  filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with a h2
  rw [zero_div, Real.exp_zero, mul_one, Real.rpow_natCast] at h2
  have e1 : -(c / a ^ 2) = -((c - c') / a ^ 2) + -(c' / a ^ 2) := by ring
  rw [e1, Real.exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le h2.le

theorem along_band {v : E d → ℝ} {K₀ U lam : ℝ} (h : Arr.HasBand K₀ U v) (hlam : 0 < lam) (K : ℝ) : Along K lam fun e _ α => Arr.HasBand 1 U (uu e α v) := by
  obtain ⟨e₀, he₀, hsc⟩ := scaled_band (lam := lam) (show HasBand K₀ U v from h) hlam
  exact ⟨e₀, he₀, hsc⟩

/-- **l. 10066–10069**: the powers of `a⁻¹` do not depend on `v` -/
theorem high_frequency {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ C' : ℝ,
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∃ C : ℝ, ∀ K : ℝ, 0 < K → Along K lam fun e a α => ∀ X, D.IsMotion e a X → ∀ y,
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun y => heat 1 (fun w => uu e α v w * D.Tμ ϑ a X w) y - D.ρ e a α v X y) y‖ ≤
          C * a⁻¹ ^ C' * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2)))) ∧
      ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun y => D.Ψ χ e a α v X y - D.ρ e a α v X y) y‖ ≤ C * a⁻¹ ^ C' * Real.exp (-(D.δ ^ 2 / (16 * a ^ 2))) := by
  have hD := hF.ok
  obtain ⟨_, _⟩ := hD.isZLattice
  have hom := fun k => (hD.cubature.pos k).le
  obtain ⟨W, hW⟩ := hD.small
  have hδ := hD.δ_pos
  obtain ⟨C₁, a₁, hC₁, ha₁, ha₁1, hhigh⟩ := Cut.high_frequency (𝓛 := D.𝓛) hom hD.cubature.sum_one W (isSymbol_iff.1 hF.symϑ) hD.θ₀_pos hD.θ₀_lt 1 k
  obtain ⟨C₂, a₂, hC₂, ha₂, ha₂1, hcut⟩ := Cut.cutoff_frequency (𝓛 := D.𝓛) hom hD.cubature.sum_one W (isSymbol_iff.1 hF.symχ) (τ := 3 * D.δ / 8) (by positivity) (by linarith) 2
  refine ⟨0, fun v hv => ?_⟩
  obtain ⟨m, U, K₀, hm, hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  refine ⟨(C₁ + C₂) * U, fun K hK => (((Along.of_scale hK hW).and (along_band h3 hlam K)).and ((Along.of_scale hK (Ioo_mem_nhdsGT ha₁)).and (Along.of_scale hK (Ioo_mem_nhdsGT ha₂)))).mono hK
    fun e a α he ha hα hα1 _ ⟨⟨h4, h5⟩, h6, h7⟩ X hX y => ?_⟩
  rw [Real.rpow_zero, mul_one]
  constructor
  · intro i hi
    obtain ⟨ν, θ, h8, h9⟩ := h5.exists_factorRep zero_le_one hU.le
    refine (hhigh a ha h6.2.le ν θ _ h8 (D.wt (D.t a)) X h4.2.2.2 (hX.le h4) i hi y).trans ?_
    have h10 : 0 ≤ ν.real univ := measureReal_nonneg
    gcongr; linarith
  · intro i hi
    have hum : Measurable (uu e α v) := (h5.contDiff (n := 0)).continuous.measurable
    refine (hcut a ha h7.2.le (uu e α v) U hum (fun z => h2 _) (D.wt (D.t a)) X h4.2.2.2 (hX.le h4) i hi y).trans ?_
    refine mul_le_mul (by gcongr; linarith) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ D.δ ^ 2 * a ^ 2 := by positivity
    nlinarith

/-- **l. 10084–10094**: `H⁻¹` of the bracket exists for every motion and is unique; its frequencies lie in `|ξ| ≤ u_*/a`, with the bound of the mass -/
theorem exists_inverse {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    ∃ C : ℝ, ∀ K : ℝ, 0 < K → Along K lam fun e a α => ∀ X, D.IsMotion e a X → ∃ f, D.IsInverse χ e a α v X f ∧
      HasBand (D.us / a) (C * (1 + D.R e a) ^ d * a⁻¹ ^ d * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2))) f ∧
      ∀ f', D.IsInverse χ e a α v X f' → f' = f := by
  have hD := hF.ok
  obtain ⟨C, hC⟩ := (fourier_mass hF hlam).2 v hv
  have hα₀ := hD.α₀_pos
  have hC0 := hD.C_pos
  refine ⟨|C| * D.C, fun K hK => ((((hC K hK).and (Along.alpha hlam hD.α₀_lt))).and ((Along.of_scale hK (hD.tendsto_t.eventually hD.interp)).and (Par.R_ge hD.B₀_pos 0 hK))).mono hK
    fun e a α he ha hα hα1 _ ⟨⟨h1, h2⟩, h3, _, h5⟩ X hX => ?_⟩
  have ht := Par.t_pos (D := D) a
  have h6 : Arr.HasBand (D.δ / a) (|C| * (1 + D.R e a) ^ d * a⁻¹ ^ d) (D.Ψ χ e a α v X) :=
    Arr.HasBand.mono (h1 X hX).1 le_rfl (by gcongr; exact le_abs_self C)
  have h7 : Arr.HasBand (√D.n₀ / (D.α₀ * a)) (D.C * (D.t a)⁻¹ ^ D.J) (fun y => D.P (D.t a) ((α * a)⁻¹ • y)) :=
    Cut.hasBand_trigPoly h3.1 (B := fun y => (α * a)⁻¹ • y) (B' := fun l => (α * a)⁻¹ • l) (fun l y => by rw [real_inner_smul_left, real_inner_smul_right]) fun l hl => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
      have := Real.le_sqrt_of_sq_le hl
      gcongr
  have h8 := (h6.mul h7 (by positivity) (by positivity)).mono (K' := D.us / a) (le_of_eq (by rw [Par.us]; field_simp; ring)) le_rfl
  have hus : 0 ≤ D.us / a := div_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) hα₀.le) hD.δ_pos.le) ha.le
  obtain ⟨f, h9, h10, h11⟩ := h8.exists_inverse (by positivity)
  have h12 := h9.mono le_rfl (le_of_eq (show |C| * (1 + D.R e a) ^ d * a⁻¹ ^ d * (D.C * (D.t a)⁻¹ ^ D.J) * Real.exp ((D.us / a) ^ 2 / 2) =
      |C| * D.C * (1 + D.R e a) ^ d * a⁻¹ ^ d * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)) by
    rw [show (D.us / a) ^ 2 / 2 = D.us ^ 2 / (2 * a ^ 2) by field_simp]; ring))
  exact ⟨f, ⟨⟨_, _, h12⟩, h10⟩, h12, fun f' hf' => h11 f' hf'.1 hf'.2⟩

theorem Par.OK.us_pos {D : Par d N} (hD : D.OK) : 0 < D.us := add_pos_of_nonneg_of_pos (div_nonneg (Real.sqrt_nonneg _) hD.α₀_pos.le) hD.δ_pos

/-- the amplitude cancels the cost of the inverse -/
theorem Par.l_mul (D : Par d N) (a : ℝ) : D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)) = Real.exp (-((D.B - D.J) * D.b / a ^ 2)) := by
  rw [Par.l_eq, Par.inv_t_pow, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem Par.R_le {D : Par d N} (hB : 0 < D.B₀) {e a : ℝ} (he : 0 < e) (he1 : e ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) : 1 + D.R e a ≤ (1 + D.B₀) * (e⁻¹ * a⁻¹) := by
  have h1 : 1 ≤ e⁻¹ * a⁻¹ := one_le_mul_of_one_le_of_one_le ((one_le_inv₀ he).2 he1) ((one_le_inv₀ ha).2 ha1)
  have h2 : D.R e a = D.B₀ * (e⁻¹ * a⁻¹) := by rw [Par.R, ← mul_inv, div_eq_mul_inv]
  rw [h2]; linarith

/-- **l. 10084–10096** -/
theorem second_factor_change {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ}
    (hv : IsBandLimitedFactor v) : ∃ C : ℝ, ∀ K : ℝ, 0 < K → Along K lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f →
      (∀ i ≤ k, ∀ w, ‖iteratedFDeriv ℝ i (fun w => D.cX ϑ e a α v X f w - uu e α v w * D.Tμ ϑ a X w) w‖ ≤
        C * (1 + D.R e a) ^ d * a⁻¹ ^ (d + k) * D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2))) ∧
      C * (1 + D.R e a) ^ d * a⁻¹ ^ (d + k) * D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)) ≤
        C * (1 + D.B₀) ^ d * e⁻¹ ^ d * a⁻¹ ^ (2 * d + k) * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) := by
  have hD := hF.ok
  obtain ⟨C, hC⟩ := exists_inverse hF hlam hv
  have hus := hD.us_pos
  have hB := hD.B₀_pos
  set M := max D.us 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have he1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ≤ 1 := by filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with a h using h.2.le
  refine ⟨|C| * M ^ k, fun K hK => ((hC K hK).and ((Par.R_ge hB 0 hK).and ((Along.of_eps he1).and (Along.of_scale hK he1)))).mono hK
    fun e a α he ha hα hα1 _ ⟨h1, ⟨_, h2⟩, h3, h4⟩ X hX f hf => ?_⟩
  have hl := Par.l_pos (D := D) a
  have ht := Par.t_pos (D := D) a
  have ha1 : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 h4
  constructor
  · intro i hi w
    obtain ⟨f₀, -, h6, h7⟩ := h1 X hX
    obtain rfl := h7 f hf
    have h8 : Arr.HasBand (D.us / a) (|C| * (1 + D.R e a) ^ d * a⁻¹ ^ d * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2))) f :=
      Arr.HasBand.mono h6 le_rfl (by gcongr; exact le_abs_self C)
    have e1 : (fun w => D.cX ϑ e a α v X f w - uu e α v w * D.Tμ ϑ a X w) = fun w => D.l a • f w := by
      funext w; rw [Par.cX, smul_eq_mul]; ring
    rw [e1, iteratedFDeriv_const_smul_apply' (h8.contDiff.contDiffAt), norm_smul, Real.norm_of_nonneg hl.le]
    have h9 := h8.norm_iteratedFDeriv_le (by positivity) (by positivity) i w
    have h10 : (D.us / a) ^ i ≤ M ^ k * a⁻¹ ^ k := by
      rw [div_eq_mul_inv, mul_pow]
      have : D.us ^ i ≤ M ^ k := (pow_le_pow_left₀ hus.le (le_max_left _ _) i).trans (pow_le_pow_right₀ hM1 hi)
      gcongr
    calc _ ≤ D.l a * (M ^ k * a⁻¹ ^ k * (|C| * (1 + D.R e a) ^ d * a⁻¹ ^ d * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)))) := by
          refine mul_le_mul_of_nonneg_left (h9.trans ?_) hl.le
          gcongr
      _ = _ := by rw [pow_add]; ring
  · have h11 := pow_le_pow_left₀ (by positivity) (Par.R_le (D := D) hB he h3 ha h4) d
    calc _ = |C| * M ^ k * (1 + D.R e a) ^ d * a⁻¹ ^ (d + k) * (D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2))) := by ring
      _ ≤ |C| * M ^ k * ((1 + D.B₀) * (e⁻¹ * a⁻¹)) ^ d * a⁻¹ ^ (d + k) * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) := by rw [Par.l_mul]; gcongr
      _ = _ := by rw [mul_pow, mul_pow, two_mul, add_assoc d d k, pow_add a⁻¹ d (d + k)]; ring
end SGF.MeshText
