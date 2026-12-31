module
public import SinkhornGradientFlow.Background.CutSumsC
public import SinkhornGradientFlow.Background.CutRowInverse

/-! # N153: the rate of `c_X → u` on bounded complex sets

Manuscript, l. 7826 and 7838-7845. The difference `c_X - u = u (T_a μ_X - 1) + ℓ_a e` has frequencies in `|ξ| ≤ K + θ₂/a`, and on the
real space it is at most a power of `a⁻¹` times `t + r_a + e^{-(B-J)b/a²}`. At complex points `|z| ≤ M` the bound is multiplied by
`e^{C'/a}`, by the transfer of CutEntire. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
open SGF.Strip (imC reC heatC)
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

theorem IsEntireExt.add {f f' : E d → ℝ} {Φ Φ' : CE d → ℂ} (h : IsEntireExt f Φ) (h' : IsEntireExt f' Φ') :
    IsEntireExt (fun x => f x + f' x) (fun z => Φ z + Φ' z) :=
  ⟨h.1.add h'.1, fun x => by simp only [h.2, h'.2]; push_cast; rfl⟩

theorem hasBand_one {K : ℝ} (hK : 0 ≤ K) : HasBand K 1 fun _ : E d => (1 : ℝ) := by
  have h := (hasBand_cos (0 : E d)).mono (K' := K) (by simpa using hK) le_rfl
  simpa using h

/-- the added term `ℓ_a e`: its band and its size on the real space -/
theorem Data.OK.exists_added (hD : D.OK) (hd : 0 < d) (hχ : IsSymbol χ (D.δ / 2) D.δ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    (∃ m, HasBand (D.us / a) m fun w => D.l a * e w) ∧ ∀ w, |D.l a * e w| ≤ |C| * a⁻¹ ^ C * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) := by
  obtain ⟨C, h⟩ := inverse_heat (χ := χ) hD hd hχ
  refine ⟨C, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with a h1 (ha : 0 < a) X hX e he
  have hus := hD.us_pos
  have ht := D.t_pos a
  have hK : 0 ≤ D.us / a := (div_pos hus ha).le
  have hc : 0 ≤ a⁻¹ ^ C := Real.rpow_nonneg (inv_pos.2 ha).le _
  have hm : 0 ≤ |C| * a⁻¹ ^ C * (D.t a)⁻¹ ^ D.J := by positivity
  have h2 := (h1 X hX).1.mono (le_refl (D.us / a)) (m' := |C| * a⁻¹ ^ C * (D.t a)⁻¹ ^ D.J) (by gcongr; exact le_abs_self C)
  obtain ⟨e', h3, -, h4⟩ := h2.exists_inverse hm
  rw [← h4 e he.1 he.2] at h3
  have hm' : 0 ≤ |C| * a⁻¹ ^ C * (D.t a)⁻¹ ^ D.J * Real.exp ((D.us / a) ^ 2 / 2) := by positivity
  have hl := (D.l_pos a).le
  refine ⟨⟨_, h3.const_mul hm' (D.l a)⟩, fun w => ?_⟩
  rw [abs_mul, abs_of_nonneg hl]
  have h5 : D.l a * ((D.t a)⁻¹ ^ D.J * Real.exp ((D.us / a) ^ 2 / 2)) = Real.exp (-((D.B - D.J) * D.b / a ^ 2)) := by
    have h6 : (D.t a)⁻¹ ^ D.J = Real.exp (D.J * D.b / a ^ 2) := by
      rw [Data.t, ← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; ring
    rw [D.l_eq, h6, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp; ring
  calc _ ≤ D.l a * (|C| * a⁻¹ ^ C * (D.t a)⁻¹ ^ D.J * Real.exp ((D.us / a) ^ 2 / 2)) := mul_le_mul_of_nonneg_left (h3.abs_le hK hm' w) hl
    _ = |C| * a⁻¹ ^ C * (D.l a * ((D.t a)⁻¹ ^ D.J * Real.exp ((D.us / a) ^ 2 / 2))) := by ring
    _ = _ := by rw [h5]

/-- **l. 7826 and 7839–7845**: the rate of `c_X → u` on every bounded complex set, and its limit. Every box `D_l(2ϱ)` lies in a ball `‖z‖ ≤ M` -/
theorem complex_rate (hF : Full D ϑ χ) {𝒰 : CE d → ℂ} (h𝒰 : IsEntireExt D.u 𝒰) (M : ℝ) : ∃ C C' : ℝ,
    (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∃ 𝒞 : CE d → ℂ, IsEntireExt (D.cX ϑ a X e) 𝒞 ∧ ∀ z, ‖z‖ ≤ M →
      ‖𝒞 z - 𝒰 z‖ ≤ C * a⁻¹ ^ C * Real.exp (C' / a) * (D.t a + D.r a + Real.exp (-((D.B - D.J) * D.b / a ^ 2)))) ∧
    Tendsto (fun a => C * a⁻¹ ^ C * Real.exp (C' / a) * (D.t a + D.r a + Real.exp (-((D.B - D.J) * D.b / a ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
  have hD := hF.ok
  obtain ⟨K, m, U, hK, hm, hu, hU, hUb⟩ := hD.exists_band
  obtain ⟨C₁, hC₁, hlow⟩ := hD.exists_low hF.symϑ
  obtain ⟨C₂, hadd⟩ := hD.exists_added hF.dim hF.symχ
  have hθ₂ := hD.θ₂_pos
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.exp (K * |M|) * U * C₁ + |C₂| + 1 := ⟨_, rfl⟩
  have hp : 0 ≤ Real.exp (K * |M|) * U * C₁ := by positivity
  have hCa : Real.exp (K * |M|) * U * C₁ ≤ C := by rw [hC]; linarith [abs_nonneg C₂]
  have hCb : |C₂| ≤ C := by rw [hC]; linarith
  have hC1 : 1 ≤ C := by rw [hC]; linarith [abs_nonneg C₂]
  refine ⟨C, D.θ₂ * |M|, ?_, ?_⟩
  · filter_upwards [hlow, hadd, hD.exists_band_smooth hF.symϑ, eventually_small one_pos] with a h1 h2 h3 ⟨ha, ha1⟩ X hX e he
    obtain ⟨m', hm', hT⟩ := h3 X hX
    obtain ⟨⟨m₂, hb2⟩, hs2⟩ := h2 X hX e he
    have hK' : 0 ≤ D.θ₂ / a := (div_pos hθ₂ ha).le
    have hb1 : HasBand (K + D.θ₂ / a) (m * (m' + 1)) fun w => D.u w * (D.Tμ ϑ a X w - 1) := hu.mul (hT.sub (hasBand_one hK') hm' zero_le_one) hm (by positivity)
    have hs1 (w : E d) : |D.u w * (D.Tμ ϑ a X w - 1)| ≤ U * (C₁ * (D.t a + a⁻¹ * D.r a)) := by
      rw [abs_mul]; exact mul_le_mul (hUb w) ((h1 X hX).2 w) (abs_nonneg _) hU.le
    obtain ⟨F₁, hF₁, hF₁b⟩ := hb1.exists_entire_le hs1
    obtain ⟨F₂, hF₂, hF₂b⟩ := hb2.exists_entire_le hs2
    have hall := (h𝒰.add hF₁).add hF₂
    have e1 : (fun w => D.u w + D.u w * (D.Tμ ϑ a X w - 1) + D.l a * e w) = D.cX ϑ a X e := by funext w; rw [Data.cX]; ring
    rw [e1] at hall
    refine ⟨_, hall, fun z hz => ?_⟩
    have hz' : ‖imC z‖ ≤ |M| := ((Strip.norm_imC_le z).trans hz).trans (le_abs_self M)
    have hr := (D.r_pos a).le
    have ht := (D.t_pos a).le
    have hia : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
    have hE := (Real.exp_pos (-((D.B - D.J) * D.b / a ^ 2))).le
    have g0 : a⁻¹ ≤ a⁻¹ ^ C := by simpa using rpow_inv_mono ha ha1 hC1
    have g1 : ‖F₁ z‖ ≤ C * a⁻¹ ^ C * Real.exp (D.θ₂ * |M| / a) * (D.t a + D.r a) := by
      calc _ ≤ U * (C₁ * (D.t a + a⁻¹ * D.r a)) * Real.exp ((K + D.θ₂ / a) * |M|) := (hF₁b z).trans (by gcongr)
        _ = Real.exp (K * |M|) * U * C₁ * Real.exp (D.θ₂ * |M| / a) * (D.t a + a⁻¹ * D.r a) := by
          rw [add_mul, Real.exp_add, div_mul_eq_mul_div]; ring
        _ ≤ C * Real.exp (D.θ₂ * |M| / a) * (a⁻¹ ^ C * (D.t a + D.r a)) := by
          have : D.t a + a⁻¹ * D.r a ≤ a⁻¹ ^ C * (D.t a + D.r a) := by nlinarith [mul_le_mul_of_nonneg_right g0 hr, mul_le_mul_of_nonneg_right (hia.trans g0) ht]
          gcongr
        _ = _ := by ring
    have g2 : ‖F₂ z‖ ≤ C * a⁻¹ ^ C * Real.exp (D.θ₂ * |M| / a) * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) := by
      have h4 : a⁻¹ ^ C₂ ≤ a⁻¹ ^ C := rpow_inv_mono ha ha1 ((le_abs_self C₂).trans hCb)
      have h5 : D.us ≤ D.θ₂ := (hD.us_lt.trans (hD.θ₀_lt.trans hD.θ₁_lt)).le
      have hc : 0 ≤ a⁻¹ ^ C₂ := Real.rpow_nonneg (inv_pos.2 ha).le _
      calc _ ≤ |C₂| * a⁻¹ ^ C₂ * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) * Real.exp (D.θ₂ / a * |M|) := (hF₂b z).trans (by gcongr)
        _ ≤ C * a⁻¹ ^ C * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) * Real.exp (D.θ₂ / a * |M|) := by gcongr
        _ = _ := by rw [div_mul_eq_mul_div]; ring
    have e2 : 𝒰 z + F₁ z + F₂ z - 𝒰 z = F₁ z + F₂ z := by ring
    rw [e2]
    calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add g1 g2)
      _ = _ := by ring
  · have hBJ : 0 < (D.B - D.J) * D.b := mul_pos (by linarith [hD.B_gt]) hD.b_pos
    have h1 := (((hD.tendsto_t_rpow C (D.θ₂ * |M|) one_pos).add (hD.tendsto_t_rpow C (D.θ₂ * |M|) hD.L₁_pos)).add
      (tendsto_power_exp C (D.θ₂ * |M|) hBJ)).const_mul C
    rw [add_zero, add_zero, mul_zero] at h1
    refine h1.congr fun a => ?_
    rw [Real.rpow_one, ← Data.r]; ring

end SGF.Arr
