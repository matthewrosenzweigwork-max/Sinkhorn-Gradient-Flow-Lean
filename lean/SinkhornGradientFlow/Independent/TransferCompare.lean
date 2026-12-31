module

public import SinkhornGradientFlow.Independent.TransferPieces

/-! # Lemma `ng:lem:transfer-rows` (line 15378): the conditional means of two label plans at coefficient one -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Transfer

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **the two conditional means at a bounded point**: Hölder in the data, with bounds for the means and their
derivatives -/
theorem label_compare (B c M : ℝ) (B0 : 0 < B) (c0 : 0 < c) (M0 : 0 ≤ M) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (l₁ : Measure Ω₁) (l₂ : Measure Ω₂)
      [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂] (q₁ ν₁ q₂ ν₂ : PTwo V) (f₁ g₁ f₂ g₂ : V → ℝ),
      IsDualPair one q₁ ν₁ f₁ g₁ → IsDualPair one q₂ ν₂ f₂ g₂ →
      (HasGaussianMoment ν₁.meas ∨ ν₁ = q₁) → (HasGaussianMoment ν₂.meas ∨ ν₂ = q₂) →
      ∀ (X₁ X₂ : Ω₁ → V) (Y₁ Y₂ : Ω₂ → V), Measurable X₁ → Measurable X₂ → Measurable Y₁ → Measurable Y₂ →
      MeasurePreserving X₁ l₁ q₁.meas → MeasurePreserving X₂ l₁ q₂.meas →
      MeasurePreserving Y₁ l₂ ν₁.meas → MeasurePreserving Y₂ l₂ ν₂.meas →
      ∫ u, ‖X₁ u‖ ^ 2 ∂l₁ ≤ B ^ 2 → ∫ u, ‖X₂ u‖ ^ 2 ∂l₁ ≤ B ^ 2 →
      ∫ v, ‖Y₁ v‖ ^ 2 ∂l₂ ≤ B ^ 2 → ∫ v, ‖Y₂ v‖ ^ 2 ∂l₂ ≤ B ^ 2 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 →
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖Y₁ z.2 - κ • X₁ z.1‖ ^ 2)) ∂(expPlan l₁ l₂ (labelExp one f₁ g₁ X₁ Y₁))
        ≤ ENNReal.ofReal M →
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖Y₂ z.2 - κ • X₂ z.1‖ ^ 2)) ∂(expPlan l₁ l₂ (labelExp one f₂ g₂ X₂ Y₂))
        ≤ ENNReal.ofReal M →
      ∀ s : ℝ, 0 < s → ∫ u, ‖X₁ u - X₂ u‖ ^ 2 ∂l₁ ≤ s ^ 2 → ∫ v, ‖Y₁ v - Y₂ v‖ ^ 2 ∂l₂ ≤ s ^ 2 →
      ∀ x : V, ‖x‖ ≤ 2 →
        ‖condMean one q₁ ν₁ x - condMean one q₂ ν₂ x‖ ≤ K * √s ∧
        ‖condMean one q₁ ν₁ x‖ ≤ K ∧ ‖condMean one q₂ ν₂ x‖ ≤ K ∧
        ‖fderiv ℝ (condMean one q₁ ν₁) x‖ ≤ K ∧ ‖fderiv ℝ (condMean one q₂ ν₂) x‖ ≤ K := by
  set K0 : ℝ := 2 * B ^ 2 + 1 + B + 2 * M + 1 with hK0
  have K1 : 1 ≤ K0 := by
    have := pow_two_nonneg B
    linarith
  set R : ℝ := 2 + K0 with hR
  set Lam : ℝ := 2 * R + 8 with hLam
  set A : ℝ := Real.exp (Lam ^ 2 / (2 * c)) * (Real.exp (c * K0 ^ 2) * K0) with hA
  have A0 : 0 < A := mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (lt_of_lt_of_le one_pos K1))
  set μ0 : ℝ := Real.exp (-(R * A)) with hμ0
  have μ00 : 0 < μ0 := Real.exp_pos _
  set Δ : ℝ := √A * √K0 * (8 * (R + 1) + 4) with hΔ
  have R0 : 0 ≤ R := by linarith
  have Δ0 : 0 ≤ Δ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by linarith)
  set K : ℝ := max (2 * (A / μ0)) (Δ / μ0 + A * Δ / μ0 ^ 2) with hK
  have KA : 2 * (A / μ0) ≤ K := le_max_left _ _
  have Am : 0 ≤ A / μ0 := div_nonneg A0.le μ00.le
  refine ⟨K, le_trans (by positivity) KA, ?_⟩
  intro Ω₁ Ω₂ _ _ l₁ l₂ _ _ q₁ ν₁ q₂ ν₂ f₁ g₁ f₂ g₂ h₁ h₂ hν₁ hν₂ X₁ X₂ Y₁ Y₂ mX1 mX2 mY1 mY2 pX1 pX2 pY1 pY2
    iX1 iX2 iY1 iY2 κ κ0 κ1 E1 E2 s s0 dX dY x hx
  set e1 := labelExp one f₁ g₁ X₁ Y₁ with he1
  set e2 := labelExp one f₂ g₂ X₂ Y₂ with he2
  have me1 : Measurable e1 := h₁.measurable_label mX1 mY1
  have me2 : Measurable e2 := h₂.measurable_label mX2 mY2
  have c1 : IsCoupling (expPlan l₁ l₂ e1) l₁ l₂ := h₁.isCoupling_label pX1 pY1
  have c2 : IsCoupling (expPlan l₁ l₂ e2) l₁ l₂ := h₂.isCoupling_label pX2 pY2
  have P1 := c1.isProbabilityMeasure
  have P2 := c2.isProbabilityMeasure
  have LX1 : MemLp X₁ 2 l₁ := q₁.memLp_id.comp_measurePreserving pX1
  have LX2 : MemLp X₂ 2 l₁ := q₂.memLp_id.comp_measurePreserving pX2
  have LY1 : MemLp Y₁ 2 l₂ := ν₁.memLp_id.comp_measurePreserving pY1
  have LY2 : MemLp Y₂ 2 l₂ := ν₂.memLp_id.comp_measurePreserving pY2
  have nX1 : Integrable (fun u => ‖X₁ u‖ ^ 2) l₁ := LX1.integrable_norm_pow two_ne_zero
  have nX2 : Integrable (fun u => ‖X₂ u‖ ^ 2) l₁ := LX2.integrable_norm_pow two_ne_zero
  have ndX : Integrable (fun u => ‖X₁ u - X₂ u‖ ^ 2) l₁ := (LX1.sub LX2).integrable_norm_pow two_ne_zero
  have ndY : Integrable (fun v => ‖Y₁ v - Y₂ v‖ ^ 2) l₂ := (LY1.sub LY2).integrable_norm_pow two_ne_zero
  have hell : Integrable (fun z => (√(Real.exp (e1 z)) - √(Real.exp (e2 z))) ^ 2) (l₁.prod l₂) ∧
      ∫ z, (√(Real.exp (e1 z)) - √(Real.exp (e2 z))) ^ 2 ∂(l₁.prod l₂) ≤ B * s :=
    hellinger l₁ l₂ h₁ h₂ mX1 mX2 mY1 mY2 pX1 pX2 pY1 pY2 B0 s0 iX2 iY1 dX dY
  -- the choice of one label
  set F1 : Ω₁ → ℝ≥0∞ := fun u => ENNReal.ofReal (‖X₁ u‖ ^ 2 + ‖X₂ u‖ ^ 2) with hF1
  set F2 : Ω₁ → ℝ≥0∞ := fun u => ENNReal.ofReal (‖X₁ u - X₂ u‖ ^ 2 / s ^ 2) with hF2
  set F3 : Ω₁ → ℝ≥0∞ := fun u =>
    (∫⁻ v, ENNReal.ofReal ((√(Real.exp (e1 (u, v))) - √(Real.exp (e2 (u, v)))) ^ 2) ∂l₂) / ENNReal.ofReal s with hF3
  set F4 : Ω₁ → ℝ≥0∞ := fun u =>
    ∫⁻ v, ENNReal.ofReal (Real.exp (e1 (u, v))) * ENNReal.ofReal (Real.exp (c * ‖Y₁ v - κ • X₁ u‖ ^ 2)) ∂l₂ with hF4
  set F5 : Ω₁ → ℝ≥0∞ := fun u =>
    ∫⁻ v, ENNReal.ofReal (Real.exp (e2 (u, v))) * ENNReal.ofReal (Real.exp (c * ‖Y₂ v - κ • X₂ u‖ ^ 2)) ∂l₂ with hF5
  set F6 : Ω₁ → ℝ≥0∞ := fun u =>
    (∫⁻ v, ENNReal.ofReal (Real.exp (e1 (u, v))) * ENNReal.ofReal (‖Y₁ v - Y₂ v‖ ^ 2) ∂l₂)
      / ENNReal.ofReal (s ^ 2) with hF6
  have mF1 : Measurable F1 := ((mX1.norm.pow_const 2).add (mX2.norm.pow_const 2)).ennreal_ofReal
  have mF2 : Measurable F2 := (((mX1.sub mX2).norm.pow_const 2).div_const _).ennreal_ofReal
  have m3 : Measurable fun z : Ω₁ × Ω₂ =>
      ENNReal.ofReal ((√(Real.exp (e1 z)) - √(Real.exp (e2 z))) ^ 2) :=
    ((me1.exp.sqrt.sub me2.exp.sqrt).pow_const 2).ennreal_ofReal
  have m4 : Measurable fun z : Ω₁ × Ω₂ =>
      ENNReal.ofReal (Real.exp (c * ‖Y₁ z.2 - κ • X₁ z.1‖ ^ 2)) :=
    ((((mY1.comp measurable_snd).sub ((mX1.comp measurable_fst).const_smul κ)).norm.pow_const 2).const_mul
      c).exp.ennreal_ofReal
  have m5 : Measurable fun z : Ω₁ × Ω₂ =>
      ENNReal.ofReal (Real.exp (c * ‖Y₂ z.2 - κ • X₂ z.1‖ ^ 2)) :=
    ((((mY2.comp measurable_snd).sub ((mX2.comp measurable_fst).const_smul κ)).norm.pow_const 2).const_mul
      c).exp.ennreal_ofReal
  have m6 : Measurable fun z : Ω₁ × Ω₂ => ENNReal.ofReal (‖Y₁ z.2 - Y₂ z.2‖ ^ 2) :=
    (((mY1.comp measurable_snd).sub (mY2.comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
  have me1' := me1.exp.ennreal_ofReal
  have me2' := me2.exp.ennreal_ofReal
  have mF3 : Measurable F3 := m3.lintegral_prod_right'.div_const _
  have mF4 : Measurable F4 := (me1'.mul m4).lintegral_prod_right'
  have mF5 : Measurable F5 := (me2'.mul m5).lintegral_prod_right'
  have mF6 : Measurable F6 := (me1'.mul m6).lintegral_prod_right'.div_const _
  have viaPlan : ∀ (e : Ω₁ × Ω₂ → ℝ), Measurable e → ∀ H : Ω₁ × Ω₂ → ℝ≥0∞, Measurable H →
      ∫⁻ u, ∫⁻ v, ENNReal.ofReal (Real.exp (e (u, v))) * H (u, v) ∂l₂ ∂l₁ = ∫⁻ z, H z ∂(expPlan l₁ l₂ e) := by
    intro e me H mH
    unfold expPlan
    rw [lintegral_withDensity_eq_lintegral_mul _ me.exp.ennreal_ofReal mH,
      lintegral_prod _ (me.exp.ennreal_ofReal.mul mH).aemeasurable]
    rfl
  have I1 : ∫⁻ u, F1 u ∂l₁ ≤ ENNReal.ofReal (2 * B ^ 2) := by
    have i : Integrable (fun u => ‖X₁ u‖ ^ 2 + ‖X₂ u‖ ^ 2) l₁ := nX1.add nX2
    rw [hF1, ← ofReal_integral_eq_lintegral_ofReal i
      (.of_forall fun u => add_nonneg (pow_two_nonneg _) (pow_two_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add nX1 nX2]
    linarith
  have I2 : ∫⁻ u, F2 u ∂l₁ ≤ ENNReal.ofReal 1 := by
    rw [hF2, ← ofReal_integral_eq_lintegral_ofReal (ndX.div_const _)
      (.of_forall fun u => div_nonneg (pow_two_nonneg _) (pow_two_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_div, div_le_one (pow_pos s0 2)]
    exact dX
  have I3 : ∫⁻ u, F3 u ∂l₁ ≤ ENNReal.ofReal B := by
    have e : ∫⁻ u, F3 u ∂l₁ = (∫⁻ z, ENNReal.ofReal ((√(Real.exp (e1 z)) - √(Real.exp (e2 z))) ^ 2)
        ∂(l₁.prod l₂)) / ENNReal.ofReal s := by
      rw [lintegral_prod _ m3.aemeasurable, hF3]
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const _ m3.lintegral_prod_right']
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hell.1 (.of_forall fun z => pow_two_nonneg _),
      ← ENNReal.ofReal_div_of_pos s0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ s0]
    exact hell.2
  have I4 : ∫⁻ u, F4 u ∂l₁ ≤ ENNReal.ofReal M := (viaPlan e1 me1 _ m4).trans_le E1
  have I5 : ∫⁻ u, F5 u ∂l₁ ≤ ENNReal.ofReal M := (viaPlan e2 me2 _ m5).trans_le E2
  have I6 : ∫⁻ u, F6 u ∂l₁ ≤ ENNReal.ofReal 1 := by
    have e : ∫⁻ u, F6 u ∂l₁ = (∫⁻ v, ENNReal.ofReal (‖Y₁ v - Y₂ v‖ ^ 2) ∂l₂) / ENNReal.ofReal (s ^ 2) := by
      have h1' : ∫⁻ u, ∫⁻ v, ENNReal.ofReal (Real.exp (e1 (u, v))) * ENNReal.ofReal (‖Y₁ v - Y₂ v‖ ^ 2) ∂l₂ ∂l₁
          = ∫⁻ v, ENNReal.ofReal (‖Y₁ v - Y₂ v‖ ^ 2) ∂l₂ := by
        rw [viaPlan e1 me1 (fun z => ENNReal.ofReal (‖Y₁ z.2 - Y₂ z.2‖ ^ 2)) m6]
        exact c1.measurePreserving_snd.lintegral_comp
          (show Measurable fun v => ENNReal.ofReal (‖Y₁ v - Y₂ v‖ ^ 2) from
            ((mY1.sub mY2).norm.pow_const 2).ennreal_ofReal)
      rw [hF6]
      simp only [div_eq_mul_inv]
      have m7 : Measurable fun u => ∫⁻ v, ENNReal.ofReal (Real.exp (e1 (u, v)))
          * ENNReal.ofReal (‖Y₁ v - Y₂ v‖ ^ 2) ∂l₂ := (me1'.mul m6).lintegral_prod_right'
      rw [lintegral_mul_const _ m7, h1']
    rw [e, ← ofReal_integral_eq_lintegral_ofReal ndY (.of_forall fun v => pow_two_nonneg _),
      ← ENNReal.ofReal_div_of_pos (pow_pos s0 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_one (pow_pos s0 2)]
    exact dY
  have mass : ∀ᵐ u ∂l₁, ∫⁻ v, ENNReal.ofReal (Real.exp (e1 (u, v))) ∂l₂ = 1 ∧
      ∫⁻ v, ENNReal.ofReal (Real.exp (e2 (u, v))) ∂l₂ = 1 :=
    (ae_lintegral_row_eq_one me1' c1).and (ae_lintegral_row_eq_one me2' c2)
  set F : Ω₁ → ℝ≥0∞ := fun u => F1 u + F2 u + F3 u + F4 u + F5 u + F6 u with hF
  have mF : Measurable F := ((((mF1.add mF2).add mF3).add mF4).add mF5).add mF6
  have IF : ∫⁻ u, F u ∂l₁ ≤ ENNReal.ofReal K0 := by
    have b2 := pow_two_nonneg B
    have e : ENNReal.ofReal K0 = ENNReal.ofReal (2 * B ^ 2) + ENNReal.ofReal 1 + ENNReal.ofReal B
        + ENNReal.ofReal M + ENNReal.ofReal M + ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add,
        ← ENNReal.ofReal_add]
      · congr 1
        rw [hK0]
        ring
      all_goals linarith
    rw [e, hF, lintegral_add_right _ mF6, lintegral_add_right _ mF5, lintegral_add_right _ mF4,
      lintegral_add_right _ mF3, lintegral_add_right _ mF2]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add I1 I2) I3) I4) I5) I6
  obtain ⟨u, uN, uF⟩ := exists_notMem_null_le_lintegral (μ := l₁) mF.aemeasurable (ae_iff.1 mass)
  have um : ∫⁻ v, ENNReal.ofReal (Real.exp (e1 (u, v))) ∂l₂ = 1 ∧
      ∫⁻ v, ENNReal.ofReal (Real.exp (e2 (u, v))) ∂l₂ = 1 := by
    by_contra h
    exact uN h
  have uK := uF.trans IF
  have part : ∀ G : ℝ≥0∞, G ≤ F u → G ≤ ENNReal.ofReal K0 := fun G h => h.trans uK
  have K00 : 0 ≤ K0 := zero_le_one.trans K1
  have p1 : ‖X₁ u‖ ^ 2 + ‖X₂ u‖ ^ 2 ≤ K0 := by
    have h := part (F1 u) (le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))))
    exact (ENNReal.ofReal_le_ofReal_iff K00).1 h
  have p2 : ‖X₁ u - X₂ u‖ ^ 2 ≤ K0 * s ^ 2 := by
    have h := part (F2 u) (le_add_right (le_add_right (le_add_right (le_add_right (le_add_left le_rfl)))))
    have h' := (ENNReal.ofReal_le_ofReal_iff K00).1 h
    rwa [div_le_iff₀ (pow_pos s0 2)] at h'
  have mu1 : Measurable fun v => Real.exp (e1 (u, v)) := (me1.comp measurable_prodMk_left).exp
  have mu2 : Measurable fun v => Real.exp (e2 (u, v)) := (me2.comp measurable_prodMk_left).exp
  have p3 : Integrable (fun v => (√(Real.exp (e1 (u, v))) - √(Real.exp (e2 (u, v)))) ^ 2) l₂ ∧
      ∫ v, (√(Real.exp (e1 (u, v))) - √(Real.exp (e2 (u, v)))) ^ 2 ∂l₂ ≤ K0 * s := by
    refine int_of_lintegral_le l₂ _ _ ((mu1.sqrt.sub mu2.sqrt).pow_const 2) (fun v => pow_two_nonneg _) (mul_nonneg K00 s0.le) ?_
    have h := part (F3 u) (le_add_right (le_add_right (le_add_right (le_add_left le_rfl))))
    rw [ENNReal.ofReal_mul K00]
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 s0).ne' ENNReal.ofReal_ne_top).1 h
  have p6 : Integrable (fun v => ‖Y₁ v - Y₂ v‖ ^ 2 * Real.exp (e1 (u, v))) l₂ ∧
      ∫ v, ‖Y₁ v - Y₂ v‖ ^ 2 * Real.exp (e1 (u, v)) ∂l₂ ≤ K0 * s ^ 2 := by
    refine int_of_lintegral_le l₂ _ _ (((mY1.sub mY2).norm.pow_const 2).mul mu1)
      (fun v => mul_nonneg (pow_two_nonneg _) (Real.exp_pos _).le) (mul_nonneg K00 (pow_two_nonneg _)) ?_
    have h := part (F6 u) (le_add_left le_rfl)
    rw [ENNReal.ofReal_mul K00]
    refine le_of_eq_of_le (lintegral_congr fun v => ?_)
      ((ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (pow_pos s0 2)).ne' ENNReal.ofReal_ne_top).1 h)
    rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have nX1u : ‖X₁ u‖ ^ 2 ≤ K0 := le_trans (le_add_of_nonneg_right (pow_two_nonneg _)) p1
  have nX2u : ‖X₂ u‖ ^ 2 ≤ K0 := le_trans (le_add_of_nonneg_left (pow_two_nonneg _)) p1
  have dens : ∀ (e : Ω₁ × Ω₂ → ℝ), Measurable e → ∫⁻ v, ENNReal.ofReal (Real.exp (e (u, v))) ∂l₂ = 1 →
      Integrable (fun v => Real.exp (e (u, v))) l₂ ∧ ∫ v, Real.exp (e (u, v)) ∂l₂ = 1 := by
    intro e me h
    have me' : Measurable fun v => Real.exp (e (u, v)) := (me.comp measurable_prodMk_left).exp
    have i : Integrable (fun v => Real.exp (e (u, v))) l₂ :=
      (lintegral_ofReal_ne_top_iff_integrable me'.aestronglyMeasurable (.of_forall fun _ => (Real.exp_pos _).le)).1
        (by rw [h]; exact ENNReal.one_ne_top)
    refine ⟨i, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => (Real.exp_pos _).le)] at h
    exact ENNReal.ofReal_eq_one.1 h
  have e1i : Integrable (fun v => Real.exp (Lam * ‖Y₁ v‖) * Real.exp (e1 (u, v))) l₂ ∧
      ∫ v, Real.exp (Lam * ‖Y₁ v‖) * Real.exp (e1 (u, v)) ∂l₂ ≤ A :=
    row_expMoment l₂ c0 κ0 κ1 K1 mu1 (fun _ => (Real.exp_pos _).le) mY1 nX1u
      (part (F4 u) (le_add_right (le_add_right (le_add_left le_rfl))))
  have e2i : Integrable (fun v => Real.exp (Lam * ‖Y₂ v‖) * Real.exp (e2 (u, v))) l₂ ∧
      ∫ v, Real.exp (Lam * ‖Y₂ v‖) * Real.exp (e2 (u, v)) ∂l₂ ≤ A :=
    row_expMoment l₂ c0 κ0 κ1 K1 mu2 (fun _ => (Real.exp_pos _).le) mY2 nX2u
      (part (F5 u) (le_add_right (le_add_left le_rfl)))
  set s1 : Side l₂ V Lam A := ⟨fun v => Real.exp (e1 (u, v)), Y₁, mu1, mY1, fun _ => (Real.exp_pos _).le,
    (dens e1 me1 um.1).1, (dens e1 me1 um.1).2, e1i.1, e1i.2⟩ with hs1
  set s2 : Side l₂ V Lam A := ⟨fun v => Real.exp (e2 (u, v)), Y₂, mu2, mY2, fun _ => (Real.exp_pos _).le,
    (dens e2 me2 um.2).1, (dens e2 me2 um.2).2, e2i.1, e2i.2⟩ with hs2
  -- the two tilted rows
  have wn : ∀ X : Ω₁ → V, ‖X u‖ ^ 2 ≤ K0 → ‖x - X u‖ ≤ R := by
    intro X h
    have : ‖X u‖ ≤ K0 := by nlinarith only [h, K1, norm_nonneg (X u), sq_nonneg (‖X u‖ - 1)]
    exact (norm_sub_le _ _).trans (by linarith)
  have RL : R + 2 ≤ Lam := by
    rw [hLam]
    linarith
  have S1 := side_row A0 R0 RL h₁ hν₁ X₁ Y₁ mY1 pY1 u s1 rfl rfl x (wn X₁ nX1u)
  have S2 := side_row A0 R0 RL h₂ hν₂ X₂ Y₂ mY2 pY2 u s2 rfl rfl x (wn X₂ nX2u)
  obtain ⟨low1, cm1, nN1, dv1⟩ := S1
  obtain ⟨low2, cm2, nN2, dv2⟩ := S2
  set m1 := ∫ v, s1.ρ v * g (x - X₁ u) Y₁ v ∂l₂ with hm1
  set m2 := ∫ v, s2.ρ v * g (x - X₂ u) Y₂ v ∂l₂ with hm2
  set N1 := ∫ v, s1.ρ v • (g (x - X₁ u) Y₁ v • Y₁ v) ∂l₂ with hN1
  set N2 := ∫ v, s2.ρ v • (g (x - X₂ u) Y₂ v • Y₂ v) ∂l₂ with hN2
  have m10 : 0 < m1 := μ00.trans_le low1
  have m20 : 0 < m2 := μ00.trans_le low2
  have inv : ∀ m : ℝ, μ0 ≤ m → m⁻¹ ≤ μ0⁻¹ := fun m h => inv_anti₀ μ00 h
  have nB : ∀ (m : ℝ) (N : V), μ0 ≤ m → ‖N‖ ≤ A → ‖m⁻¹ • N‖ ≤ A / μ0 := by
    intro m N hm hN
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (μ00.le.trans hm), div_eq_inv_mul]
    exact mul_le_mul (inv m hm) hN (norm_nonneg _) (inv_nonneg.2 μ00.le)
  have B1 : ‖condMean one q₁ ν₁ x‖ ≤ A / μ0 := cm1 ▸ nB m1 N1 low1 nN1
  have B2 : ‖condMean one q₂ ν₂ x‖ ≤ A / μ0 := cm2 ▸ nB m2 N2 low2 nN2
  have AK : A / μ0 ≤ K := le_trans (le_mul_of_one_le_left Am one_le_two) KA
  refine ⟨?_, B1.trans AK, B2.trans AK, dv1.trans AK, dv2.trans AK⟩
  rcases le_or_gt s 1 with s1' | s1'
  swap
  · have q1 : 1 ≤ √s := Real.one_le_sqrt.2 s1'.le
    refine (norm_sub_le _ _).trans ((add_le_add B1 B2).trans ?_)
    rw [← two_mul]
    exact KA.trans (le_mul_of_one_le_right (le_trans (by positivity) KA) q1)
  have ss : s ≤ √s := by
    have h := Real.sq_sqrt s0.le
    have h1' : √s ≤ 1 := Real.sqrt_le_one.2 s1'
    nlinarith only [h, h1', Real.sqrt_nonneg s]
  set D : ℝ := 2 * √K0 * s with hD
  set H : ℝ := √K0 * √s with hH
  have sK : 0 < √K0 := Real.sqrt_pos.2 (lt_of_lt_of_le one_pos K1)
  have D0 : 0 < D := mul_pos (mul_pos two_pos sK) s0
  have H0 : 0 < H := mul_pos sK (Real.sqrt_pos.2 s0)
  set δ : Ω₂ → ℝ := fun v => ‖X₁ u - X₂ u‖ + ‖Y₁ v - Y₂ v‖ with hδ
  have mδ : AEStronglyMeasurable δ l₂ := (measurable_const.add (mY1.sub mY2).norm).aestronglyMeasurable
  have dsq : ∀ v, δ v ^ 2 * s1.ρ v ≤ 2 * ‖X₁ u - X₂ u‖ ^ 2 * s1.ρ v + 2 * (‖Y₁ v - Y₂ v‖ ^ 2 * s1.ρ v) := by
    intro v
    have h : δ v ^ 2 ≤ 2 * ‖X₁ u - X₂ u‖ ^ 2 + 2 * ‖Y₁ v - Y₂ v‖ ^ 2 := by
      rw [hδ]
      nlinarith only [sq_nonneg (‖X₁ u - X₂ u‖ - ‖Y₁ v - Y₂ v‖)]
    refine (mul_le_mul_of_nonneg_right h (s1.nonneg v)).trans_eq ?_
    ring
  have imaj : Integrable (fun v => 2 * ‖X₁ u - X₂ u‖ ^ 2 * s1.ρ v + 2 * (‖Y₁ v - Y₂ v‖ ^ 2 * s1.ρ v)) l₂ :=
    (s1.int.const_mul _).add (p6.1.const_mul 2)
  have iδ : Integrable (fun v => δ v ^ 2 * s1.ρ v) l₂ := by
    refine imaj.mono' ((mδ.pow 2).mul s1.mρ.aestronglyMeasurable) (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_two_nonneg _) (s1.nonneg v))]
    exact dsq v
  have Iδ : ∫ v, δ v ^ 2 * s1.ρ v ∂l₂ ≤ D ^ 2 := by
    refine (integral_mono iδ imaj dsq).trans ?_
    rw [integral_add (s1.int.const_mul _) (p6.1.const_mul 2), integral_const_mul, integral_const_mul, s1.mass]
    have h : ∫ v, ‖Y₁ v - Y₂ v‖ ^ 2 * s1.ρ v ∂l₂ ≤ K0 * s ^ 2 := p6.2
    have e : D ^ 2 = 4 * (K0 * s ^ 2) := by
      rw [hD, mul_pow, mul_pow, Real.sq_sqrt K00]
      ring
    rw [e]
    linarith only [h, p2]
  have iH : Integrable (fun v => (√(s1.ρ v) - √(s2.ρ v)) ^ 2) l₂ := p3.1
  have IH : ∫ v, (√(s1.ρ v) - √(s2.ρ v)) ^ 2 ∂l₂ ≤ H ^ 2 := by
    have e : H ^ 2 = K0 * s := by rw [hH, mul_pow, Real.sq_sqrt K00, Real.sq_sqrt s0.le]
    rw [e]
    exact p3.2
  -- the integrands
  set Cl : ℝ := 2 * (R + 1) with hCl
  have Cl0 : 0 ≤ Cl := by positivity
  set w1 := x - X₁ u with hw1
  set w2 := x - X₂ u with hw2
  have nw1 : ‖w1‖ ≤ R := wn X₁ nX1u
  have nw2 : ‖w2‖ ≤ R := wn X₂ nX2u
  have R1 : 1 ≤ R := by linarith
  have two : ∀ v, (‖g w1 Y₁ v - g w2 Y₂ v‖ ≤ Cl * δ v
        * (Real.exp ((R + 4) * ‖Y₁ v‖) + Real.exp ((R + 4) * ‖Y₂ v‖))) ∧
      ‖g w1 Y₁ v • Y₁ v - g w2 Y₂ v • Y₂ v‖ ≤ Cl * δ v
        * (Real.exp ((R + 4) * ‖Y₁ v‖) + Real.exp ((R + 4) * ‖Y₂ v‖)) := fun v =>
    close_integrands R1 x (X₁ u) (X₂ u) Y₁ Y₂ nw1 nw2 v
  have mg1 : Measurable (g w1 Y₁) := measurable_g w1 mY1
  have mg2 : Measurable (g w2 Y₂) := measurable_g w2 mY2
  have lL : 2 * (R + 4) ≤ Lam := by
    rw [hLam]
    linarith
  have gb : ∀ (w : V) (Y : Ω₂ → V), ‖w‖ ≤ R → ∀ v, ‖g w Y v‖ ≤ Real.exp ((R + 4) * ‖Y v‖) := by
    intro w Y hw v
    rw [Real.norm_of_nonneg (show 0 ≤ g w Y v from (Real.exp_pos _).le)]
    exact (g_le hw _ _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  have gYb : ∀ (w : V) (Y : Ω₂ → V), ‖w‖ ≤ R → ∀ v, ‖g w Y v • Y v‖ ≤ Real.exp ((R + 4) * ‖Y v‖) := by
    intro w Y hw v
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ g w Y v from (Real.exp_pos _).le)]
    have h : g w Y v * ‖Y v‖ ≤ Real.exp (R * ‖Y v‖) * Real.exp ‖Y v‖ :=
      mul_le_mul (g_le hw _ _) (by linarith [Real.add_one_le_exp ‖Y v‖]) (norm_nonneg _) (Real.exp_pos _).le
    refine h.trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := norm_nonneg (Y v)
    nlinarith only [this]
  have dm := diff_le s1 s2 (h1 := g w1 Y₁) (h2 := g w2 Y₂) mg1.aestronglyMeasurable mg2.aestronglyMeasurable A0 D0 H0
    (by linarith) lL Cl0 (gb w1 Y₁ nw1) (gb w2 Y₂ nw2) mδ (fun v => (two v).1) iδ Iδ iH IH
  have dN := diff_le s1 s2 (h1 := fun v => g w1 Y₁ v • Y₁ v) (h2 := fun v => g w2 Y₂ v • Y₂ v)
    (mg1.aestronglyMeasurable.smul mY1.aestronglyMeasurable)
    (mg2.aestronglyMeasurable.smul mY2.aestronglyMeasurable) A0 D0 H0
    (by linarith) lL Cl0 (gYb w1 Y₁ nw1) (gYb w2 Y₂ nw2) mδ (fun v => (two v).2) iδ Iδ iH IH
  have tot : Cl * D * (2 * √A) + 4 * √A * H ≤ Δ * √s := by
    have e : Cl * D * (2 * √A) + 4 * √A * H = √A * √K0 * (8 * (R + 1) * s + 4 * √s) := by
      rw [hCl, hD, hH]
      ring
    have le : 8 * (R + 1) * s + 4 * √s ≤ (8 * (R + 1) + 4) * √s := by
      have := mul_le_mul_of_nonneg_left ss (show 0 ≤ 8 * (R + 1) by linarith)
      linarith
    rw [e, hΔ, mul_assoc (√A * √K0)]
    exact mul_le_mul_of_nonneg_left le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have dm' : ‖m1 - m2‖ ≤ Δ * √s := dm.trans tot
  have dN' : ‖N1 - N2‖ ≤ Δ * √s := dN.trans tot
  have Ds : 0 ≤ Δ * √s := mul_nonneg Δ0 (Real.sqrt_nonneg _)
  have split : m1⁻¹ • N1 - m2⁻¹ • N2 = m1⁻¹ • (N1 - N2) + (m1⁻¹ * (m2 - m1)) • (m2⁻¹ • N2) := by
    have e : m1⁻¹ * (m2 - m1) * m2⁻¹ = m1⁻¹ - m2⁻¹ := by
      field_simp
    rw [smul_smul, e, smul_sub, sub_smul]
    abel
  rw [cm1, cm2, split]
  have t1 : ‖m1⁻¹ • (N1 - N2)‖ ≤ Δ * √s / μ0 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg m10.le, div_eq_inv_mul]
    exact mul_le_mul (inv m1 low1) dN' (norm_nonneg _) (inv_nonneg.2 μ00.le)
  have t2 : ‖(m1⁻¹ * (m2 - m1)) • (m2⁻¹ • N2)‖ ≤ (μ0⁻¹ * (Δ * √s)) * (A / μ0) := by
    rw [norm_smul, norm_mul, norm_inv, Real.norm_of_nonneg m10.le, norm_sub_rev]
    exact mul_le_mul (mul_le_mul (inv m1 low1) dm' (norm_nonneg _) (inv_nonneg.2 μ00.le))
      (nB m2 N2 low2 nN2) (norm_nonneg _) (mul_nonneg (inv_nonneg.2 μ00.le) Ds)
  refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have e : Δ * √s / μ0 + μ0⁻¹ * (Δ * √s) * (A / μ0) = (Δ / μ0 + A * Δ / μ0 ^ 2) * √s := by
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end SGF.Transfer
