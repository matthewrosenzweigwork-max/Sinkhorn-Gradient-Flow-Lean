module

public import SinkhornGradientFlow.Independent.TransferLabel

/-! # Lemma `ng:lem:transfer-rows` (line 15378): the pieces of the comparison at one label -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Transfer

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- the coefficient one -/
def one : Coeff := ⟨1, one_pos⟩

/-- integration against a plan with density `e^s` -/
lemma integral_expPlan {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂}
    {s : Ω₁ × Ω₂ → ℝ} (hs : Measurable s) (F : Ω₁ × Ω₂ → ℝ) :
    ∫ z, F z ∂(expPlan l₁ l₂ s) = ∫ z, Real.exp (s z) * F z ∂(l₁.prod l₂) := by
  unfold expPlan
  rw [integral_withDensity_eq_integral_toReal_smul hs.exp.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- the elementary inequality behind the symmetrised entropy -/
lemma sq_exp_half_sub_le (a b : ℝ) :
    (√(Real.exp a) - √(Real.exp b)) ^ 2 ≤ 4⁻¹ * ((a - b) * (Real.exp a - Real.exp b)) := by
  wlog h : b ≤ a generalizing a b
  · have := this b a (le_of_not_ge h)
    nlinarith only [this]
  have ea : √(Real.exp a) = Real.exp (a / 2) := (Real.exp_half a).symm
  have eb : √(Real.exp b) = Real.exp (b / 2) := (Real.exp_half b).symm
  set x := Real.exp (a / 2) with hx
  set y := Real.exp (b / 2) with hy
  have x0 : 0 < x := Real.exp_pos _
  have y0 : 0 < y := Real.exp_pos _
  have xx : Real.exp a = x * x := by rw [hx, ← Real.exp_add, add_halves]
  have yy : Real.exp b = y * y := by rw [hy, ← Real.exp_add, add_halves]
  have yx : y ≤ x := Real.exp_le_exp.2 (by linarith)
  have key : 4 * (x - y) ≤ (a - b) * (x + y) := by
    set z := x / y - 1 with hz
    have z0 : 0 ≤ z := by
      rw [hz, sub_nonneg, le_div_iff₀ y0, one_mul]
      exact yx
    have l := Real.le_log_one_add_of_nonneg z0
    have e : Real.log (1 + z) = (a - b) / 2 := by
      have : 1 + z = Real.exp ((a - b) / 2) := by
        rw [hz, add_sub_cancel, hx, hy, ← Real.exp_sub]
        congr 1
        ring
      rw [this, Real.log_exp]
    rw [e, div_le_iff₀ (by linarith)] at l
    have zy : z * y = x - y := by
      rw [hz, sub_mul, div_mul_cancel₀ _ y0.ne', one_mul]
    have := mul_le_mul_of_nonneg_right l y0.le
    have e2 : (a - b) / 2 * (z + 2) * y = (a - b) / 2 * (x + y) := by linear_combination ((a - b) / 2) * zy
    nlinarith only [this, zy, e2]
  rw [ea, eb, xx, yy]
  have := mul_le_mul_of_nonneg_left key (sub_nonneg.2 yx)
  nlinarith only [this]


/-- a bound of a nonnegative integral gives integrability -/
lemma int_of_lintegral_le {Ω₂ : Type} [MeasurableSpace Ω₂] (l₂ : Measure Ω₂) (H : Ω₂ → ℝ) (C : ℝ)
    (mH : Measurable H) (H0 : ∀ v, 0 ≤ H v) (C0 : 0 ≤ C)
    (h : ∫⁻ v, ENNReal.ofReal (H v) ∂l₂ ≤ ENNReal.ofReal C) : Integrable H l₂ ∧ ∫ v, H v ∂l₂ ≤ C := by
  have i : Integrable H l₂ :=
    (lintegral_ofReal_ne_top_iff_integrable mH.aestronglyMeasurable (.of_forall H0)).1
      (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall H0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff C0).1 h

/-- **the symmetrised relative entropy of the two label plans** controls the Hellinger distance -/
lemma hellinger {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (l₁ : Measure Ω₁) (l₂ : Measure Ω₂)
    [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂] {q₁ ν₁ q₂ ν₂ : PTwo V} {f₁ g₁ f₂ g₂ : V → ℝ}
    (h₁ : IsDualPair one q₁ ν₁ f₁ g₁) (h₂ : IsDualPair one q₂ ν₂ f₂ g₂) {X₁ X₂ : Ω₁ → V} {Y₁ Y₂ : Ω₂ → V}
    (mX1 : Measurable X₁) (mX2 : Measurable X₂) (mY1 : Measurable Y₁) (mY2 : Measurable Y₂)
    (pX1 : MeasurePreserving X₁ l₁ q₁.meas) (pX2 : MeasurePreserving X₂ l₁ q₂.meas)
    (pY1 : MeasurePreserving Y₁ l₂ ν₁.meas) (pY2 : MeasurePreserving Y₂ l₂ ν₂.meas) {B s : ℝ} (B0 : 0 < B)
    (s0 : 0 < s) (iX2 : ∫ u, ‖X₂ u‖ ^ 2 ∂l₁ ≤ B ^ 2) (iY1 : ∫ v, ‖Y₁ v‖ ^ 2 ∂l₂ ≤ B ^ 2)
    (dX : ∫ u, ‖X₁ u - X₂ u‖ ^ 2 ∂l₁ ≤ s ^ 2) (dY : ∫ v, ‖Y₁ v - Y₂ v‖ ^ 2 ∂l₂ ≤ s ^ 2) :
    Integrable (fun z => (√(Real.exp (labelExp one f₁ g₁ X₁ Y₁ z))
        - √(Real.exp (labelExp one f₂ g₂ X₂ Y₂ z))) ^ 2) (l₁.prod l₂) ∧
      ∫ z, (√(Real.exp (labelExp one f₁ g₁ X₁ Y₁ z))
        - √(Real.exp (labelExp one f₂ g₂ X₂ Y₂ z))) ^ 2 ∂(l₁.prod l₂) ≤ B * s := by
  have LX1 : MemLp X₁ 2 l₁ := q₁.memLp_id.comp_measurePreserving pX1
  have LX2 : MemLp X₂ 2 l₁ := q₂.memLp_id.comp_measurePreserving pX2
  have LY1 : MemLp Y₁ 2 l₂ := ν₁.memLp_id.comp_measurePreserving pY1
  have LY2 : MemLp Y₂ 2 l₂ := ν₂.memLp_id.comp_measurePreserving pY2
  set e1 := labelExp one f₁ g₁ X₁ Y₁ with he1
  set e2 := labelExp one f₂ g₂ X₂ Y₂ with he2
  have me1 : Measurable e1 := h₁.measurable_label mX1 mY1
  have me2 : Measurable e2 := h₂.measurable_label mX2 mY2
  have c1 : IsCoupling (expPlan l₁ l₂ e1) l₁ l₂ := h₁.isCoupling_label pX1 pY1
  have c2 : IsCoupling (expPlan l₁ l₂ e2) l₁ l₂ := h₂.isCoupling_label pX2 pY2
  -- the symmetrised relative entropy
  set k : Ω₁ × Ω₂ → ℝ := fun z => ⟪X₁ z.1, Y₁ z.2⟫ - ⟪X₂ z.1, Y₂ z.2⟫ with hk
  have kbound : ∀ (π : Measure (Ω₁ × Ω₂)), IsCoupling π l₁ l₂ → Integrable k π ∧ |∫ z, k z ∂π| ≤ 2 * (B * s) := by
    intro π hπ
    have pf := hπ.measurePreserving_fst
    have ps := hπ.measurePreserving_snd
    have prod : ∀ (a : Ω₁ → V) (b : Ω₂ → V), Measurable a → Measurable b → MemLp a 2 l₁ → MemLp b 2 l₂ →
        ∀ A' B' : ℝ, 0 < A' → 0 < B' → ∫ u, ‖a u‖ ^ 2 ∂l₁ ≤ A' ^ 2 → ∫ v, ‖b v‖ ^ 2 ∂l₂ ≤ B' ^ 2 →
        Integrable (fun z => ‖a z.1‖ * ‖b z.2‖) π ∧ ∫ z, ‖a z.1‖ * ‖b z.2‖ ∂π ≤ A' * B' := by
      intro a b ma mb La Lb A' B' A0' B0' ha hb
      have La' : MemLp (fun z => ‖a z.1‖) 2 π := (La.comp_measurePreserving pf).norm
      have Lb' : MemLp (fun z => ‖b z.2‖) 2 π := (Lb.comp_measurePreserving ps).norm
      have i : Integrable (fun z => ‖a z.1‖ * ‖b z.2‖) π := La'.integrable_mul Lb'
      refine ⟨i, integral_mul_le_of_sq A0' B0' i La'.integrable_sq Lb'.integrable_sq ?_ ?_⟩
      · refine le_of_eq_of_le ?_ ha
        have e := integral_map (μ := π) pf.measurable.aemeasurable (f := fun u => ‖a u‖ ^ 2)
          (ma.norm.pow_const 2).aestronglyMeasurable
        rw [pf.map_eq] at e
        exact e.symm
      · refine le_of_eq_of_le ?_ hb
        have e := integral_map (μ := π) ps.measurable.aemeasurable (f := fun v => ‖b v‖ ^ 2)
          (mb.norm.pow_const 2).aestronglyMeasurable
        rw [ps.map_eq] at e
        exact e.symm
    obtain ⟨i1, l1⟩ := prod (fun u => X₁ u - X₂ u) Y₁ (mX1.sub mX2) mY1 (LX1.sub LX2) LY1 s B s0 B0 dX iY1
    obtain ⟨i2, l2⟩ := prod X₂ (fun v => Y₁ v - Y₂ v) mX2 (mY1.sub mY2) LX2 (LY1.sub LY2) B s B0 s0 iX2 dY
    have le : ∀ z, |k z| ≤ ‖X₁ z.1 - X₂ z.1‖ * ‖Y₁ z.2‖ + ‖X₂ z.1‖ * ‖Y₁ z.2 - Y₂ z.2‖ := by
      intro z
      have e : k z = ⟪X₁ z.1 - X₂ z.1, Y₁ z.2⟫ + ⟪X₂ z.1, Y₁ z.2 - Y₂ z.2⟫ := by
        rw [hk, inner_sub_left, inner_sub_right]
        ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
    have i12 : Integrable (fun z => ‖X₁ z.1 - X₂ z.1‖ * ‖Y₁ z.2‖ + ‖X₂ z.1‖ * ‖Y₁ z.2 - Y₂ z.2‖) π := i1.add i2
    have mk : Measurable k := by
      rw [hk]
      exact ((mX1.comp measurable_fst).inner (mY1.comp measurable_snd)).sub
        ((mX2.comp measurable_fst).inner (mY2.comp measurable_snd))
    have ik : Integrable k π := i12.mono' mk.aestronglyMeasurable (.of_forall le)
    refine ⟨ik, ?_⟩
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le i12 (.of_forall le)).trans ?_
    rw [integral_add i1 i2]
    linarith [mul_comm s B]
  have k1 := kbound _ c1
  have k2 := kbound _ c2
  have kk : ∀ z, k z = ⟪X₁ z.1, Y₁ z.2⟫ / one.1 - ⟪X₂ z.1, Y₂ z.2⟫ / one.1 := fun z => by
    change k z = ⟪X₁ z.1, Y₁ z.2⟫ / 1 - ⟪X₂ z.1, Y₂ z.2⟫ / 1
    rw [div_one, div_one]
  obtain ⟨j1, j2, j3⟩ := h₁.label_transfer h₂ pX1 pY1 pX2 pY2 kk k1.1 k2.1
  rw [← he1, ← he2] at j1 j2 j3
  have r1 : Integrable (fun z => Real.exp (e1 z) * (e1 z - e2 z)) (l₁.prod l₂) :=
    (integrable_expPlan_iff me1).1 j1
  have r2 : Integrable (fun z => Real.exp (e2 z) * (e1 z - e2 z)) (l₁.prod l₂) :=
    (integrable_expPlan_iff me2).1 j2
  have r12 : Integrable (fun z => 4⁻¹ * (Real.exp (e1 z) * (e1 z - e2 z) - Real.exp (e2 z) * (e1 z - e2 z)))
      (l₁.prod l₂) := (r1.sub r2).const_mul _
  have pt : ∀ z, (√(Real.exp (e1 z)) - √(Real.exp (e2 z))) ^ 2
      ≤ 4⁻¹ * (Real.exp (e1 z) * (e1 z - e2 z) - Real.exp (e2 z) * (e1 z - e2 z)) := fun z => by
    refine (sq_exp_half_sub_le _ _).trans_eq ?_
    ring
  have i0 : Integrable (fun z => (√(Real.exp (e1 z)) - √(Real.exp (e2 z))) ^ 2) (l₁.prod l₂) := by
    refine r12.mono' ?_ (.of_forall fun z => ?_)
    · exact ((me1.exp.sqrt.sub me2.exp.sqrt).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (pow_two_nonneg _)]
      exact pt z
  refine ⟨i0, (integral_mono i0 r12 pt).trans ?_⟩
  rw [integral_const_mul, integral_sub r1 r2, ← integral_expPlan me1, ← integral_expPlan me2, j3]
  have a1 := (abs_le.1 k1.2).2
  have a2 := (abs_le.1 k2.2).1
  linarith

/-- **the two integrands are close**: the exponential weights and their first moments -/
lemma close_integrands {Ω₂ : Type} {R : ℝ} (R1 : 1 ≤ R) (x x₁ x₂ : V) (Y₁ Y₂ : Ω₂ → V)
    (nw1 : ‖x - x₁‖ ≤ R) (nw2 : ‖x - x₂‖ ≤ R) (v : Ω₂) :
    (‖g (x - x₁) Y₁ v - g (x - x₂) Y₂ v‖ ≤ 2 * (R + 1) * (‖x₁ - x₂‖ + ‖Y₁ v - Y₂ v‖)
        * (Real.exp ((R + 4) * ‖Y₁ v‖) + Real.exp ((R + 4) * ‖Y₂ v‖))) ∧
      ‖g (x - x₁) Y₁ v • Y₁ v - g (x - x₂) Y₂ v • Y₂ v‖ ≤ 2 * (R + 1) * (‖x₁ - x₂‖ + ‖Y₁ v - Y₂ v‖)
        * (Real.exp ((R + 4) * ‖Y₁ v‖) + Real.exp ((R + 4) * ‖Y₂ v‖)) := by
  have R0 : 0 ≤ R := zero_le_one.trans R1
  set w1 := x - x₁ with hw1
  set w2 := x - x₂ with hw2
  set δ : Ω₂ → ℝ := fun v => ‖x₁ - x₂‖ + ‖Y₁ v - Y₂ v‖ with hδ
  change (‖g w1 Y₁ v - g w2 Y₂ v‖ ≤ 2 * (R + 1) * δ v
      * (Real.exp ((R + 4) * ‖Y₁ v‖) + Real.exp ((R + 4) * ‖Y₂ v‖))) ∧
    ‖g w1 Y₁ v • Y₁ v - g w2 Y₂ v • Y₂ v‖ ≤ 2 * (R + 1) * δ v
      * (Real.exp ((R + 4) * ‖Y₁ v‖) + Real.exp ((R + 4) * ‖Y₂ v‖))
  set Cl : ℝ := 2 * (R + 1) with hCl
  set r1 := ‖Y₁ v‖ with hr1
  set r2 := ‖Y₂ v‖ with hr2
  have r10 : 0 ≤ r1 := norm_nonneg _
  have r20 : 0 ≤ r2 := norm_nonneg _
  have δ0 : 0 ≤ δ v := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set E := Real.exp (R * r1) + Real.exp (R * r2) with hE
  have E0 : 0 ≤ E := add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have g1 : g w1 Y₁ v ≤ Real.exp (R * r1) := g_le nw1 _ _
  have g2 : g w2 Y₂ v ≤ Real.exp (R * r2) := g_le nw2 _ _
  have a12 : |⟪w1, Y₁ v⟫ - ⟪w2, Y₂ v⟫| ≤ R * δ v * (1 + r2) := by
    have e : ⟪w1, Y₁ v⟫ - ⟪w2, Y₂ v⟫ = ⟪w1, Y₁ v - Y₂ v⟫ + ⟪x₂ - x₁, Y₂ v⟫ := by
      rw [hw1, hw2]
      simp only [inner_sub_left, inner_sub_right]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)).trans ?_)
    rw [norm_sub_rev x₂, ← hr2]
    have h1' := mul_le_mul_of_nonneg_right nw1 (norm_nonneg (Y₁ v - Y₂ v))
    have R1 : 1 ≤ R := by linarith
    refine (add_le_add h1' le_rfl).trans ?_
    rw [hδ]
    have a := norm_nonneg (x₁ - x₂)
    have b := norm_nonneg (Y₁ v - Y₂ v)
    have t1 := mul_nonneg (sub_nonneg.2 R1) a
    have t2 := mul_nonneg (mul_nonneg R0 r20) b
    have t3 := mul_nonneg (mul_nonneg (sub_nonneg.2 R1) r20) a
    nlinarith only [t1, t2, t3, mul_nonneg r20 a, mul_nonneg R0 a]
  have dg : |g w1 Y₁ v - g w2 Y₂ v| ≤ R * δ v * (1 + r2) * E := by
    have key : ∀ a b : ℝ, b ≤ a → Real.exp a - Real.exp b ≤ (a - b) * Real.exp a := by
      intro a b h
      have h1' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
      rw [← Real.exp_add, add_sub_cancel] at h1'
      nlinarith only [h1']
    have sym : |g w1 Y₁ v - g w2 Y₂ v| ≤ |⟪w1, Y₁ v⟫ - ⟪w2, Y₂ v⟫| * (g w1 Y₁ v + g w2 Y₂ v) := by
      unfold g
      set a := ⟪w1, Y₁ v⟫
      set b := ⟪w2, Y₂ v⟫
      rcases le_total b a with h | h
      · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
        exact (key a b h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le)
          (sub_nonneg.2 h))
      · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)),
          abs_of_nonneg (sub_nonneg.2 h)]
        exact (key b a h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le)
          (sub_nonneg.2 h))
    exact sym.trans (mul_le_mul a12 (add_le_add g1 g2)
      (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg R0 δ0) (by linarith)))
  -- the common majorant
  have maj : (R + 1) * δ v * ((1 + r1) * (1 + r2)) * E
      ≤ Cl * δ v * (Real.exp ((R + 4) * r1) + Real.exp ((R + 4) * r2)) := by
    have pr : (1 + r1) * (1 + r2) ≤ Real.exp (r1 + r2) := by
      rw [Real.exp_add]
      exact mul_le_mul (by linarith [Real.add_one_le_exp r1]) (by linarith [Real.add_one_le_exp r2])
        (by linarith) (Real.exp_pos _).le
    have mix : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ R + 4 →
        Real.exp (a * r1 + b * r2) ≤ Real.exp ((R + 4) * r1) + Real.exp ((R + 4) * r2) := by
      intro a b a0 b0 ab
      rcases le_total r1 r2 with h | h
      · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
        have h1' := mul_le_mul_of_nonneg_left h a0
        have h2' := mul_le_mul_of_nonneg_right ab r20
        linarith only [h1', h2']
      · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        have h1' := mul_le_mul_of_nonneg_left h b0
        have h2' := mul_le_mul_of_nonneg_right ab r10
        linarith only [h1', h2']
    have m1' := mix (R + 1) 1 (by linarith) zero_le_one (by linarith)
    have m2' := mix 1 (R + 1) zero_le_one (by linarith) (by linarith)
    have prod : (1 + r1) * (1 + r2) * E ≤ 2 * (Real.exp ((R + 4) * r1) + Real.exp ((R + 4) * r2)) := by
      refine (mul_le_mul_of_nonneg_right pr E0).trans ?_
      rw [hE, mul_add, ← Real.exp_add, ← Real.exp_add]
      have e1' : r1 + r2 + R * r1 = (R + 1) * r1 + 1 * r2 := by ring
      have e2' : r1 + r2 + R * r2 = 1 * r1 + (R + 1) * r2 := by ring
      rw [e1', e2', two_mul]
      exact add_le_add m1' m2'
    have := mul_le_mul_of_nonneg_left prod (mul_nonneg (show 0 ≤ R + 1 by linarith) δ0)
    rw [hCl]
    nlinarith only [this]
  have big : (1 + r2) ≤ (1 + r1) * (1 + r2) := le_mul_of_one_le_left (by linarith) (by linarith)
  constructor
  · rw [Real.norm_eq_abs]
    refine dg.trans (le_trans ?_ maj)
    refine mul_le_mul_of_nonneg_right ?_ E0
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) δ0) big (by linarith)
      (mul_nonneg (by linarith) δ0)
  · have e : g w1 Y₁ v • Y₁ v - g w2 Y₂ v • Y₂ v
        = (g w1 Y₁ v - g w2 Y₂ v) • Y₁ v + g w2 Y₂ v • (Y₁ v - Y₂ v) := by
      rw [sub_smul, smul_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (le_trans ?_ maj)
    rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (show 0 ≤ g w2 Y₂ v from (Real.exp_pos _).le), ← hr1]
    have dY' : ‖Y₁ v - Y₂ v‖ ≤ δ v := le_add_of_nonneg_left (norm_nonneg _)
    have t1 := mul_le_mul_of_nonneg_right dg r10
    have t2 : g w2 Y₂ v * ‖Y₁ v - Y₂ v‖ ≤ E * δ v :=
      mul_le_mul (g2.trans (le_add_of_nonneg_left (Real.exp_pos _).le)) dY' (norm_nonneg _) E0
    refine (add_le_add t1 t2).trans ?_
    have inner : R * (1 + r2) * r1 + 1 ≤ (R + 1) * ((1 + r1) * (1 + r2)) := by
      nlinarith only [mul_nonneg R0 r20, mul_nonneg R0 r10, mul_nonneg r10 r20, R0, r10, r20,
        mul_nonneg (mul_nonneg R0 r10) r20]
    have := mul_le_mul_of_nonneg_left inner (mul_nonneg δ0 E0)
    nlinarith only [this]

/-- the exponential moment of the target under a row, from the shifted Gaussian moment -/
lemma row_expMoment {Ω₂ : Type} [MeasurableSpace Ω₂] (l₂ : Measure Ω₂) {c κ K0 Lam : ℝ} (c0 : 0 < c) (κ0 : 0 ≤ κ)
    (κ1 : κ ≤ 1) (K1 : 1 ≤ K0) {ρ : Ω₂ → ℝ} (me' : Measurable ρ) (ρ0 : ∀ v, 0 ≤ ρ v) {x₀ : V} {Y : Ω₂ → V}
    (mY : Measurable Y) (nX : ‖x₀‖ ^ 2 ≤ K0)
    (h : (∫⁻ v, ENNReal.ofReal (ρ v) * ENNReal.ofReal (Real.exp (c * ‖Y v - κ • x₀‖ ^ 2)) ∂l₂)
      ≤ ENNReal.ofReal K0) :
    Integrable (fun v => Real.exp (Lam * ‖Y v‖) * ρ v) l₂ ∧
      ∫ v, Real.exp (Lam * ‖Y v‖) * ρ v ∂l₂
        ≤ Real.exp (Lam ^ 2 / (2 * c)) * (Real.exp (c * K0 ^ 2) * K0) := by
  have K00 : 0 ≤ K0 := zero_le_one.trans K1
  set A : ℝ := Real.exp (Lam ^ 2 / (2 * c)) * (Real.exp (c * K0 ^ 2) * K0) with hA
  have h0 : Integrable (fun v => Real.exp (c * ‖Y v - κ • x₀‖ ^ 2) * ρ v) l₂ ∧
      ∫ v, Real.exp (c * ‖Y v - κ • x₀‖ ^ 2) * ρ v ∂l₂ ≤ K0 := by
    refine int_of_lintegral_le l₂ _ _ ((((mY.sub_const _).norm.pow_const 2).const_mul c).exp.mul me')
      (fun v => mul_nonneg (Real.exp_pos _).le (ρ0 v)) K00 ?_
    refine le_of_eq_of_le (lintegral_congr fun v => ?_) h
    rw [mul_comm, ENNReal.ofReal_mul (ρ0 v)]
  have pt : ∀ v, Real.exp (Lam * ‖Y v‖) * ρ v
      ≤ Real.exp (Lam ^ 2 / (2 * c)) * Real.exp (c * K0 ^ 2)
        * (Real.exp (c * ‖Y v - κ • x₀‖ ^ 2) * ρ v) := by
    intro v
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (ρ0 v)
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1' : Lam * ‖Y v‖ ≤ Lam ^ 2 / (2 * c) + c / 2 * ‖Y v‖ ^ 2 := by
      have s := sq_nonneg (Lam - c * ‖Y v‖)
      have e : Lam ^ 2 / (2 * c) + c / 2 * ‖Y v‖ ^ 2 - Lam * ‖Y v‖ = (Lam - c * ‖Y v‖) ^ 2 / (2 * c) := by
        field_simp
        ring
      have : 0 ≤ (Lam - c * ‖Y v‖) ^ 2 / (2 * c) := div_nonneg s (by linarith)
      linarith
    have h2' : ‖Y v‖ ^ 2 ≤ 2 * ‖Y v - κ • x₀‖ ^ 2 + 2 * K0 ^ 2 := by
      have t : ‖Y v‖ ≤ ‖Y v - κ • x₀‖ + ‖κ • x₀‖ := by
        have := norm_add_le (Y v - κ • x₀) (κ • x₀)
        rwa [sub_add_cancel] at this
      have k : ‖κ • x₀‖ ≤ K0 := by
        rw [norm_smul, Real.norm_of_nonneg κ0]
        refine (mul_le_of_le_one_left (norm_nonneg _) κ1).trans ?_
        nlinarith only [nX, K1, norm_nonneg (x₀), sq_nonneg (‖x₀‖ - 1)]
      have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
      have k2 := pow_le_pow_left₀ (norm_nonneg _) k 2
      nlinarith only [t2, k2, sq_nonneg (‖Y v - κ • x₀‖ - ‖κ • x₀‖)]
    have h3 := mul_le_mul_of_nonneg_left h2' (show 0 ≤ c / 2 by linarith)
    nlinarith only [h1', h3]
  have i : Integrable (fun v => Real.exp (Lam * ‖Y v‖) * ρ v) l₂ := by
    refine (h0.1.const_mul (Real.exp (Lam ^ 2 / (2 * c)) * Real.exp (c * K0 ^ 2))).mono'
      ((mY.norm.const_mul _).exp.mul me').aestronglyMeasurable (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (ρ0 v))]
    exact pt v
  refine ⟨i, (integral_mono i (h0.1.const_mul _) pt).trans ?_⟩
  rw [integral_const_mul, hA, mul_assoc (Real.exp (Lam ^ 2 / (2 * c)))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left h0.2 (Real.exp_pos _).le

/-- **one side**: the conditional mean as a tilted quotient at the chosen label, its bound and that of its
derivative -/
lemma side_row {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₂] {l₂ : Measure Ω₂} [IsProbabilityMeasure l₂] {Lam A R : ℝ}
    (A0 : 0 < A) (R0 : 0 ≤ R) (RL : R + 2 ≤ Lam) {q ν : PTwo V} {f g' : V → ℝ} (hd : IsDualPair one q ν f g')
    (hν : HasGaussianMoment ν.meas ∨ ν = q) (X : Ω₁ → V) (Y : Ω₂ → V) (mY : Measurable Y)
    (pY : MeasurePreserving Y l₂ ν.meas) (u : Ω₁) (s : Side l₂ V Lam A) (sY : s.Y = Y)
    (sρ : s.ρ = fun v => Real.exp (labelExp one f g' X Y (u, v))) (x : V) (hw : ‖x - X u‖ ≤ R) :
    Real.exp (-(R * A)) ≤ (∫ v, s.ρ v * g (x - X u) Y v ∂l₂) ∧
    condMean one q ν x = (∫ v, s.ρ v * g (x - X u) Y v ∂l₂)⁻¹ • ∫ v, s.ρ v • (g (x - X u) Y v • Y v) ∂l₂ ∧
    ‖∫ v, s.ρ v • (g (x - X u) Y v • Y v) ∂l₂‖ ≤ A ∧
    ‖fderiv ℝ (condMean one q ν) x‖ ≤ A / Real.exp (-(R * A)) := by
  set μ0 : ℝ := Real.exp (-(R * A)) with hμ0
  have μ00 : 0 < μ0 := Real.exp_pos _
  have Am : 0 ≤ A / μ0 := div_nonneg A0.le μ00.le
  set w := x - X u with hw'
  have low : μ0 ≤ ∫ v, s.ρ v * g w Y v ∂l₂ := by
    have h := mass_ge s R0 hw RL
    rwa [sY] at h
  have m0 : 0 < ∫ v, s.ρ v * g w Y v ∂l₂ := μ00.trans_le low
  set c0' : ℝ := Real.exp (f (X u)) with hc0
  have expo : ∀ v, Real.exp ((⟪x, Y v⟫ - g' (Y v)) / one.1) = c0' * (s.ρ v * g w Y v) := by
    intro v
    rw [sρ, hc0]
    change Real.exp ((⟪x, Y v⟫ - g' (Y v)) / 1)
      = Real.exp (f (X u)) * (Real.exp ((⟪X u, Y v⟫ - f (X u) - g' (Y v)) / 1) * Real.exp ⟪w, Y v⟫)
    rw [← Real.exp_add, ← Real.exp_add, hw', inner_sub_left]
    congr 1
    ring
  have mg' := hd.measurable_right
  have push : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (H : V → G), AEStronglyMeasurable H ν.meas →
      ∫ y, H y ∂(rowLaw one ν g' x)
        = (∫ v, s.ρ v * g w Y v ∂l₂)⁻¹ • ∫ v, s.ρ v • (g w Y v • H (Y v)) ∂l₂ := by
    intro G _ _ H mH
    have me : Measurable fun y => (⟪x, y⟫ - g' y) / one.1 := by fun_prop
    have Z : ∫ y, Real.exp ((⟪x, y⟫ - g' y) / one.1) ∂ν.meas = c0' * ∫ v, s.ρ v * g w Y v ∂l₂ := by
      rw [← pY.map_eq, integral_map pY.measurable.aemeasurable me.exp.aestronglyMeasurable,
        ← integral_const_mul]
      exact integral_congr_ae (.of_forall expo)
    unfold rowLaw
    rw [integral_tilted, Z]
    have mI : AEStronglyMeasurable (fun y => (Real.exp ((⟪x, y⟫ - g' y) / one.1)
        / (c0' * ∫ v, s.ρ v * g w Y v ∂l₂)) • H y) ν.meas :=
      (me.exp.div_const _).aestronglyMeasurable.smul mH
    rw [← pY.map_eq] at mI ⊢
    rw [integral_map pY.measurable.aemeasurable mI, ← integral_smul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    dsimp only
    rw [expo, mul_div_mul_left _ _ (show c0' ≠ 0 from (Real.exp_pos _).ne'), smul_smul, smul_smul]
    congr 1
    rw [div_eq_inv_mul, mul_assoc]
  have bdg : ∀ v, ‖g w Y v • Y v‖ ≤ Real.exp ((R + 1) * ‖Y v‖) := by
    intro v
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ g w Y v from (Real.exp_pos _).le), add_mul, one_mul,
      Real.exp_add]
    refine mul_le_mul (g_le hw _ _) ?_ (norm_nonneg _) (Real.exp_pos _).le
    linarith [Real.add_one_le_exp ‖Y v‖]
  have mg : Measurable (g w Y) := measurable_g w mY
  have R1L : R + 1 ≤ Lam := by linarith
  have R2L : R + 2 ≤ Lam := RL
  have N := s.dom (h := fun v => g w Y v • Y v) (mg.aestronglyMeasurable.smul mY.aestronglyMeasurable)
    R1L (by rw [sY]; exact bdg)
  have cm : condMean one q ν x = (∫ v, s.ρ v * g w Y v ∂l₂)⁻¹ • ∫ v, s.ρ v • (g w Y v • Y v) ∂l₂ := by
    rw [hd.condMean_eq, push (fun y => y) aestronglyMeasurable_id]
  refine ⟨low, cm, N.2.1, ?_⟩
  have M2 : ∫ y, ‖y‖ ^ 2 ∂(rowLaw one ν g' x) ≤ A / μ0 := by
    rw [push (fun y => ‖y‖ ^ 2) (by fun_prop), smul_eq_mul]
    have bd2 : ∀ v, ‖g w Y v • ‖Y v‖ ^ 2‖ ≤ Real.exp ((R + 2) * ‖s.Y v‖) := by
      intro v
      rw [sY, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (show 0 ≤ g w Y v from (Real.exp_pos _).le)
        (pow_two_nonneg _)), add_mul, Real.exp_add]
      refine mul_le_mul (g_le hw _ _) ?_ (pow_two_nonneg _) (Real.exp_pos _).le
      have h := Real.add_one_le_exp ‖Y v‖
      have h2 := pow_le_pow_left₀ (norm_nonneg (Y v)) (show ‖Y v‖ ≤ Real.exp ‖Y v‖ by linarith) 2
      rwa [← Real.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at h2
    have D2 := s.dom (h := fun v => g w Y v • ‖Y v‖ ^ 2)
      (mg.aestronglyMeasurable.smul (mY.norm.pow_const 2).aestronglyMeasurable) R2L bd2
    have le : ∫ v, s.ρ v • (g w Y v • ‖Y v‖ ^ 2) ∂l₂ ≤ A := (le_abs_self _).trans D2.2.1
    rw [inv_mul_eq_div]
    have nn : 0 ≤ ∫ v, s.ρ v • (g w Y v • ‖Y v‖ ^ 2) ∂l₂ := integral_nonneg fun v =>
      mul_nonneg (s.nonneg v) (mul_nonneg (show 0 ≤ g w Y v from (Real.exp_pos _).le) (pow_two_nonneg _))
    exact div_le_div₀ A0.le le μ00 low
  have d := norm_fderiv_condMean_le one hd hν x Am M2
  change _ ≤ (A / μ0) / 1 at d
  rwa [div_one] at d

end SGF.Transfer
