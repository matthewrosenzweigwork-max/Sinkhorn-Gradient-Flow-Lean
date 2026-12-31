module

public import SinkhornGradientFlow.Slow.InitTools
import SinkhornGradientFlow.Independent.PairMoments

/-! # Proposition C.11: the bounds, the moments and the energy at the initial time (l. 17667–17670 and 17789–17797) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

theorem exists_ext {A : Type*} (I : Finset A) (b : I → ℝ) : ∃ b' : A → ℝ, b = fun γ : I => b' γ := by
  classical
  exact ⟨fun γ => if h : γ ∈ I then b ⟨γ, h⟩ else 0, funext fun γ => by simp⟩

namespace Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- integrability under `Law(X_*)` on a space with labels -/
theorem Space.integrable_star (Λ : D.Space) {f : Jt J e e' → ℝ} (h : Integrable f D.star) : Integrable (fun w => f (D.at' (Λ.lab w).1 (Λ.lab w).2)) Λ.P := by
  rw [star_map] at h
  have h1 := (integrable_map_measure h.1 measurable_at'.aemeasurable).1 h
  rw [← Λ.law.map_eq] at h1
  exact (integrable_map_measure h1.1 Λ.law.aemeasurable).1 h1

/-- the means of polynomials at the initial time -/
theorem init_mean {A : Type*} (I : Finset A) (f : A → Jt J e e' → ℝ) (hf : ∀ α, ∃ p : MvPolynomial (Bx J e e' ⊕ Unit) ℝ, f α = fun x => MvPolynomial.eval (fun i => x i) p) :
    ∃ Cc : ℝ, 0 < Cc ∧ ∀ Ccut ≥ Cc, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, 0 ≤ EndText.cutL Ccut t ∧ ∀ (s : D.Selection) (cs : ℝ) (Λ : D.Space) (Z : State s cs Ccut t Λ), (∀ᵐ w ∂Λ.P, ‖Z.zeta w‖ ≤ t ^ 26 ∧
      |Z.H w - EndText.clip (D.L Ccut t) (Λ.lab w).2| ≤ t ^ 26) → ∀ α ∈ I, |∫ w, f α (Z.X w) ∂Λ.P - ∫ x, f α x ∂D.star| ≤ cP Ccut t C * t ^ 26 := by
  obtain ⟨C₁, K₁, N, C₁0, K₁0, h1⟩ := near_label (D := D) I f hf
  obtain ⟨Cc, K₂, Cc0, K₂0, h2⟩ := tail_power D.B N 26
  refine ⟨Cc, Cc0, fun Ccut hC => ?_⟩
  obtain ⟨t₁, t10, t11, h3⟩ := cut_large (lt_of_lt_of_le Cc0 hC) 1
  obtain ⟨C, -, hP⟩ : Pl Ccut fun t => C₁ * EndText.cutL Ccut t ^ N + K₁ * K₂ := by pl
  refine ⟨C, t₁, t10, fun t ht => ?_⟩
  have L1 := h3 t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le t11⟩
  refine ⟨by linarith, fun s cs Λ Z hZ α hα => ?_⟩
  have hc := (le_abs_self _).trans (hP t (by linarith))
  obtain ⟨p, hp⟩ := hf α
  have cf : Continuous (f α) := by rw [hp]; exact (contDiff_eval p (n := 0)).continuous
  have i1 : Integrable (fun w => f α (Z.X w)) Λ.P := Z.integrable_comp cf
  have i2 : Integrable (fun w => f α (D.at' (Λ.lab w).1 (Λ.lab w).2)) Λ.P := Λ.integrable_star (by rw [hp]; exact integrable_star_eval p)
  obtain ⟨j1, j2⟩ := h2 Ccut hC t ht'
  obtain ⟨l1, l2⟩ := Λ.integral_line (measurable_tail N _) j1
  have t26 : t ^ 26 ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg ht.1.le _, pow_le_one₀ ht.1.le ht'.2.le⟩
  have b : ∀ᵐ w ∂Λ.P, |f α (Z.X w) - f α (D.at' (Λ.lab w).1 (Λ.lab w).2)| ≤ C₁ * EndText.cutL Ccut t ^ N * t ^ 26 + K₁ * tail N (EndText.cutL Ccut t) (Λ.lab w).2 :=
    hZ.mono fun w hw => h1 _ L1 _ t26 _ _ _ hw.1 hw.2 α hα
  rw [Λ.integral_star cf.measurable, ← integral_sub i1 i2]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (i1.sub i2).abs ((integrable_const _).add (l1.const_mul K₁)) b).trans ?_)
  rw [integral_add' (integrable_const _) (l1.const_mul K₁), integral_const, integral_const_mul, l2, probReal_univ, one_smul]
  have h4 := mul_le_mul_of_nonneg_left j2 K₁0
  have h5 := mul_le_mul_of_nonneg_right hc t26.1
  linarith

theorem monomial_poly (α : Ix J e e') : ∃ p : MvPolynomial (Bx J e e' ⊕ Unit) ℝ, (monomialAt α : Jt J e e' → ℝ) = fun x => MvPolynomial.eval (fun i => x i) p := ⟨_, monomialAt_eq_eval α⟩

theorem dLast_poly (α : Ix J e e') : ∃ p : MvPolynomial (Bx J e e' ⊕ Unit) ℝ, (dLast α : Jt J e e' → ℝ) = fun x => MvPolynomial.eval (fun i => x i) p := by
  classical
  refine ⟨MvPolynomial.pderiv (.inr ()) (MvPolynomial.monomial α 1), funext fun x => ?_⟩
  rw [← lastCoord_gradient_monomialAt, monomialAt_eq_eval, (hasGradientAt_eval _ x).gradient]
  rfl

/-- the `L^400` norm of `G` is at most the supremum over the curve -/
theorem norm_G_le (Λ : D.Space) : eLpNorm (fun w => (Λ.lab w).2) 400 Λ.P ≤ ENNReal.ofReal D.top400 := by
  have pl : IsProbabilityMeasure (labelMeasure D.B D.S D.S') := by
    rw [← Λ.law.map_eq]; exact (Measure.isProbabilityMeasure_map_iff Λ.law.aemeasurable).2 inferInstance
  have mF : Measurable fun w : D.Lb => D.F w := (measurable_of_countable (nodeF D.h D.S D.S')).comp measurable_fst
  have iG : Integrable (fun g : ℝ => |g| ^ 400) (lineGaussian D.B) := by
    have : IsProbabilityMeasure (lineGaussian D.B) := by rw [CodePair.line_eq]; infer_instance
    have := ((tail_bound D.B 400).choose_spec.choose_spec.2.2 0 le_rfl).1.sub (integrable_const (1 : ℝ))
    exact this.congr (.of_forall fun g => add_sub_cancel_left _ _)
  have mG : MemLp (fun w : D.Lb => w.2) 400 (labelMeasure D.B D.S D.S') := by
    have h := (CodePair.integral_label D.pair (F := fun w : D.Lb => |w.2| ^ 400) (by fun_prop) fun _ => iG).1
    refine (memLp_norm_rpow_iff (q := 400) (p := 400) measurable_snd.aestronglyMeasurable (by norm_num) (by norm_num)).1 ?_
    rw [ENNReal.div_self (by norm_num) (by norm_num), memLp_one_iff_integrable]
    refine h.congr (.of_forall fun w => ?_)
    have h2 : ((400 : ℝ≥0∞).toReal) = ((400 : ℕ) : ℝ) := by norm_num
    change |w.2| ^ 400 = ‖w.2‖ ^ (400 : ℝ≥0∞).toReal
    rw [h2, Real.norm_eq_abs]
    exact (Real.rpow_natCast _ _).symm
  obtain ⟨M, hM⟩ : ∃ M, ∀ ij, |nodeF D.h D.S D.S' ij| ≤ M := ⟨∑ ij, |nodeF D.h D.S D.S' ij|, fun ij => Finset.single_le_sum (f := fun ij => |nodeF D.h D.S D.S' ij|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ij)⟩
  have b : ∀ ρ : Icc (0 : ℝ) 1, (eLpNorm (D.Y ρ) 400 (labelMeasure D.B D.S D.S')).toReal ≤ (ENNReal.ofReal M + eLpNorm (fun w : D.Lb => w.2) 400 (labelMeasure D.B D.S D.S')).toReal := fun ρ => by
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, mG.eLpNorm_ne_top⟩) ?_
    have h1 : eLpNorm (fun w : D.Lb => (ρ : ℝ) * D.F w) 400 (labelMeasure D.B D.S D.S') ≤ ENNReal.ofReal M := by
      refine (eLpNorm_le_of_ae_bound (C := M) (mF.const_mul _).aestronglyMeasurable (.of_forall fun w => ?_)).trans (by simp)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ρ.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ρ.2.2).trans (hM _)
    have h2 : eLpNorm (fun w : D.Lb => √(1 - (ρ : ℝ) ^ 2) * w.2) 400 (labelMeasure D.B D.S D.S') ≤ eLpNorm (fun w : D.Lb => w.2) 400 (labelMeasure D.B D.S D.S') := by
      refine eLpNorm_mono (measurable_snd.const_mul _).aestronglyMeasurable fun w => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.2 (by linarith [sq_nonneg (ρ : ℝ)]))
    exact (eLpNorm_add_le (f := fun w : D.Lb => (ρ : ℝ) * D.F w) (g := fun w : D.Lb => √(1 - (ρ : ℝ) ^ 2) * w.2) (by norm_num)).trans (add_le_add h1 h2)
  have h0 := le_ciSup (f := fun ρ : Icc (0 : ℝ) 1 => (eLpNorm (D.Y ρ) 400 (labelMeasure D.B D.S D.S')).toReal) ⟨_, by rintro _ ⟨ρ, rfl⟩; exact b ρ⟩ ⟨0, le_rfl, zero_le_one⟩
  have e0 : D.Y 0 = fun w : D.Lb => w.2 := funext fun w => by simp [Y, mixY]
  dsimp only at h0
  rw [e0] at h0
  have e1 : eLpNorm (fun w => (Λ.lab w).2) 400 Λ.P = eLpNorm (fun w : D.Lb => w.2) 400 (labelMeasure D.B D.S D.S') := by
    rw [← Λ.law.map_eq]
    exact (eLpNorm_map_measure measurable_snd.aestronglyMeasurable Λ.law.aemeasurable).symm
  rw [e1, ← ENNReal.ofReal_toReal mG.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal h0

/-- `x² ≤ (8/7) h² + 8 d²` for `x = h - d` -/
theorem sq_split (h d : ℝ) : (h - d) ^ 2 ≤ 8 / 7 * h ^ 2 + 8 * d ^ 2 := by nlinarith [sq_nonneg (h + 7 * d)]

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

omit hcs in
/-- the columns at the initial time against the columns at `G`, in the mean -/
theorem init_columns {Ccut : ℝ} (hC : 0 < Ccut) {η : ℝ} (hη : 0 < η) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, ∀ (Λ : D.Space) (H₀ : Λ.Ω → ℝ), (∀ᵐ w ∂Λ.P, |H₀ w - EndText.clip (D.L Ccut t) (Λ.lab w).2| ≤ t ^ 26) →
    ∃ q : Λ.Ω → ℝ, Integrable (fun w => q w ^ 2) Λ.P ∧ ∫ w, q w ^ 2 ∂Λ.P ≤ η ∧ ∀ᵐ w ∂Λ.P, ∀ γ ∈ s.idxR, |Λ.col H₀ γ w - dLast γ (D.at' (Λ.lab w).1 (Λ.lab w).2)| ≤ q w := by
  obtain ⟨C₁, K₁, N, C₁0, K₁0, h1⟩ := near_label (D := D) s.idxR dLast dLast_poly
  obtain ⟨t₁, t10, t11, h3⟩ := cut_large hC 1
  obtain ⟨t₂, t20, h2⟩ := tail_small D.B (2 * N) hC (η := η / (8 * (K₁ ^ 2 + 1))) (by positivity)
  obtain ⟨t₃, t30, h4⟩ := Pl.small_nat (Ccut := Ccut) (f := fun t => 2 * (C₁ * EndText.cutL Ccut t ^ N) ^ 2) (by pl) (n := 52) (by norm_num) (K := η / 2) (by positivity)
  refine ⟨min t₁ (min t₂ t₃), lt_min t10 (lt_min t20 t30), fun t ht Λ H₀ h0 => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, g1, g2, g3⟩ := ht
  have L1 := h3 t ⟨t0, g1⟩
  obtain ⟨j1, j2⟩ := h2 t ⟨t0, g2⟩
  have j4 := (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg t0.le 52)).trans (h4 t ⟨t0, g3⟩ (by linarith))
  have t26 : t ^ 26 ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg t0.le _, pow_le_one₀ t0.le (g1.trans_le t11).le⟩
  obtain ⟨l1, l2⟩ := Λ.integral_line (measurable_tail (2 * N) _) j1
  set q : Λ.Ω → ℝ := fun w => C₁ * EndText.cutL Ccut t ^ N * t ^ 26 + K₁ * tail N (EndText.cutL Ccut t) (Λ.lab w).2 with hq
  have b : ∀ w, q w ^ 2 ≤ 2 * (C₁ * EndText.cutL Ccut t ^ N) ^ 2 * t ^ 52 + 4 * K₁ ^ 2 * tail (2 * N) (EndText.cutL Ccut t) (Λ.lab w).2 := fun w => by
    have c1 := mul_le_mul_of_nonneg_left (tail_sq N (EndText.cutL Ccut t) (Λ.lab w).2) (show 0 ≤ 2 * K₁ ^ 2 by positivity)
    have c2 := sq_nonneg (C₁ * EndText.cutL Ccut t ^ N * t ^ 26 - K₁ * tail N (EndText.cutL Ccut t) (Λ.lab w).2)
    calc _ ≤ 2 * (C₁ * EndText.cutL Ccut t ^ N) ^ 2 * t ^ 52 + 2 * K₁ ^ 2 * tail N (EndText.cutL Ccut t) (Λ.lab w).2 ^ 2 := by rw [hq]; linarith
      _ ≤ _ := by linarith
  have ib : Integrable (fun w => 2 * (C₁ * EndText.cutL Ccut t ^ N) ^ 2 * t ^ 52 + 4 * K₁ ^ 2 * tail (2 * N) (EndText.cutL Ccut t) (Λ.lab w).2) Λ.P := (integrable_const _).add (l1.const_mul _)
  have mq : AEStronglyMeasurable q Λ.P := by
    have : AEMeasurable (fun w => tail N (EndText.cutL Ccut t) (Λ.lab w).2) Λ.P := ((measurable_tail N _).comp measurable_snd).comp_aemeasurable Λ.law.aemeasurable
    exact ((this.const_mul K₁).const_add _).aestronglyMeasurable
  have iq : Integrable (fun w => q w ^ 2) Λ.P := ib.mono' (mq.pow 2) (.of_forall fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact b w)
  refine ⟨q, iq, ?_, h0.mono fun w hw γ hγ => ?_⟩
  · refine (integral_mono iq ib b).trans ?_
    rw [integral_add (integrable_const _) (l1.const_mul _), integral_const, integral_const_mul, l2, probReal_univ, one_smul]
    have c3 : 4 * K₁ ^ 2 * ∫ g, tail (2 * N) (EndText.cutL Ccut t) g ∂lineGaussian D.B ≤ 4 * (K₁ ^ 2 + 1) * (η / (8 * (K₁ ^ 2 + 1))) :=
      mul_le_mul (by linarith) j2 (integral_nonneg fun _ => tail_nonneg _ _ _) (by positivity)
    have c4 : 4 * (K₁ ^ 2 + 1) * (η / (8 * (K₁ ^ 2 + 1))) = η / 2 := by field_simp; norm_num
    linarith
  · exact h1 _ L1 _ t26 (Λ.lab w).1 _ (Λ.pos H₀ w) (by
      have : blocks (Λ.pos H₀ w) - D.site (Λ.lab w).1 = 0 := sub_self _
      rw [this, norm_zero]; exact t26.1) hw γ hγ

omit hcs in
/-- the lower bound for the columns, from the bound at `G` and a small difference -/
theorem gram_transfer {A Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (I : Finset A) (x y : A → Ω → ℝ) (q : Ω → ℝ) {c η : ℝ} (hx : ∀ b : A → ℝ, AEStronglyMeasurable (fun w => ∑ γ ∈ I, b γ * x γ w) P)
    (hy : ∀ b : A → ℝ, Integrable (fun w => (∑ γ ∈ I, b γ * y γ w) ^ 2) P) (low : ∀ b : A → ℝ, 2 * c * ∑ γ ∈ I, b γ ^ 2 ≤ ∫ w, (∑ γ ∈ I, b γ * y γ w) ^ 2 ∂P)
    (iq : Integrable (fun w => q w ^ 2) P) (hq : ∫ w, q w ^ 2 ∂P ≤ η) (near : ∀ᵐ w ∂P, ∀ γ ∈ I, |x γ w - y γ w| ≤ q w) (sm : 28 * (I.card * η) ≤ c) (b : A → ℝ) :
    3 / 2 * c * ∑ γ ∈ I, b γ ^ 2 ≤ ∫ w, (∑ γ ∈ I, b γ * x γ w) ^ 2 ∂P := by
  set S := ∑ γ ∈ I, b γ ^ 2 with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have d : ∀ᵐ w ∂P, (∑ γ ∈ I, b γ * x γ w - ∑ γ ∈ I, b γ * y γ w) ^ 2 ≤ I.card * S * q w ^ 2 := near.mono fun w hw => by
    rw [← Finset.sum_sub_distrib]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hS, Finset.sum_mul]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [← mul_sub, mul_pow, ← sq_abs (x γ w - y γ w)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hw γ hγ) 2) (sq_nonneg _)
  have ix : Integrable (fun w => (∑ γ ∈ I, b γ * x γ w) ^ 2) P := by
    refine (((hy b).const_mul 2).add ((iq.const_mul (I.card * S)).const_mul 2)).mono' ((hx b).pow 2) (d.mono fun w hw => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (∑ γ ∈ I, b γ * x γ w - 2 * ∑ γ ∈ I, b γ * y γ w)]
  have h1 : ∫ w, (∑ γ ∈ I, b γ * y γ w) ^ 2 ∂P ≤ 8 / 7 * ∫ w, (∑ γ ∈ I, b γ * x γ w) ^ 2 ∂P + 8 * (I.card * S * η) := by
    refine (integral_mono_ae (hy b) ((ix.const_mul (8 / 7)).add ((iq.const_mul (I.card * S)).const_mul 8)) (d.mono fun w hw => ?_)).trans ?_
    · have := sq_split (∑ γ ∈ I, b γ * x γ w) (∑ γ ∈ I, b γ * x γ w - ∑ γ ∈ I, b γ * y γ w)
      rw [sub_sub_cancel] at this
      exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (by norm_num)))
    · rw [integral_add' (ix.const_mul _) ((iq.const_mul _).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
      have := mul_le_mul_of_nonneg_left hq (show 0 ≤ I.card * S by positivity)
      linarith
  have h2 := (low b).trans h1
  have h3 := mul_le_mul_of_nonneg_right sm S0
  linarith

/-- **l. 17667–17670**: the preliminary bounds hold strictly at the initial time -/
theorem initial_bounds {Ccut : ℝ} (hCcut : 0 < Ccut) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space)
    (H₀ : Λ.Ω → ℝ), Measurable H₀ → (∀ᵐ w ∂Λ.P, |H₀ w - EndText.clip (D.L Ccut t) (Λ.lab w).2| ≤ t ^ 26) →
      eLpNorm H₀ 400 Λ.P < ENNReal.ofReal (1 + D.top400) ∧
      ∀ b : s.idxR → ℝ, 3 / 2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H₀ b w ^ 2 ∂Λ.P := by
  set n : ℝ := (s.idxR.card : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have c0 := hcs.1
  obtain ⟨t₁, t10, h1⟩ := init_columns s hCcut (η := cs / (28 * (n + 1))) (by positivity)
  refine ⟨min t₁ 1, lt_min t10 one_pos, fun t ht _ Λ H₀ mH h0 => ⟨?_, fun b => ?_⟩⟩
  · have t1 := ht.2.trans_le (min_le_right _ _)
    have L0 : 0 ≤ EndText.cutL Ccut t := mul_nonneg hCcut.le (Real.sqrt_nonneg _)
    have mc : AEStronglyMeasurable (fun w => EndText.clip (D.L Ccut t) (Λ.lab w).2) Λ.P := ((measurable_clip _).comp_aemeasurable (measurable_snd.comp_aemeasurable Λ.law.aemeasurable)).aestronglyMeasurable
    have a1 : eLpNorm (fun w => H₀ w - EndText.clip (D.L Ccut t) (Λ.lab w).2) 400 Λ.P ≤ ENNReal.ofReal (t ^ 26) :=
      (eLpNorm_le_of_ae_bound (C := t ^ 26) (mH.aestronglyMeasurable.sub mc) (h0.mono fun w hw => by rwa [Real.norm_eq_abs])).trans (by simp)
    have a2 : eLpNorm (fun w => EndText.clip (D.L Ccut t) (Λ.lab w).2) 400 Λ.P ≤ ENNReal.ofReal D.top400 :=
      (eLpNorm_mono mc fun w => abs_clip_le_abs L0 _).trans (norm_G_le Λ)
    have a3 : eLpNorm H₀ 400 Λ.P ≤ ENNReal.ofReal (t ^ 26) + ENNReal.ofReal D.top400 := by
      have h := eLpNorm_add_le (f := fun w => H₀ w - EndText.clip (D.L Ccut t) (Λ.lab w).2) (g := fun w => EndText.clip (D.L Ccut t) (Λ.lab w).2) (p := 400) (μ := Λ.P) (by norm_num)
      have e : ((fun w => H₀ w - EndText.clip (D.L Ccut t) (Λ.lab w).2) + fun w => EndText.clip (D.L Ccut t) (Λ.lab w).2) = H₀ := funext fun w => sub_add_cancel _ _
      rw [e] at h
      exact h.trans (add_le_add a1 a2)
    have T0 : 0 ≤ D.top400 := Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
    refine a3.trans_lt ?_
    rw [← ENNReal.ofReal_add (pow_nonneg ht.1.le _) T0]
    refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 ?_
    have := pow_lt_one₀ ht.1.le t1 (show 26 ≠ 0 by norm_num)
    linarith
  · obtain ⟨b, rfl⟩ := exists_ext s.idxR b
    obtain ⟨q, iq, hq, near⟩ := h1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ Λ H₀ h0
    have key := gram_transfer s.idxR (Λ.col H₀) (fun γ w => dLast γ (D.at' (Λ.lab w).1 (Λ.lab w).2)) q (c := cs) ?_ ?_ ?_ iq hq near ?_ b
    · rw [Finset.sum_coe_sort s.idxR fun γ => b γ ^ 2]
      refine key.trans (le_of_eq (integral_congr_ae (.of_forall fun w => ?_)))
      dsimp only
      rw [Space.colMap, Finset.sum_coe_sort s.idxR fun γ => b γ * Λ.col H₀ γ w]
    · exact fun b => (Finset.aemeasurable_fun_sum _ fun γ _ => (Λ.aemeas_col mH _).const_mul _).aestronglyMeasurable
    · intro b
      choose p hp using dLast_poly (J := J) (e := e) (e' := e')
      have := Λ.integrable_star (integrable_star_eval ((∑ γ ∈ s.idxR, MvPolynomial.C (b γ) * p γ) ^ 2))
      refine this.congr (.of_forall fun w => ?_)
      simp only [map_pow, map_sum, map_mul, MvPolynomial.eval_C, hp]
    · intro b
      refine (hcs.2 0 ⟨le_rfl, zero_le_one⟩ b).trans (le_of_eq ?_)
      have e0 : ∀ w : D.Lb, D.Y 0 w = w.2 := fun w => by simp [Y, mixY]
      simp only [e0]
      choose p hp using dLast_poly (J := J) (e := e) (e' := e')
      have m : Measurable fun w : D.Lb => (∑ γ ∈ s.idxR, b γ * dLast γ (D.at' w.1 w.2)) ^ 2 := by
        refine (Finset.measurable_fun_sum _ fun γ _ => ?_).pow_const 2
        rw [hp γ]
        exact (((contDiff_eval (p γ) (n := 0)).continuous.measurable).comp measurable_at').const_mul _
      exact (Λ.law.integral_comp (f := fun w : D.Lb => (∑ γ ∈ s.idxR, b γ * dLast γ (D.at' w.1 w.2)) ^ 2) m.aestronglyMeasurable).symm
    · calc 28 * (n * (cs / (28 * (n + 1)))) = cs * (n / (n + 1)) := by field_simp
        _ ≤ cs * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by linarith)) c0.le
        _ = cs := mul_one _

/-- **l. 17791–17797**: the moments and the energy at the initial time -/
theorem initial_energy : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ →
    ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), (∀ᵐ w ∂Λ.P, ‖Z.zeta w‖ ≤ t ^ 26 ∧
      |Z.H w - EndText.clip (D.L Ccut t) (Λ.lab w).2| ≤ t ^ 26) →
      (∀ γ ∈ orders J e e' 1 48, |Z.del γ| ≤ cP Ccut t C * t ^ 26) ∧
      (∀ α ∈ orders J e e' 49 49, |Λ.dRaw Z.X α| ≤ cP Ccut t C * t ^ 26) ∧ Z.en ≤ |Z.Q| + cP Ccut t C * t ^ 4 := by
  obtain ⟨Cc₁, Cc₁0, h1⟩ := init_mean (D := D) (orders J e e' 1 48) s.bas s.bas_poly
  obtain ⟨Cc₂, Cc₂0, h2⟩ := init_mean (D := D) (orders J e e' 49 49) monomialAt monomial_poly
  refine ⟨max Cc₁ Cc₂, fun Ccut hC => ?_⟩
  obtain ⟨C₁, t₁, t10, h1⟩ := h1 Ccut ((le_max_left _ _).trans hC)
  obtain ⟨C₂, t₂, t20, h2⟩ := h2 Ccut ((le_max_right _ _).trans hC)
  obtain ⟨_, C₃, t₃, _, t30, h3⟩ := rough s hcs Ccut 0
  set n : ℝ := ((orders J e e' 1 48).card : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have pa : ∀ C, Pl Ccut fun t => |cP Ccut t C| := fun C => (Pl.self C).mono fun t _ => (abs_abs _).le
  obtain ⟨C, -, hP⟩ : Pl Ccut fun t => |cP Ccut t C₁| + |cP Ccut t C₂| + |C₃| * (1 + n * cP Ccut t C₁ ^ 2) := Pl.add (Pl.add (pa _) (pa _)) (by pl)
  refine ⟨C, min (min t₁ t₂) (min t₃ 1), lt_min (lt_min t10 t20) (lt_min t30 one_pos), fun t ht ht₁ Λ Z hZ => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, ⟨g1, g2⟩, g3, g4⟩ := ht
  obtain ⟨hL, h1⟩ := h1 t ⟨t0, g1⟩
  obtain ⟨-, h2⟩ := h2 t ⟨t0, g2⟩
  have hc := (le_abs_self _).trans (hP t hL)
  have h1 := h1 s cs Λ Z hZ
  have h2 := h2 s cs Λ Z hZ
  have t26 := pow_nonneg t0.le 26
  have a1 := abs_nonneg (cP Ccut t C₁)
  have a2 := abs_nonneg (cP Ccut t C₂)
  have a3 : 0 ≤ |C₃| * (1 + n * cP Ccut t C₁ ^ 2) := by positivity
  have b1 := le_abs_self (cP Ccut t C₁)
  have b2 := le_abs_self (cP Ccut t C₂)
  refine ⟨fun γ hγ => (h1 γ hγ).trans (mul_le_mul_of_nonneg_right (by linarith) t26), fun α hα => ?_, ?_⟩
  · have e : Λ.dRaw Z.X α = ∫ w, monomialAt α (Z.X w) ∂Λ.P - ∫ x, monomialAt α x ∂D.star := rfl
    rw [e]
    exact (h2 α hα).trans (mul_le_mul_of_nonneg_right (by linarith) t26)
  · have e1 : Z.a ^ 2 ≤ t ^ 52 := by
      rw [Z.a_sq]
      have := integral_mono_ae Z.integrable_zeta_sq (integrable_const ((t ^ 26) ^ 2)) (hZ.mono fun w hw => pow_le_pow_left₀ (norm_nonneg _) hw.1 2)
      rw [integral_const, probReal_univ, one_smul, ← pow_mul] at this
      exact this
    have e2 : Z.dn (orders J e e' 1 48) ^ 2 ≤ n * cP Ccut t C₁ ^ 2 * t ^ 52 := by
      rw [Z.dn_sq t0.le, wsq]
      have : ∀ γ ∈ orders J e e' 1 48, t ^ (Finsupp.degree γ - 1) * Z.del γ ^ 2 ≤ cP Ccut t C₁ ^ 2 * t ^ 52 := fun γ hγ => by
        have c1 : Z.del γ ^ 2 ≤ (cP Ccut t C₁ * t ^ 26) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 γ hγ) 2
        calc _ ≤ 1 * Z.del γ ^ 2 := mul_le_mul_of_nonneg_right (pow_le_one₀ t0.le g4.le) (sq_nonneg _)
          _ ≤ (cP Ccut t C₁ * t ^ 26) ^ 2 := by rw [one_mul]; exact c1
          _ = _ := by ring
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have e3 := (h3 t ⟨t0, g3⟩ ht₁ Λ Z).2.1
    have e4 : t ^ 31 * Z.a ^ 2 ≤ t ^ 52 := (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ t0.le g4.le)).trans e1
    have e5 : t ^ 48 * (Z.en - Z.Q) ≤ t ^ 48 * (|C₃| * (1 + n * cP Ccut t C₁ ^ 2) * t ^ 4) := by
      have : 0 ≤ t ^ 31 * Z.a ^ 2 + Z.dn (orders J e e' 1 48) ^ 2 := by positivity
      calc _ ≤ |C₃| * (t ^ 31 * Z.a ^ 2 + Z.dn (orders J e e' 1 48) ^ 2) := e3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) this)
        _ ≤ |C₃| * (t ^ 52 + n * cP Ccut t C₁ ^ 2 * t ^ 52) := mul_le_mul_of_nonneg_left (add_le_add e4 e2) (abs_nonneg _)
        _ = _ := by ring
    have e6 := le_of_mul_le_mul_left e5 (pow_pos t0 48)
    have e7 := mul_le_mul_of_nonneg_right (show |C₃| * (1 + n * cP Ccut t C₁ ^ 2) ≤ cP Ccut t C by linarith) (pow_nonneg t0.le 4)
    linarith [le_abs_self Z.Q]

end Data

end SGF.SlowText
