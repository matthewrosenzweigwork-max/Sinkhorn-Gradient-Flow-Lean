module

public import SinkhornGradientFlow.Independent.FastLaws

/-! # Lemma `ng:lem:fast`: the targets and the labels -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF Metric
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat ContDiff

noncomputable section

namespace SGF.Fast

open SGF.Ident

variable {J e : ℕ} [NeZero J] {S : SiteArray J e} {v : ZMod J → E (J - 1)} {η : ℝ}

omit [NeZero J] in
/-- the block targets lie below a multiple of the Gaussian -/
lemma target_le {δ θ₀ t₁ c₀ t : ℝ} {Ck : ℕ → ℝ} {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ}
    (hp : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) (ht : t ∈ Ioo 0 t₁) :
    (p t).meas ≤ ENNReal.ofReal (Ck 0) • stdGaussian (Blk J e) := by
  have C0 : 0 ≤ Ck 0 := (norm_nonneg _).trans (hp.upper t ht 0 0)
  have gm : Measurable fun x : Blk J e => ENNReal.ofReal (gaussDensity x) :=
    (CodeArr.contDiff_gaussDensity (ι := Fin (J - 1) ⊕ Fin e)).continuous.measurable.ennreal_ofReal
  have e1 : ENNReal.ofReal (Ck 0) • stdGaussian (Blk J e)
      = volume.withDensity fun x => ENNReal.ofReal (Ck 0) * ENNReal.ofReal (gaussDensity x) := by
    rw [CodeArr.stdGaussian_eq_gaussDensity, ← withDensity_smul _ gm]
    rfl
  have e2 : (p t).meas = volume.withDensity fun x => ENNReal.ofReal (r t x) := hp.density t ht
  rw [e1, e2]
  refine withDensity_mono (.of_forall fun x => ?_)
  change ENNReal.ofReal (r t x) ≤ ENNReal.ofReal (Ck 0) * ENNReal.ofReal (gaussDensity x)
  rw [← ENNReal.ofReal_mul C0]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hp.upper t ht 0 x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  exact (div_le_iff₀ (CodeArr.gaussDensity_pos x)).1 ((le_abs_self _).trans this)

omit [NeZero J] in
lemma target_even {δ θ₀ t₁ c₀ t : ℝ} {Ck : ℕ → ℝ} {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ}
    (hp : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) (ht : t ∈ Ioo 0 t₁) : (p t).meas.map Neg.neg = (p t).meas := by
  have e2 : (p t).meas = volume.withDensity fun x => ENNReal.ofReal (r t x) := hp.density t ht
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_neg hs, e2, withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have h := (Measure.measurePreserving_neg (volume : Measure (Blk J e))).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg (Blk J e)).measurableEmbedding (fun x => ENNReal.ofReal (r t x)) s
  simpa only [hp.even t ht] using h

omit [NeZero J] in
lemma target_allMoments {δ θ₀ t₁ c₀ t : ℝ} {Ck : ℕ → ℝ} {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ}
    (hp : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) (ht : t ∈ Ioo 0 t₁) : HasAllMoments (p t).meas := fun k =>
  ((IsGaussian.memLp_id (stdGaussian (Blk J e)) (k : ℝ≥0∞) (ENNReal.natCast_ne_top _)).of_measure_le_smul
    ENNReal.ofReal_ne_top (target_le hp ht)).integrable_norm_pow'

/-- the block targets have a common Gaussian moment -/
lemma target_moments {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ} {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ}
    (hp : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) :
    ∃ a C₁ : ℝ, 0 < a ∧ ∀ t ∈ Ioo 0 t₁, Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) (p t).meas ∧
      ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂(p t).meas ≤ C₁ ∧
      ∀ β : (Fin (J - 1) ⊕ Fin e) →₀ ℕ, Integrable (monomialAt β) (p t).meas ∧
        |rawMoment (p t).meas β| ≤ Ck 0 * ∫ y, |monomialAt β y| ∂stdGaussian (Blk J e) := by
  obtain ⟨a, a0, ia⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (Blk J e))
  refine ⟨a, Ck 0 * ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂stdGaussian (Blk J e), a0, fun t ht => ?_⟩
  have C0 : 0 ≤ Ck 0 := (norm_nonneg _).trans (hp.upper t ht 0 0)
  have le := target_le hp ht
  have mono : ∀ f : Blk J e → ℝ, (∀ y, 0 ≤ f y) → Integrable f (stdGaussian (Blk J e)) →
      Integrable f (p t).meas ∧ ∫ y, f y ∂(p t).meas ≤ Ck 0 * ∫ y, f y ∂stdGaussian (Blk J e) := by
    intro f f0 hf
    have i := hf.smul_measure (c := ENNReal.ofReal (Ck 0)) ENNReal.ofReal_ne_top
    refine ⟨i.mono_measure le, (integral_mono_measure le (.of_forall f0) i).trans_eq ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_ofReal C0, smul_eq_mul]
  obtain ⟨i1, l1⟩ := mono _ (fun _ => (Real.exp_pos _).le) ia
  refine ⟨i1, l1, fun β => ?_⟩
  have cm : Continuous (monomialAt β : Blk J e → ℝ) := (differentiable_monomialAt β).continuous
  have ig : Integrable (monomialAt β) (stdGaussian (Blk J e)) := by
    have h := Target.integrable_mon (σ := Fin (J - 1) ⊕ Fin e) (fun s => β s)
    exact h
  obtain ⟨i2, l2⟩ := mono _ (fun y => abs_nonneg _) ig.abs
  have i3 : Integrable (monomialAt β) (p t).meas := by
    refine i2.mono' cm.aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
  exact ⟨i3, (abs_integral_le_integral_abs).trans l2⟩

/-- the labels `i` with masses `a_i` -/
def lab (S : SiteArray J e) : Measure (Fin S.n) := ∑ i, ENNReal.ofReal (S.a i) • Measure.dirac i

variable (hS : S.IsCode v η)
include hS

lemma prob_lab : IsProbabilityMeasure (lab S) := by
  constructor
  rw [lab, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (hS.pos i).le, hS.sum_one, ENNReal.ofReal_one]

lemma map_lab (z : Fin S.n → Blk J e) : (lab S).map z = CodeArr.atomic z S.a := by
  have m : Measurable z := measurable_of_finite z
  unfold lab CodeArr.atomic
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply m hs, Measure.finsetSum_apply, Measure.finsetSum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ (m hs), Measure.dirac_apply' _ hs]
  rfl

omit hS in
lemma sum_norm_le (U : Tup S) (i : Fin S.n) : ‖Zp i U‖ ≤ (∑ j : Fin S.n, (√(S.a j))⁻¹) * ‖U‖ := by
  rw [Zp_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact mul_le_mul (single_le_sum (f := fun j => (√(S.a j))⁻¹) (fun _ _ => inv_nonneg.2 (Real.sqrt_nonneg _))
    (Finset.mem_univ i)) (PiLp.norm_apply_le U i) (norm_nonneg _) (sum_nonneg fun _ _ => inv_nonneg.2 (Real.sqrt_nonneg _))

end SGF.Fast
