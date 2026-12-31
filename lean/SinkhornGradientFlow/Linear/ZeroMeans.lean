module
public import SinkhornGradientFlow.Nested.LimitIdentification

/-! # Functions with both conditional means zero, and their projection

Manuscript, l. 5302–5304 and 5318–5321: the range of `𝖯` in `L²(π)`, `π = π_{p,p}`; every function in `L²(π)` is the sum of its projection and of `a(X) + b(Y)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- both conditional means of `r` under `π` vanish: the range of `𝖯`, l. 5304 -/
@[expose] def HasZeroMeans (π : Measure (V × V)) (r : V × V → ℝ) : Prop :=
  π[r | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[π] 0 ∧ π[r | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[π] 0

namespace Lin
variable {m L : ℝ} {ε : Coeff} {p : PTwo V} {r z : V × V → ℝ} {a b : V → ℝ}

theorem fst_selfPlan (ε : Coeff) (p : PTwo V) : MeasurePreserving Prod.fst (optimalPlan ε p p) p.meas := ⟨measurable_fst, (isCoupling_optimalPlan ε p p).fst_eq⟩
theorem snd_selfPlan (ε : Coeff) (p : PTwo V) : MeasurePreserving Prod.snd (optimalPlan ε p p) p.meas := ⟨measurable_snd, (isCoupling_optimalPlan ε p p).snd_eq⟩

/-- vanishing conditional means in terms of integrals over sets -/
theorem hasZeroMeans_of_setIntegral {π : Measure (V × V)} [IsFiniteMeasure π] (hr : Integrable r π) (h1 : ∀ A : Set V, MeasurableSet A → ∫ z in Prod.fst ⁻¹' A, r z ∂π = 0)
    (h2 : ∀ A : Set V, MeasurableSet A → ∫ z in Prod.snd ⁻¹' A, r z ∂π = 0) : HasZeroMeans π r := by
  constructor
  · refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hr (fun s _ _ => integrableOn_zero) ?_ aestronglyMeasurable_zero).symm
    rintro _ ⟨A, hA, rfl⟩ -
    rw [h1 A hA]; simp
  · refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_snd.comap_le hr (fun s _ _ => integrableOn_zero) ?_ aestronglyMeasurable_zero).symm
    rintro _ ⟨A, hA, rfl⟩ -
    rw [h2 A hA]; simp

theorem HasZeroMeans.setIntegral {π : Measure (V × V)} [IsFiniteMeasure π] (h : HasZeroMeans π r) (hr : Integrable r π) {A : Set V} (hA : MeasurableSet A) :
    ∫ z in Prod.fst ⁻¹' A, r z ∂π = 0 ∧ ∫ z in Prod.snd ⁻¹' A, r z ∂π = 0 := by
  constructor
  · rw [← setIntegral_condExp measurable_fst.comap_le hr ⟨A, hA, rfl⟩, integral_congr_ae (ae_restrict_of_ae h.1)]; simp
  · rw [← setIntegral_condExp measurable_snd.comap_le hr ⟨A, hA, rfl⟩, integral_congr_ae (ae_restrict_of_ae h.2)]; simp

/-- the row integrals of a function in `L²(π)` -/
theorem row_facts (hr : MemLp r 2 (optimalPlan ε p p)) : Integrable (fun x => ∫ y, r (x, y) ∂rowLaw ε p (selfPot ε p) x) p.meas ∧
    ∀ A : Set V, MeasurableSet A → ∫ z in Prod.fst ⁻¹' A, r z ∂optimalPlan ε p p = ∫ x in A, ∫ y, r (x, y) ∂rowLaw ε p (selfPot ε p) x ∂p.meas := by
  have h := isDualPair_selfPot ε p
  have hi := hr.integrable one_le_two
  rw [h.optimalPlan_eq_compProd] at hi ⊢
  refine ⟨Integrable.integral_compProd hi, fun A hA => ?_⟩
  have e : (Prod.fst ⁻¹' A : Set (V × V)) = A ×ˢ univ := by ext z; simp
  rw [e]
  refine (Measure.setIntegral_compProd hA MeasurableSet.univ hi.integrableOn).trans ?_
  simp only [Measure.restrict_univ]
  rfl

theorem hasZeroMeans_iff (hr : MemLp r 2 (optimalPlan ε p p)) : HasZeroMeans (optimalPlan ε p p) r ↔ IsCentred ε p (selfPot ε p) (selfPot ε p) r := by
  have hsw := measurePreserving_swap_selfPlan ε p
  have hr' := hr.comp_measurePreserving hsw
  obtain ⟨i1, f1⟩ := row_facts hr
  obtain ⟨i2, f2⟩ := row_facts hr'
  have hi := hr.integrable one_le_two
  have sw (A : Set V) : ∫ z in Prod.snd ⁻¹' A, r z ∂optimalPlan ε p p = ∫ z in Prod.fst ⁻¹' A, (r ∘ Prod.swap) z ∂optimalPlan ε p p :=
    (hsw.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding r (Prod.snd ⁻¹' A)).symm
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact i1.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ => by rw [← f1 A hA]; exact (HasZeroMeans.setIntegral h hi hA).1
    · exact i2.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ => by rw [← f2 A hA, ← sw]; exact (HasZeroMeans.setIntegral h hi hA).2
  · rintro ⟨h1, h2⟩
    refine hasZeroMeans_of_setIntegral hi (fun A hA => ?_) fun A hA => ?_
    · rw [f1 A hA, integral_congr_ae (ae_restrict_of_ae h1)]; simp
    · rw [sw, f2 A hA]
      refine (setIntegral_congr_ae (g := fun _ => (0 : ℝ)) hA (h2.mono fun x hx _ => hx)).trans (by simp)

/-- the sums `a(X) + b(Y)` are orthogonal to the range of `𝖯` -/
theorem HasZeroMeans.orthogonal (h : HasZeroMeans (optimalPlan ε p p) r) (hr : MemLp r 2 (optimalPlan ε p p)) (ha : MemLp a 2 p.meas) (hb : MemLp b 2 p.meas) :
    ∫ z, a z.1 * r z ∂optimalPlan ε p p = 0 ∧ ∫ z, b z.2 * r z ∂optimalPlan ε p p = 0 := by
  obtain ⟨h1, h2⟩ := (hasZeroMeans_iff hr).1 h
  have hsw := measurePreserving_swap_selfPlan ε p
  refine ⟨(integral_fst_mul_eq_zero (isDualPair_selfPot ε p) hr ha h1).2, ?_⟩
  rw [← (integral_fst_mul_eq_zero (isDualPair_selfPot ε p) (hr.comp_measurePreserving hsw) hb h2).2, ← hsw.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  rfl

theorem memLp_sum (ε : Coeff) (ha : MemLp a 2 p.meas) (hb : MemLp b 2 p.meas) : MemLp (fun z : V × V => a z.1 + b z.2) 2 (optimalPlan ε p p) :=
  (ha.comp_measurePreserving (fst_selfPlan ε p)).add (hb.comp_measurePreserving (snd_selfPlan ε p))

theorem HasZeroMeans.orthogonal_sum (h : HasZeroMeans (optimalPlan ε p p) r) (hr : MemLp r 2 (optimalPlan ε p p)) (ha : MemLp a 2 p.meas) (hb : MemLp b 2 p.meas) :
    ∫ z, (a z.1 + b z.2) * r z ∂optimalPlan ε p p = 0 := by
  obtain ⟨h1, h2⟩ := HasZeroMeans.orthogonal h hr ha hb
  simp only [add_mul]
  refine (integral_add (f := fun z : V × V => a z.1 * r z) (g := fun z : V × V => b z.2 * r z) ((ha.comp_measurePreserving (fst_selfPlan ε p)).integrable_mul hr) ((hb.comp_measurePreserving (snd_selfPlan ε p)).integrable_mul hr)).trans ?_
  rw [h1, h2, add_zero]

theorem sq_integral_le {μ : Measure V} [IsProbabilityMeasure μ] {F : V → ℝ} (hF : MemLp F 2 μ) : (∫ y, F y ∂μ) ^ 2 ≤ ∫ y, F y ^ 2 ∂μ := by
  have k := variance_nonneg F μ
  rw [variance_eq_sub hF] at k
  simpa using k

/-- the row means of a function in `L²(π)` belong to `L²(p)` -/
theorem memLp_rowMean (hz : MemLp z 2 (optimalPlan ε p p)) : MemLp (fun x => ∫ y, z (x, y) ∂rowLaw ε p (selfPot ε p) x) 2 p.meas := by
  obtain ⟨i1, f1⟩ := row_facts hz
  have hz2 := hz.integrable_sq
  have hz2' := hz2
  rw [(isDualPair_selfPot ε p).optimalPlan_eq_compProd] at hz2'
  refine (memLp_two_iff_integrable_sq i1.1).2 ((Integrable.integral_compProd hz2').mono' (i1.1.pow 2) ?_)
  filter_upwards [ae_memLp_row (isDualPair_selfPot ε p) hz] with x hx
  have hP := isProbabilityMeasure_rowLaw_selfPot (ε := ε) (p := p) x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_le hx

/-- every function in `L²(π)` is the sum of a function with both conditional means zero and of `a(X) + b(Y)` with `a, b ∈ L²(p)` -/
theorem exists_projection (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) (hz : MemLp z 2 (optimalPlan ε p p)) :
    ∃ a b : V → ℝ, Measurable a ∧ Measurable b ∧ MemLp a 2 p.meas ∧ MemLp b 2 p.meas ∧ MemLp (fun y => z y - a y.1 - b y.2) 2 (optimalPlan ε p p) ∧
      HasZeroMeans (optimalPlan ε p p) fun y => z y - a y.1 - b y.2 := by
  have hsw := measurePreserving_swap_selfPlan ε p
  have hz' := hz.comp_measurePreserving hsw
  have m1 := memLp_rowMean hz
  have m2 := memLp_rowMean hz'
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ y, z y ∂optimalPlan ε p p := ⟨_, rfl⟩
  have j1 : ∫ x, ∫ y, z (x, y) ∂rowLaw ε p (selfPot ε p) x ∂p.meas = c := by
    have := (row_facts hz).2 univ MeasurableSet.univ
    rw [preimage_univ, setIntegral_univ, setIntegral_univ] at this
    rw [hc, this]
  have j2 : ∫ x, ∫ y, (z ∘ Prod.swap) (x, y) ∂rowLaw ε p (selfPot ε p) x ∂p.meas = c := by
    have := (row_facts hz').2 univ MeasurableSet.univ
    rw [preimage_univ, setIntegral_univ, setIntegral_univ] at this
    rw [hc, ← this]
    exact hsw.integral_comp MeasurableEquiv.prodComm.measurableEmbedding z
  obtain ⟨w₁, w₂, h₁, h₂, -, -, e₁, e₂⟩ := exists_marginal_solution (ε := ε) hm hmL hp (m1.sub (memLp_const c)) (m2.sub (memLp_const c))
    (by simp only [Pi.sub_apply]; rw [integral_sub (m1.integrable one_le_two) (integrable_const c), j1]; simp)
    (by simp only [Pi.sub_apply]; rw [integral_sub (m2.integrable one_le_two) (integrable_const c), j2]; simp)
  -- measurable versions
  obtain ⟨u, mu, hu⟩ := h₁.aestronglyMeasurable
  obtain ⟨v, mv, hv⟩ := h₂.aestronglyMeasurable
  have hu2 : MemLp u 2 p.meas := h₁.ae_eq hu
  have hv2 : MemLp v 2 p.meas := h₂.ae_eq hv
  rw [avg_congr hv] at e₁
  rw [avg_congr hu] at e₂
  have sq : MemLp (fun y => z y - (u y.1 + c) - v y.2) 2 (optimalPlan ε p p) :=
    (hz.sub ((hu2.add (memLp_const c)).comp_measurePreserving (fst_selfPlan ε p))).sub (hv2.comp_measurePreserving (snd_selfPlan ε p))
  have hP (x : V) := isProbabilityMeasure_rowLaw_selfPot (ε := ε) (p := p) x
  have rows {F : V → ℝ} (hF : MemLp F 2 p.meas) : ∀ᵐ x ∂p.meas, Integrable F (rowLaw ε p (selfPot ε p) x) := by
    filter_upwards [ae_memLp_row (isDualPair_selfPot ε p) (hF.comp_measurePreserving (snd_selfPlan ε p))] with x hx
    exact hx.integrable one_le_two
  refine ⟨fun x => u x + c, v, (mu.add stronglyMeasurable_const).measurable, mv.measurable, hu2.add (memLp_const c), hv2, sq, (hasZeroMeans_iff sq).2 ⟨?_, ?_⟩⟩
  · filter_upwards [e₁, hu, ae_memLp_row (isDualPair_selfPot ε p) hz, rows hv2] with x x1 x2 x3 x4
    have x3 := x3.integrable one_le_two
    simp only [Pi.sub_apply] at x1
    have k3 : Integrable (fun y => z (x, y) - (u x + c)) (rowLaw ε p (selfPot ε p) x) := x3.sub (integrable_const _)
    rw [integral_sub k3 x4, integral_sub x3 (integrable_const _)]
    rw [x2, avg_eq_integral_rowLaw] at x1
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  · filter_upwards [e₂, hv, ae_memLp_row (isDualPair_selfPot ε p) hz', rows hu2] with x x1 x2 x3 x4
    have x3 : Integrable (fun y => z (y, x)) (rowLaw ε p (selfPot ε p) x) := x3.integrable one_le_two
    simp only [Pi.sub_apply, Function.comp_apply, Prod.swap_prod_mk] at x1
    have k4 : Integrable (fun y => u y + c) (rowLaw ε p (selfPot ε p) x) := x4.add (integrable_const c)
    have k3 : Integrable (fun y => z (y, x) - (u y + c)) (rowLaw ε p (selfPot ε p) x) := x3.sub k4
    rw [integral_sub k3 (integrable_const _), integral_sub x3 k4, integral_add x4 (integrable_const c)]
    rw [x2, avg_eq_integral_rowLaw] at x1
    simp only [integral_const, probReal_univ, one_smul]
    linarith

end Lin
end SGF
