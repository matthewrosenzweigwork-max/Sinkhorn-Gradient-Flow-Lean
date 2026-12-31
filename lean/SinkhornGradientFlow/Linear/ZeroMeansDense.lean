module
public import SinkhornGradientFlow.Linear.ZeroMeans
import SinkhornGradientFlow.Linear.LocalSum

/-! # Bounded functions are dense in the range of the projection

Manuscript, l. 5333–5370. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory Asymptotics SGF.Lin
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

namespace Lin
variable {ε : Coeff} {p : PTwo V} {l r : V × V → ℝ} {u v : V → ℝ}

/-- the bounded functions with both conditional means zero -/
theorem bounded_product (hlc : Continuous l) (hl0 : ∀ z, 0 < l z) (hu : HasCompactSupport u) (hv : HasCompactSupport v) (bu : ∃ C, ∀ x, |u x| ≤ C)
    (bv : ∃ C, ∀ x, |v x| ≤ C) : ∃ C, ∀ z : V × V, |u z.1 * v z.2 / l z| ≤ C := by
  obtain ⟨A, hA⟩ := bu
  obtain ⟨B, hB⟩ := bv
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hK := hu.isCompact.prod hv.isCompact
  rcases (tsupport u ×ˢ tsupport v).eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun z => ?_⟩
    have : z ∉ tsupport u ×ˢ tsupport v := he ▸ notMem_empty z
    rw [mem_prod, not_and_or] at this
    rcases this with h | h <;> simp [image_eq_zero_of_notMem_tsupport h]
  · obtain ⟨z₀, -, hz₀⟩ := hK.exists_isMinOn hne hlc.continuousOn
    refine ⟨A * B / l z₀, fun z => ?_⟩
    by_cases hz : z ∈ tsupport u ×ˢ tsupport v
    · rw [abs_div, abs_mul, abs_of_pos (hl0 z)]
      exact div_le_div₀ (mul_nonneg A0 B0) (mul_le_mul (hA _) (hB _) (abs_nonneg _) A0) (hl0 z₀) (hz₀ hz)
    · rw [mem_prod, not_and_or] at hz
      have := (hl0 z₀).le
      rcases hz with h | h <;> simp only [image_eq_zero_of_notMem_tsupport h, zero_mul, mul_zero, zero_div, abs_zero] <;> positivity

theorem integral_mul_div (hlc : Continuous l) (hl0 : ∀ z, 0 < l z) (hl : optimalPlan ε p p = (p.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (l z))
    (F g : V × V → ℝ) : ∫ z, F z * (g z / l z) ∂optimalPlan ε p p = ∫ z, F z * g z ∂(p.meas.prod p.meas) := by
  have ml := hlc.measurable
  rw [hl, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have := (hl0 z).ne'
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hl0 z).le]
  field_simp

theorem zeroMeans_product (hlc : Continuous l) (hl0 : ∀ z, 0 < l z) (hl : optimalPlan ε p p = (p.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (l z))
    (mu : Measurable u) (mv : Measurable v) (hu : HasCompactSupport u) (hv : HasCompactSupport v) (bu : ∃ C, ∀ x, |u x| ≤ C)
    (bv : ∃ C, ∀ x, |v x| ≤ C) (iu : ∫ x, u x ∂p.meas = 0) (iv : ∫ x, v x ∂p.meas = 0) : HasZeroMeans (optimalPlan ε p p) fun z => u z.1 * v z.2 / l z := by
  obtain ⟨C, hC⟩ := bounded_product hlc hl0 hu hv bu bv
  have ml := hlc.measurable
  have hi : Integrable (fun z : V × V => u z.1 * v z.2 / l z) (optimalPlan ε p p) := Integrable.of_bound (((mu.comp measurable_fst).mul (mv.comp measurable_snd)).div ml).aestronglyMeasurable C (ae_of_all _ hC)
  refine hasZeroMeans_of_setIntegral hi (fun A hA => ?_) fun A hA => ?_
  · rw [← integral_indicator (measurable_fst hA)]
    have e : (fun z : V × V => (Prod.fst ⁻¹' A).indicator (fun z : V × V => u z.1 * v z.2 / l z) z) =
        fun z => (Prod.fst ⁻¹' A).indicator (fun _ => 1) z * ((u z.1 * v z.2) / l z) := funext fun z => by
      by_cases hz : z ∈ (Prod.fst ⁻¹' A : Set (V × V)) <;> simp [hz]
    rw [e, integral_mul_div hlc hl0 hl]
    have e' : (fun z : V × V => (Prod.fst ⁻¹' A).indicator (fun _ => (1 : ℝ)) z * (u z.1 * v z.2)) = fun z => A.indicator u z.1 * v z.2 := funext fun z => by
      by_cases hz : z.1 ∈ A <;> simp [hz]
    rw [e', integral_prod_mul, iv, mul_zero]
  · rw [← integral_indicator (measurable_snd hA)]
    have e : (fun z : V × V => (Prod.snd ⁻¹' A).indicator (fun z : V × V => u z.1 * v z.2 / l z) z) =
        fun z => (Prod.snd ⁻¹' A).indicator (fun _ => 1) z * ((u z.1 * v z.2) / l z) := funext fun z => by
      by_cases hz : z ∈ (Prod.snd ⁻¹' A : Set (V × V)) <;> simp [hz]
    rw [e, integral_mul_div hlc hl0 hl]
    have e' : (fun z : V × V => (Prod.snd ⁻¹' A).indicator (fun _ => (1 : ℝ)) z * (u z.1 * v z.2)) = fun z => u z.1 * A.indicator v z.2 := funext fun z => by
      by_cases hz : z.2 ∈ A <;> simp [hz]
    rw [e', integral_prod_mul, iu, zero_mul]

/-- `r` has the form `a(X) + b(Y)`, with measurable `a`, `b` -/
theorem local_sum (hlc : Continuous l) (hl0 : ∀ z, 0 < l z) (hl : optimalPlan ε p p = (p.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (l z))
    (hr : Integrable r (optimalPlan ε p p))
    (h : ∀ u v : V → ℝ, Measurable u → Measurable v → HasCompactSupport u → HasCompactSupport v → (∃ C, ∀ x, |u x| ≤ C) → (∃ C, ∀ x, |v x| ≤ C) →
      ∫ x, u x ∂p.meas = 0 → ∫ x, v x ∂p.meas = 0 → ∫ y, r y * (u y.1 * v y.2 / l y) ∂optimalPlan ε p p = 0) :
    ∃ α β : V → ℝ, Measurable α ∧ Measurable β ∧ r =ᵐ[optimalPlan ε p p] fun z => α z.1 + β z.2 := by
  obtain ⟨F, mF, hF⟩ := hr.1
  have hac : optimalPlan ε p p ≪ p.meas.prod p.meas := hl ▸ withDensity_absolutelyContinuous _ _
  have hi := hr.congr hF
  rw [hl, integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun z => ENNReal.ofReal_lt_top)] at hi
  have hB (R : ℝ) : IntegrableOn F (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R) (p.meas.prod p.meas) := by
    have hK := (isCompact_closedBall (0 : V) R).prod (isCompact_closedBall (0 : V) R)
    rcases (Metric.closedBall (0 : V) R ×ˢ Metric.closedBall (0 : V) R).eq_empty_or_nonempty with he | hne
    · rw [he]; exact integrableOn_empty
    obtain ⟨z₀, -, hz₀⟩ := hK.exists_isMinOn hne hlc.continuousOn
    refine (hi.norm.const_mul (l z₀)⁻¹).integrableOn.mono' mF.aestronglyMeasurable ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun z hz => ?_))
    have h1 : l z₀ ≤ l z := hz₀ hz
    rw [norm_smul, ENNReal.toReal_ofReal (hl0 z).le, Real.norm_of_nonneg (hl0 z).le, ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [inv_mul_eq_div, one_le_div (hl0 z₀)]; exact h1
  obtain ⟨α, β, mα, mβ, H⟩ := exists_sum_of_orthogonal (μ := p.meas) mF.measurable hB fun u v mu mv cu cv bu bv iu iv => by
    rw [← integral_mul_div hlc hl0 hl, ← h u v mu mv cu cv bu bv iu iv]
    exact integral_congr_ae (hF.mono fun z hz => by dsimp only; rw [hz])
  exact ⟨α, β, mα, mβ, hF.trans (hac.ae_le H)⟩

/-- the odd contraction used for clipping -/
theorem clip_facts {n : ℕ} (s t : ℝ) : 0 ≤ (s + t) * (max (-(n : ℝ)) (min s n) + max (-(n : ℝ)) (min t n)) ∧
    (|s| ≤ n → |t| ≤ n → max (-(n : ℝ)) (min s n) + max (-(n : ℝ)) (min t n) = s + t) := by
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨?_, fun hs ht => ?_⟩
  · have o : max (-(n : ℝ)) (min t n) = -max (-(n : ℝ)) (min (-t) n) := by
      rcases le_total t n with h1 | h1 <;> rcases le_total (-n : ℝ) t with h2 | h2 <;>
        simp only [min_def, max_def] <;> split_ifs <;> linarith
    rw [o, show s + t = s - -t by ring, ← sub_eq_add_neg]
    rcases le_total (-t) s with h | h
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (max_le_max le_rfl (min_le_min_right _ h)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (max_le_max le_rfl (min_le_min_right _ h)))
  · rw [abs_le] at hs ht
    rw [min_eq_left hs.2, min_eq_left ht.2, max_eq_right hs.1, max_eq_right ht.1]

/-- a function in the range of the projection of the form `α(X) + β(Y)` is zero -/
theorem eq_zero_of_sum (hr : MemLp r 2 (optimalPlan ε p p)) (hz : HasZeroMeans (optimalPlan ε p p) r) {α β : V → ℝ} (mα : Measurable α) (mβ : Measurable β)
    (h : r =ᵐ[optimalPlan ε p p] fun z => α z.1 + β z.2) : r =ᵐ[optimalPlan ε p p] 0 := by
  have cm (n : ℕ) {a : V → ℝ} (ma : Measurable a) : MemLp (fun x => max (-(n : ℝ)) (min (a x) n)) 2 p.meas := by
    refine MemLp.of_bound (by fun_prop) n (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (min_le_right _ _)⟩
  have step (n : ℕ) : ∀ᵐ z ∂optimalPlan ε p p, (α z.1 + β z.2) * (max (-(n : ℝ)) (min (α z.1) n) + max (-(n : ℝ)) (min (β z.2) n)) = 0 := by
    have o := HasZeroMeans.orthogonal_sum hz hr (cm n mα) (cm n mβ)
    have i : Integrable (fun z : V × V => (max (-(n : ℝ)) (min (α z.1) n) + max (-(n : ℝ)) (min (β z.2) n)) * r z) (optimalPlan ε p p) :=
      (memLp_sum ε (cm n mα) (cm n mβ)).integrable_mul hr
    have e : (fun z : V × V => (max (-(n : ℝ)) (min (α z.1) n) + max (-(n : ℝ)) (min (β z.2) n)) * r z) =ᵐ[optimalPlan ε p p]
        fun z => (α z.1 + β z.2) * (max (-(n : ℝ)) (min (α z.1) n) + max (-(n : ℝ)) (min (β z.2) n)) := h.mono fun z hz => by dsimp only; rw [hz, mul_comm]
    rw [integral_congr_ae e] at o
    exact (integral_eq_zero_iff_of_nonneg (fun z => (clip_facts _ _).1) (i.congr e)).1 o
  filter_upwards [ae_all_iff.2 step, h] with z hz h'
  obtain ⟨n, hn⟩ := exists_nat_ge (max |α z.1| |β z.2|)
  have := hz n
  rw [(clip_facts _ _).2 ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn), mul_self_eq_zero] at this
  rw [h', this]; rfl

/-- what is orthogonal to the products is a sum `a(X) + b(Y)` -/
theorem sum_of_orthogonal_products {m L : ℝ} (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) (hlc : Continuous l) (hl0 : ∀ z, 0 < l z)
    (hl : optimalPlan ε p p = (p.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (l z)) {z : V × V → ℝ} (hz : MemLp z 2 (optimalPlan ε p p))
    (h : ∀ u v : V → ℝ, Measurable u → Measurable v → HasCompactSupport u → HasCompactSupport v → (∃ C, ∀ x, |u x| ≤ C) → (∃ C, ∀ x, |v x| ≤ C) →
      ∫ x, u x ∂p.meas = 0 → ∫ x, v x ∂p.meas = 0 → ∫ y, z y * (u y.1 * v y.2 / l y) ∂optimalPlan ε p p = 0) :
    ∃ a b : V → ℝ, MemLp a 2 p.meas ∧ MemLp b 2 p.meas ∧ z =ᵐ[optimalPlan ε p p] fun y => a y.1 + b y.2 := by
  obtain ⟨a, b, -, -, ha, hb, hr, h0⟩ := exists_projection hm hmL hp hz
  refine ⟨a, b, ha, hb, ?_⟩
  obtain ⟨α, β, mα, mβ, hs⟩ := local_sum hlc hl0 hl (hr.integrable one_le_two) fun u v mu mv cu cv bu bv iu iv => by
    obtain ⟨C, hC⟩ := bounded_product hlc hl0 cu cv bu bv
    have ml := hlc.measurable
    have hq : MemLp (fun z : V × V => u z.1 * v z.2 / l z) 2 (optimalPlan ε p p) :=
      MemLp.of_bound (((mu.comp measurable_fst).mul (mv.comp measurable_snd)).div ml).aestronglyMeasurable C (ae_of_all _ hC)
    have o := HasZeroMeans.orthogonal_sum (zeroMeans_product hlc hl0 hl mu mv cu cv bu bv iu iv) hq ha hb
    have k1 : Integrable (fun y => z y * (u y.1 * v y.2 / l y)) (optimalPlan ε p p) := hz.integrable_mul hq
    have k2 : Integrable (fun y : V × V => (a y.1 + b y.2) * (u y.1 * v y.2 / l y)) (optimalPlan ε p p) := (memLp_sum ε ha hb).integrable_mul hq
    rw [← sub_eq_zero.2 ((h u v mu mv cu cv bu bv iu iv).trans o.symm), ← integral_sub k1 k2]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  filter_upwards [eq_zero_of_sum hr h0 mα mβ hs] with y hy
  have hy : z y - a y.1 - b y.2 = 0 := hy
  linarith

/-- the bounded functions in the range of the projection -/
def boundedZero (π : Measure (V × V)) [IsFiniteMeasure π] : Submodule ℝ (Lp ℝ 2 π) where
  carrier := {f | ∃ r : V × V → ℝ, Measurable r ∧ (∃ C, ∀ z, |r z| ≤ C) ∧ HasZeroMeans π r ∧ f =ᵐ[π] r}
  zero_mem' := ⟨0, measurable_zero, ⟨0, by simp⟩, ⟨by rw [condExp_zero], by rw [condExp_zero]⟩, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro f g ⟨r, mr, ⟨C, hC⟩, hr, fr⟩ ⟨s, ms, ⟨D, hD⟩, hs, gs⟩
    have ir : Integrable r π := Integrable.of_bound mr.aestronglyMeasurable C (ae_of_all _ hC)
    have is : Integrable s π := Integrable.of_bound ms.aestronglyMeasurable D (ae_of_all _ hD)
    refine ⟨r + s, mr.add ms, ⟨C + D, fun z => (abs_add_le _ _).trans (add_le_add (hC z) (hD z))⟩, ⟨?_, ?_⟩, (Lp.coeFn_add f g).trans (fr.add gs)⟩
    · simpa using (condExp_add ir is _).trans (hr.1.add hs.1)
    · simpa using (condExp_add ir is _).trans (hr.2.add hs.2)
  smul_mem' := by
    rintro c f ⟨r, mr, ⟨C, hC⟩, hr, fr⟩
    refine ⟨c • r, mr.const_smul c, ⟨|c| * C, fun z => ?_⟩, ⟨?_, ?_⟩, (Lp.coeFn_smul c f).trans (fr.const_smul c)⟩
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _)
    · simpa using (condExp_smul c r _).trans (hr.1.const_smul c)
    · simpa using (condExp_smul c r _).trans (hr.2.const_smul c)

theorem mem_closure_boundedZero {m L : ℝ} (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) (hlc : Continuous l) (hl0 : ∀ z, 0 < l z)
    (hl : optimalPlan ε p p = (p.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (l z)) {w : V × V → ℝ} (hw : MemLp w 2 (optimalPlan ε p p))
    (h0 : HasZeroMeans (optimalPlan ε p p) w) : hw.toLp w ∈ closure (boundedZero (optimalPlan ε p p) : Set (Lp ℝ 2 (optimalPlan ε p p))) := by
  obtain ⟨K, hK⟩ : ∃ K, K = (boundedZero (optimalPlan ε p p)).topologicalClosure := ⟨_, rfl⟩
  have cK : IsClosed (K : Set (Lp ℝ 2 (optimalPlan ε p p))) := hK ▸ Submodule.isClosed_topologicalClosure _
  have := cK.completeSpace_coe
  obtain ⟨y, hy, z, hz, e⟩ := K.exists_add_mem_mem_orthogonal (hw.toLp w)
  rw [Submodule.mem_orthogonal'] at hz
  -- the residual is orthogonal to the products
  obtain ⟨a, b, ha, hb, hab⟩ := sum_of_orthogonal_products hm hmL hp hlc hl0 hl (Lp.memLp z) fun u v mu mv cu cv bu bv iu iv => by
    obtain ⟨C, hC⟩ := bounded_product hlc hl0 cu cv bu bv
    have ml := hlc.measurable
    have mq : Measurable fun z : V × V => u z.1 * v z.2 / l z := ((mu.comp measurable_fst).mul (mv.comp measurable_snd)).div ml
    have hq : MemLp (fun z : V × V => u z.1 * v z.2 / l z) 2 (optimalPlan ε p p) := MemLp.of_bound mq.aestronglyMeasurable C (ae_of_all _ hC)
    have o := hz (hq.toLp _) (hK ▸ Submodule.le_topologicalClosure _ ⟨_, mq, ⟨C, hC⟩, zeroMeans_product hlc hl0 hl mu mv cu cv bu bv iu iv, hq.coeFn_toLp⟩)
    rw [L2.inner_def] at o
    rw [← o]
    refine integral_congr_ae (hq.coeFn_toLp.mono fun x hx => ?_)
    simp only [hx, RCLike.inner_apply, conj_trivial]; ring
  have e1 : ⟪z, hw.toLp w⟫ = 0 := by
    rw [L2.inner_def, ← HasZeroMeans.orthogonal_sum h0 hw ha hb]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp, hab] with x x1 x2
    simp only [x1, x2, RCLike.inner_apply, conj_trivial]; ring
  have e2 : z = 0 := by
    rw [e, inner_add_right, hz y hy, zero_add] at e1
    exact inner_self_eq_zero.1 e1
  rw [e, e2, add_zero]
  rw [hK] at hy
  exact hy

end Lin

/-- the density used for (planexpand), l. 5333–5370: the products `u(X)v(Y)/ℓ(X,Y)` have vanishing conditional means; what is orthogonal to
them is a sum `a(X) + b(Y)` with `a, b ∈ L²(p)`; and bounded functions are dense in the range of `𝖯` -/
theorem zeroMeans_dense (ε : Coeff) {p : PTwo V} {m L : ℝ} (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L)
    {l : V × V → ℝ} (hlc : Continuous l) (hl0 : ∀ z, 0 < l z)
    (hl : optimalPlan ε p p = (p.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (l z)) :
    (∀ u v : V → ℝ, Measurable u → Measurable v → HasCompactSupport u → HasCompactSupport v → (∃ C, ∀ x, |u x| ≤ C) → (∃ C, ∀ x, |v x| ≤ C) →
      ∫ x, u x ∂p.meas = 0 → ∫ x, v x ∂p.meas = 0 →
        (∃ C, ∀ z : V × V, |u z.1 * v z.2 / l z| ≤ C) ∧ HasZeroMeans (optimalPlan ε p p) fun z => u z.1 * v z.2 / l z) ∧
    (∀ z : V × V → ℝ, MemLp z 2 (optimalPlan ε p p) →
      (∀ u v : V → ℝ, Measurable u → Measurable v → HasCompactSupport u → HasCompactSupport v → (∃ C, ∀ x, |u x| ≤ C) → (∃ C, ∀ x, |v x| ≤ C) →
        ∫ x, u x ∂p.meas = 0 → ∫ x, v x ∂p.meas = 0 → ∫ y, z y * (u y.1 * v y.2 / l y) ∂optimalPlan ε p p = 0) →
      ∃ a b : V → ℝ, MemLp a 2 p.meas ∧ MemLp b 2 p.meas ∧ z =ᵐ[optimalPlan ε p p] fun y => a y.1 + b y.2) ∧
    ∀ w : V × V → ℝ, MemLp w 2 (optimalPlan ε p p) → HasZeroMeans (optimalPlan ε p p) w → ∀ η : ℝ, 0 < η →
      ∃ r : V × V → ℝ, Measurable r ∧ (∃ C, ∀ z, |r z| ≤ C) ∧ HasZeroMeans (optimalPlan ε p p) r ∧
        ∫ z, (w z - r z) ^ 2 ∂optimalPlan ε p p < η := by
  refine ⟨fun u v mu mv cu cv bu bv iu iv => ⟨bounded_product hlc hl0 cu cv bu bv, zeroMeans_product hlc hl0 hl mu mv cu cv bu bv iu iv⟩,
    fun z hz h => sum_of_orthogonal_products hm hmL hp hlc hl0 hl hz h, fun w hw h0 η hη => ?_⟩
  obtain ⟨f, ⟨r, mr, br, hr, fr⟩, hf⟩ := Metric.mem_closure_iff.1 (mem_closure_boundedZero hm hmL hp hlc hl0 hl hw h0) (√η) (Real.sqrt_pos.2 hη)
  refine ⟨r, mr, br, hr, ?_⟩
  have e : ∫ z, (w z - r z) ^ 2 ∂optimalPlan ε p p = ‖hw.toLp w - f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hw.toLp w) f, hw.coeFn_toLp, fr] with x x1 x2 x3
    simp only [x1, Pi.sub_apply, x2, x3, RCLike.inner_apply, conj_trivial]; ring
  rw [e, ← dist_eq_norm]
  exact (Real.lt_sqrt dist_nonneg).1 hf

end SGF
