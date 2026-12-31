module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A function orthogonal to the products of mean-zero functions is a sum

Manuscript, l. 5344–5355: if `F` is integrable on products of balls and `∫∫ F(x,y) u(x) v(y) dp dp = 0` for all bounded, compactly supported `u, v` with
integral zero, then `F(x,y) = α(x) + β(y)` almost everywhere. -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V]

theorem ae_zero_of_rectangles {ν : Measure V} [IsFiniteMeasure ν] {F : V × V → ℝ} (hF : Integrable F (ν.prod ν))
    (h : ∀ A B : Set V, MeasurableSet A → MeasurableSet B → ∫ z in A ×ˢ B, F z ∂(ν.prod ν) = 0) : F =ᵐ[ν.prod ν] 0 := by
  have hu : ∫ z, F z ∂(ν.prod ν) = 0 := by
    have := h univ univ .univ .univ
    rwa [univ_prod_univ, setIntegral_univ] at this
  refine hF.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ s hs
  · rintro - ⟨s, hs, t, ht, rfl⟩
    exact h s t hs ht
  · intro t ht h'
    rw [setIntegral_compl ht hF, h', hu, sub_zero]
  · intro f hd hf he
    rw [integral_iUnion hf hd hF.integrableOn]
    simp [he]

/-- the case of a finite measure -/
theorem sum_of_orthogonal {ν : Measure V} [IsFiniteMeasure ν] {F : V × V → ℝ} (hF : Integrable F (ν.prod ν)) {χ : V → ℝ} (hχ : Measurable χ) {C : ℝ}
    (hC : ∀ x, |χ x| ≤ C) (h1 : ∫ x, χ x ∂ν = 1)
    (h : ∀ u v : V → ℝ, Measurable u → Measurable v → (∃ C, ∀ x, |u x| ≤ C) → (∃ C, ∀ x, |v x| ≤ C) → ∫ x, u x ∂ν = 0 → ∫ x, v x ∂ν = 0 →
      ∫ z, F z * (u z.1 * v z.2) ∂(ν.prod ν) = 0) :
    ∀ᵐ z ∂(ν.prod ν), F z = (∫ y, F (z.1, y) * χ y ∂ν) + (∫ x, F (x, z.2) * χ x ∂ν) - ∫ w, F w * (χ w.1 * χ w.2) ∂(ν.prod ν) := by
  -- products with bounded functions are integrable
  have ib {g : V × V → ℝ} (mg : Measurable g) (bg : ∃ C, ∀ z, |g z| ≤ C) : Integrable (fun z => F z * g z) (ν.prod ν) := by
    obtain ⟨K, hK⟩ := bg
    exact hF.mul_bdd mg.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hK z)
  have i1 : Integrable (fun z : V × V => F z * χ z.2) (ν.prod ν) := ib (by fun_prop) ⟨C, fun z => hC _⟩
  have i2 : Integrable (fun z : V × V => F z * χ z.1) (ν.prod ν) := ib (by fun_prop) ⟨C, fun z => hC _⟩
  have ia := i1.integral_prod_left
  have ib' := i2.integral_prod_right
  obtain ⟨α, hα⟩ : ∃ α : V → ℝ, α = fun x => ∫ y, F (x, y) * χ y ∂ν := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : V → ℝ, β = fun y => ∫ x, F (x, y) * χ x ∂ν := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ w, F w * (χ w.1 * χ w.2) ∂(ν.prod ν) := ⟨_, rfl⟩
  have ia : Integrable α ν := hα ▸ ia
  have ib' : Integrable β ν := hβ ▸ ib'
  have key := ae_zero_of_rectangles (ν := ν) (F := fun z => F z - α z.1 - β z.2 + c) (((hF.sub (ia.comp_fst ν)).sub (ib'.comp_snd ν)).add (integrable_const c))
    fun A B hA hB => ?_
  · filter_upwards [key] with z hz
    have hz : F z - α z.1 - β z.2 + c = 0 := hz
    rw [← hc, ← congrFun hα z.1, ← congrFun hβ z.2]
    linarith
  have hAB := hA.prod hB
  -- the integral over the rectangle
  have e1 : ∫ z in A ×ˢ B, α z.1 ∂(ν.prod ν) = ν.real B * ∫ x in A, α x ∂ν := by
    have := setIntegral_prod_mul (μ := ν) (ν := ν) α (fun _ => (1 : ℝ)) A B
    simp only [mul_one] at this
    rw [this]; simp [mul_comm]
  have e2 : ∫ z in A ×ˢ B, β z.2 ∂(ν.prod ν) = ν.real A * ∫ y in B, β y ∂ν := by
    have := setIntegral_prod_mul (μ := ν) (ν := ν) (fun _ => (1 : ℝ)) β A B
    simp only [one_mul] at this
    rw [this]; simp
  have e3 : ∫ _ in A ×ˢ B, c ∂(ν.prod ν) = ν.real A * ν.real B * c := by
    rw [setIntegral_const, measureReal_prod_prod, smul_eq_mul]
  have k1 := (ia.comp_fst ν).integrableOn (s := A ×ˢ B)
  have k2 := (ib'.comp_snd ν).integrableOn (s := A ×ˢ B)
  have k0 := hF.integrableOn (s := A ×ˢ B)
  have E : ∫ z in A ×ˢ B, (F z - α z.1 - β z.2 + c) ∂(ν.prod ν) =
      ∫ z in A ×ˢ B, F z ∂(ν.prod ν) - ν.real B * (∫ x in A, α x ∂ν) - ν.real A * (∫ y in B, β y ∂ν) + ν.real A * ν.real B * c := by
    have k3 : IntegrableOn (fun z => F z - α z.1) (A ×ˢ B) (ν.prod ν) := k0.sub k1
    have k4 : IntegrableOn (fun z => F z - α z.1 - β z.2) (A ×ˢ B) (ν.prod ν) := k3.sub k2
    rw [integral_add k4 (integrable_const c), integral_sub k3 k2, integral_sub k0 k1, e1, e2, e3]
  rw [E]
  -- the test functions
  set u : V → ℝ := A.indicator fun _ => 1 with hu
  set v : V → ℝ := B.indicator fun _ => 1 with hv
  have mu : Measurable u := measurable_const.indicator hA
  have mv : Measurable v := measurable_const.indicator hB
  have bu : ∀ x, |u x| ≤ 1 := fun x => by by_cases hx : x ∈ A <;> simp [hu, hx]
  have bv : ∀ x, |v x| ≤ 1 := fun x => by by_cases hx : x ∈ B <;> simp [hv, hx]
  have iχ : Integrable χ ν := Integrable.of_bound hχ.aestronglyMeasurable C (ae_of_all _ hC)
  have iu : Integrable u ν := Integrable.of_bound mu.aestronglyMeasurable 1 (ae_of_all _ bu)
  have iv : Integrable v ν := Integrable.of_bound mv.aestronglyMeasurable 1 (ae_of_all _ bv)
  have ju : ∫ x, u x ∂ν = ν.real A := by rw [hu, integral_indicator hA]; simp
  have jv : ∫ x, v x ∂ν = ν.real B := by rw [hv, integral_indicator hB]; simp
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have T := h (fun x => u x - ν.real A * χ x) (fun x => v x - ν.real B * χ x) (by fun_prop) (by fun_prop)
    ⟨1 + ν.real A * C, fun x => (abs_sub _ _).trans (add_le_add (bu x) (by rw [abs_mul, abs_of_nonneg measureReal_nonneg]; gcongr; exact hC x))⟩
    ⟨1 + ν.real B * C, fun x => (abs_sub _ _).trans (add_le_add (bv x) (by rw [abs_mul, abs_of_nonneg measureReal_nonneg]; gcongr; exact hC x))⟩
    (by rw [integral_sub iu (iχ.const_mul _), integral_const_mul, ju, h1]; ring) (by rw [integral_sub iv (iχ.const_mul _), integral_const_mul, jv, h1]; ring)
  have bb {f g : V → ℝ} {a b : ℝ} (ha : ∀ x, |f x| ≤ a) (hb : ∀ x, |g x| ≤ b) : ∃ K, ∀ z : V × V, |f z.1 * g z.2| ≤ K :=
    ⟨a * b, fun z => by rw [abs_mul]; exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha 0))⟩
  have n1 := ib (g := fun z => u z.1 * v z.2) (by fun_prop) (bb bu bv)
  have n2 := ib (g := fun z => u z.1 * χ z.2) (by fun_prop) (bb bu hC)
  have n3 := ib (g := fun z => χ z.1 * v z.2) (by fun_prop) (bb hC bv)
  have n4 := ib (g := fun z => χ z.1 * χ z.2) (by fun_prop) (bb hC hC)
  have s1 : ∫ z, F z * (u z.1 * v z.2) ∂(ν.prod ν) = ∫ z in A ×ˢ B, F z ∂(ν.prod ν) := by
    rw [← integral_indicator hAB]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases h1 : z.1 ∈ A <;> by_cases h2 : z.2 ∈ B <;> simp [hu, hv, h1, h2]
  have s2 : ∫ z, F z * (u z.1 * χ z.2) ∂(ν.prod ν) = ∫ x in A, α x ∂ν := by
    rw [integral_prod _ n2, ← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ A <;> simp [hu, hα, hx]
  have s3 : ∫ z, F z * (χ z.1 * v z.2) ∂(ν.prod ν) = ∫ y in B, β y ∂ν := by
    rw [integral_prod_symm _ n3, ← integral_indicator hB]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ B <;> simp [hv, hβ, hx]
  have T' : ∫ z, F z * ((u z.1 - ν.real A * χ z.1) * (v z.2 - ν.real B * χ z.2)) ∂(ν.prod ν) =
      ∫ z, F z * (u z.1 * v z.2) ∂(ν.prod ν) - ν.real B * (∫ z, F z * (u z.1 * χ z.2) ∂(ν.prod ν)) - ν.real A * (∫ z, F z * (χ z.1 * v z.2) ∂(ν.prod ν)) +
        ν.real A * ν.real B * ∫ z, F z * (χ z.1 * χ z.2) ∂(ν.prod ν) := by
    have k3 : Integrable (fun z => F z * (u z.1 * v z.2) - ν.real B * (F z * (u z.1 * χ z.2))) (ν.prod ν) := n1.sub (n2.const_mul _)
    have k4 : Integrable (fun z => F z * (u z.1 * v z.2) - ν.real B * (F z * (u z.1 * χ z.2)) - ν.real A * (F z * (χ z.1 * v z.2))) (ν.prod ν) :=
      k3.sub (n3.const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub n1 (n2.const_mul _), ← integral_sub k3 (n3.const_mul _),
      ← integral_add k4 (n4.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [T', s1, s2, s3, ← hc] at T
  exact T

/-- the case of a law and of functions integrable on products of balls -/
theorem exists_sum_of_orthogonal [BorelSpace V] [ProperSpace V] [SecondCountableTopology V] {μ : Measure V} [IsProbabilityMeasure μ] {F : V × V → ℝ} (mF : Measurable F)
    (hF : ∀ R : ℝ, IntegrableOn F (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R) (μ.prod μ))
    (h : ∀ u v : V → ℝ, Measurable u → Measurable v → HasCompactSupport u → HasCompactSupport v → (∃ C, ∀ x, |u x| ≤ C) → (∃ C, ∀ x, |v x| ≤ C) →
      ∫ x, u x ∂μ = 0 → ∫ x, v x ∂μ = 0 → ∫ z, F z * (u z.1 * v z.2) ∂(μ.prod μ) = 0) :
    ∃ α β : V → ℝ, Measurable α ∧ Measurable β ∧ ∀ᵐ z ∂(μ.prod μ), F z = α z.1 + β z.2 := by
  -- a ball of positive mass
  have hU : (⋃ n : ℕ, Metric.closedBall (0 : V) n) = univ := Metric.iUnion_closedBall_nat 0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < μ (Metric.closedBall 0 N) := by
    by_contra hne
    push Not at hne
    have : μ univ = 0 := by rw [← hU]; exact measure_iUnion_null fun n => le_antisymm (hne n) zero_le
    simp at this
  have hN' : 0 < μ.real (Metric.closedBall 0 N) := ENNReal.toReal_pos hN.ne' (measure_ne_top _ _)
  obtain ⟨χ, hχ⟩ : ∃ χ : V → ℝ, χ = (Metric.closedBall 0 N).indicator fun _ => (μ.real (Metric.closedBall (0 : V) N))⁻¹ := ⟨_, rfl⟩
  have mχ : Measurable χ := hχ ▸ measurable_const.indicator measurableSet_closedBall
  have bχ : ∀ x, |χ x| ≤ (μ.real (Metric.closedBall (0 : V) N))⁻¹ := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : V) N
    · rw [hχ, indicator_of_mem hx, abs_of_pos (inv_pos.2 hN')]
    · rw [hχ, indicator_of_notMem hx, abs_zero]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ w, F w * (χ w.1 * χ w.2) ∂(μ.prod μ) := ⟨_, rfl⟩
  have mα : Measurable fun x => ∫ y, F (x, y) * χ y ∂μ :=
    (StronglyMeasurable.integral_prod_right (f := fun x y => F (x, y) * χ y) (Measurable.stronglyMeasurable (by fun_prop))).measurable
  have mβ : Measurable fun y => ∫ x, F (x, y) * χ x ∂μ :=
    (StronglyMeasurable.integral_prod_left (f := fun x y => F (x, y) * χ x) (Measurable.stronglyMeasurable (by fun_prop))).measurable
  refine ⟨fun x => (∫ y, F (x, y) * χ y ∂μ) - c, fun y => ∫ x, F (x, y) * χ x ∂μ, mα.sub_const c, mβ, ?_⟩
  -- the statement on each product of balls
  have step (n : ℕ) (hn : N ≤ n) : ∀ᵐ z ∂(μ.prod μ), z ∈ Metric.closedBall (0 : V) n ×ˢ Metric.closedBall (0 : V) n →
      F z = (∫ y, F (z.1, y) * χ y ∂μ) - c + ∫ x, F (x, z.2) * χ x ∂μ := by
    obtain ⟨K, hK⟩ : ∃ K, K = Metric.closedBall (0 : V) n := ⟨_, rfl⟩
    have mK : MeasurableSet K := hK ▸ measurableSet_closedBall
    have z0 : ∀ x, x ∉ K → χ x = 0 := fun x hx => by
      rw [hχ, indicator_of_notMem]
      exact fun h => hx (hK ▸ Metric.closedBall_subset_closedBall (by exact_mod_cast hn) h)
    have cK {u : V → ℝ} : HasCompactSupport (K.indicator u) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : V) (n : ℝ)) fun x hx => indicator_of_notMem (hK ▸ hx) _
    have bK {u : V → ℝ} (hu : ∃ C, ∀ x, |u x| ≤ C) : ∃ C, ∀ x, |K.indicator u x| ≤ C := by
      obtain ⟨C, hC⟩ := hu
      refine ⟨C, fun x => ?_⟩
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]; exact hC x
      · rw [indicator_of_notMem hx, abs_zero]; exact (abs_nonneg _).trans (hC x)
    have R (f : V → ℝ) (hf : ∀ x, x ∉ K → f x = 0) : ∫ x, f x ∂μ.restrict K = ∫ x, f x ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero hf
    have R2 (f : V × V → ℝ) (hf : ∀ x, x ∉ K ×ˢ K → f x = 0) : ∫ x, f x ∂((μ.restrict K).prod (μ.restrict K)) = ∫ x, f x ∂(μ.prod μ) := by
      rw [Measure.prod_restrict]; exact setIntegral_eq_integral_of_forall_compl_eq_zero hf
    have hFK := hF n
    rw [← hK, IntegrableOn, ← Measure.prod_restrict] at hFK
    have key := sum_of_orthogonal (ν := μ.restrict K) hFK mχ bχ (by
      rw [R _ z0, hχ, integral_indicator measurableSet_closedBall]; simp [hN'.ne']) fun u v mu mv bu bv iu iv => by
        have := h (K.indicator u) (K.indicator v) (mu.indicator mK) (mv.indicator mK) cK cK (bK bu) (bK bv) (by rw [integral_indicator mK, iu]) (by rw [integral_indicator mK, iv])
        rw [← R2 _ fun z hz => ?_] at this
        · rw [← this, Measure.prod_restrict]
          refine setIntegral_congr_fun (mK.prod mK) fun z hz => ?_
          simp only [indicator_of_mem hz.1, indicator_of_mem hz.2]
        · rw [mem_prod, not_and_or] at hz
          rcases hz with hz | hz <;> simp [indicator_of_notMem hz]
    rw [Measure.prod_restrict, ae_restrict_iff' (mK.prod mK)] at key
    filter_upwards [key] with z hz hz'
    rw [hz (hK ▸ hz'), ← Measure.prod_restrict, R _ fun x hx => by rw [z0 x hx, mul_zero], R _ fun x hx => by rw [z0 x hx, mul_zero], R2 _ fun w hw => ?_, ← hc]
    · ring
    · rw [mem_prod, not_and_or] at hw
      rcases hw with hw | hw <;> simp [z0 _ hw]
  have all := ae_all_iff.2 fun n : ℕ => step (N + n) (by omega)
  filter_upwards [all] with z hz
  obtain ⟨n, hn⟩ := exists_nat_ge (max ‖z.1‖ ‖z.2‖)
  refine hz n ⟨?_, ?_⟩ <;> rw [mem_closedBall_zero_iff] <;> push_cast
  · linarith [le_max_left ‖z.1‖ ‖z.2‖, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · linarith [le_max_right ‖z.1‖ ‖z.2‖, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

end SGF.Lin
