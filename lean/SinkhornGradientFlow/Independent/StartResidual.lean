module

public import SinkhornGradientFlow.Independent.StartResponse
public import SinkhornGradientFlow.Independent.StartProp
public import SinkhornGradientFlow.Plans.RowLaw
public import SinkhornGradientFlow.Independent.StartSpeed

/-! # The residual of the approximate trajectory (lines 17335 to 17349) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

lemma mehler_sub_of_integrable {f g : ℝ → EuclideanSpace ℝ ι}
    (hf : ∀ a b : ℝ, Integrable (fun z => f (a + b * z)) (gaussianReal 0 1))
    (hg : ∀ a b : ℝ, Integrable (fun z => g (a + b * z)) (gaussianReal 0 1)) (ρ : ℝ) :
    mehler ρ (fun u => f u - g u) = fun u => mehler ρ f u - mehler ρ g u := by
  funext u
  exact integral_sub (hf _ _) (hg _ _)

lemma integrable_row_of_bound {f : ℝ → EuclideanSpace ℝ ι} {C : ℝ} (mf : Measurable f) (bd : ∀ u, ‖f u‖ ≤ C)
    (a b : ℝ) : Integrable (fun z => f (a + b * z)) (gaussianReal 0 1) :=
  (integrable_const C).mono' (mf.comp ((measurable_const.add (measurable_const.mul measurable_id)))).aestronglyMeasurable
    (.of_forall fun _ => bd _)

lemma integrable_row_hermSum (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (x y : ℝ) :
    Integrable (fun z => hermSum N a (x + y * z)) (gaussianReal 0 1) := by
  have e : (fun z => hermSum N a (x + y * z)) = fun z => ∑ j ∈ Finset.Icc 1 N, He (2 * j) (x + y * z) • a j := rfl
  rw [e]
  exact integrable_finsetSum _ fun j _ => (integrable_He_row (2 * j) x y).smul_const (a j)

lemma norm_mehler_le_of_bound {f : ℝ → EuclideanSpace ℝ ι} {C : ℝ} (bd : ∀ u, ‖f u‖ ≤ C) (ρ u : ℝ) :
    ‖mehler ρ f u‖ ≤ C := by
  refine (norm_integral_le_of_norm_le_const (C := C) (.of_forall fun z => bd _)).trans_eq ?_
  rw [probReal_univ, mul_one]

/-- **l. 17335–17349**: the residual of `(v̂, wU)`, from (ng:eq:start-response) and the equation for `v`; `M` bounds the
constants of `profile_bounds` and `truncated_profile` at the time `τ` -/
theorem residual_estimate {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀) :
    ∃ (C : ℝ → ℝ) (t₀ δ₀ κ₀ : ℝ), 0 < t₀ ∧ 0 < δ₀ ∧ 0 < κ₀ ∧ ∀ t, 0 < t → t < t₀ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ (p p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r →
      ∀ m Mm, IsProfile m κ₀ → (∀ x, ‖m x‖ ≤ Mm) → HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) →
      ∀ w, IsScalar B t w → ∀ (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι), ∀ α ∈ Ioc (0 : ℝ) 1, ∀ T > 1,
      √(∫ u, ‖m u - inputPoly θ₀ B t w N a α T u‖ ^ 2 ∂gaussianReal 0 1) ≤ Real.exp (-4 * T) →
      ∀ (M τ : ℝ) (vh vh₁ : ℝ → EuclideanSpace ℝ ι), τ ≤ T → Measurable vh → (∀ u, vh (-u) = vh u) →
        ∫ u, vh u ∂gaussianReal 0 1 = 0 → 2 * ell B α T τ ^ (0.95 : ℝ) ≤ δ₀ → (∀ u, ‖vh u‖ ≤ 2 * ell B α T τ ^ (0.95 : ℝ)) →
        eLpNorm (fun u => vh u - profile θ₀ B t w N a α T τ u) 2 (gaussianReal 0 1) +
            eLpNorm (fun u => vh₁ u - profileRate θ₀ B t w N a α T τ u) 2 (gaussianReal 0 1) ≤
          ENNReal.ofReal (M * ell B α T τ ^ (1.95 : ℝ)) →
        ∀ q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), q.meas = (gaussianReal 0 1).map (fun u => withLast (vh u) (w τ * u)) →
          eLpNorm (fun u => withLast (vh₁ u) (deriv w τ * u) - ε.1 • velocity ε q p' (withLast (vh u) (w τ * u))) 2
              (gaussianReal 0 1) ≤
            ENNReal.ofReal (C M * (ell B α T τ ^ (1.95 : ℝ) + t⁻¹ * corrF (t * w τ * B) ^ 2 * Real.exp (-4 * T) +
              ell B α T τ ^ (1.425 : ℝ) + ell B α T τ ^ (0.95 : ℝ) * Mm)) := by
  obtain ⟨C₀, t₁, δ₀, κ₀, t10, δ00, κ00, sr⟩ := start_response (ι := ι) (K₀ := K₀) hB hB1 hB2 hθ hc₀
  refine ⟨fun M => (3 + B ^ 2) * |M| + 1 + 4 * |C₀|, min t₁ (min 1 (θ₀ + 1)⁻¹), δ₀, κ₀,
    lt_min t10 (lt_min one_pos (inv_pos.2 (by positivity))), δ00, κ00, ?_⟩
  intro t t0 tt ε hε p p' r hp m Mm prof mb dens w hw N a α hα T T1 approx M τ vh vh₁ τT mv ev cen small bd close q hq
  have tt1 : t < t₁ := tt.trans_le (min_le_left _ _)
  have t1 : t ≤ 1 := (tt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have tθ : θ₀ * t ^ 30 ≤ 1 := by
    have h : t < (θ₀ + 1)⁻¹ := tt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : t ^ 30 ≤ t := by
      refine (pow_le_pow_of_le_one t0.le t1 (show 1 ≤ 30 by norm_num)).trans_eq (pow_one t)
    refine (mul_le_mul_of_nonneg_left (h2.trans h.le) hθ).trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  set b := 1 - θ₀ * t ^ 30 with hbd
  have b0 : 0 ≤ b := by
    rw [hbd]
    linarith
  have b1 : b ≤ 1 := by
    have : 0 ≤ θ₀ * t ^ 30 := mul_nonneg hθ (pow_nonneg t0.le _)
    rw [hbd]
    linarith
  set c := corrF (t * w τ * B) with hcd
  set d := corrF (t * w τ ^ 2) with hdd
  have wτ := hw.mem τ
  have c0 : 0 ≤ c := corrF_nonneg (mul_nonneg (mul_nonneg t0.le wτ.1.le) hB.le)
  have c1 : c < 1 := (corrF_mem _).2
  have d0 : 0 ≤ d := corrF_nonneg (mul_nonneg t0.le (sq_nonneg _))
  have d1 : d < 1 := (corrF_mem _).2
  have dw : d ≤ t * w τ ^ 2 := corrF_le (mul_nonneg t0.le (sq_nonneg _))
  set l := ell B α T τ with hl
  have l0 : 0 < l := by
    rw [hl]
    unfold ell
    have := hα.1
    exact mul_pos (mul_pos this (Real.exp_pos _)) (lt_min one_pos (Real.exp_pos _))
  set δ := 2 * l ^ (0.95 : ℝ) with hδ
  have δ0 : 0 ≤ δ := mul_nonneg zero_le_two (Real.rpow_nonneg l0.le _)
  have Mm0 : 0 ≤ Mm := (norm_nonneg _).trans (mb 0)
  set X := fun u => withLast (vh u) (w τ * u) with hX
  have mX : Measurable X := (continuous_withLast.measurable.comp (mv.prodMk (measurable_const.mul measurable_id)) :)
  have mm : Measurable m := (continuousOn_univ.1 prof.analytic.continuousOn).measurable
  set F := fun u => opA b t c d vh u + t⁻¹ • mehler c m u with hF
  set E := fun u => ε.1 • velocity ε q p' (X u) - withLast (F u) (t⁻¹ * (B * c - w τ * d) * u) with hE
  have Ebound : √(∫ u, ‖E u‖ ^ 2 ∂gaussianReal 0 1) ≤ C₀ * (δ ^ (3 / 2 : ℝ) + δ * Mm) := by
    have h := sr t t0 tt1 ε hε p p' r hp m prof dens Mm mb (w τ) wτ vh mv δ small bd q hq
    rw [hE, hε]
    exact h
  -- square integrability
  have mmeh : ∀ {f : ℝ → EuclideanSpace ℝ ι} (ρ : ℝ), Measurable f → StronglyMeasurable (mehler ρ f) :=
    fun ρ mf => stronglyMeasurable_mehler' mf.stronglyMeasurable
  have mF : StronglyMeasurable F := by
    have a1 : StronglyMeasurable vh := mv.stronglyMeasurable
    exact ((((a1.sub (mmeh (c ^ 2) mv)).const_smul b).sub ((mmeh d mv).const_smul t⁻¹))).add
      ((mmeh c mm).const_smul t⁻¹)
  have Fbd : ∀ u, ‖F u‖ ≤ |b| * (δ + δ) + |t⁻¹| * δ + |t⁻¹| * Mm := by
    intro u
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (bd u) (norm_mehler_le_of_bound bd _ _)))
        (abs_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_mehler_le_of_bound bd _ _) (abs_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_mehler_le_of_bound mb _ _) (abs_nonneg _)
  have LV : MemLp (fun u => ε.1 • velocity ε q p' (X u)) 2 (gaussianReal 0 1) := by
    have h : MemLp (velocity ε q p') 2 ((gaussianReal 0 1).map X) := by
      rw [← hq]
      exact memLp_velocity ε q p'
    exact (h.comp_of_map mX.aemeasurable).const_smul ε.1
  have mF' : StronglyMeasurable F := mF
  have LW : MemLp (fun u => withLast (F u) (t⁻¹ * (B * c - w τ * d) * u)) 2 (gaussianReal 0 1) := by
    set k := t⁻¹ * (B * c - w τ * d) with hk
    set K := |b| * (δ + δ) + |t⁻¹| * δ + |t⁻¹| * Mm with hK
    have L1 : MemLp (fun u : ℝ => K + |k| * ‖u‖) 2 (gaussianReal 0 1) :=
      (memLp_const K).add ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm.const_mul |k|)
    have meas : AEStronglyMeasurable (fun u => withLast (F u) (k * u)) (gaussianReal 0 1) :=
      (continuous_withLast.comp_stronglyMeasurable
        (mF.prodMk (measurable_const.mul measurable_id).stronglyMeasurable)).aestronglyMeasurable
    refine L1.of_le meas (.of_forall fun u => ?_)
    have K0 : 0 ≤ K := (norm_nonneg _).trans (Fbd u)
    rw [Real.norm_of_nonneg (add_nonneg K0 (mul_nonneg (abs_nonneg _) (norm_nonneg _)))]
    have n : ‖withLast (F u) (k * u)‖ ≤ ‖F u‖ + |k * u| := by
      refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _))).1 ?_
      rw [norm_parts_sq, firstPart_withLast, lastPart_withLast, ← sq_abs (k * u)]
      have := mul_nonneg (norm_nonneg (F u)) (abs_nonneg (k * u))
      linear_combination 2 * this
    refine n.trans (add_le_add (Fbd u) ?_)
    rw [abs_mul, Real.norm_eq_abs]
  have LE : MemLp E 2 (gaussianReal 0 1) := LV.sub LW
  have eE : eLpNorm E 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (|C₀| * (δ ^ (3 / 2 : ℝ) + δ * Mm)) := by
    rw [eLpNorm_two_eq LE]
    refine ENNReal.ofReal_le_ofReal (Ebound.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ?_))
    exact add_nonneg (Real.rpow_nonneg δ0 _) (mul_nonneg δ0 Mm0)
  -- the profile and the input
  set pr := profile θ₀ B t w N a α T τ with hpr
  set ip := inputPoly θ₀ B t w N a α T with hip
  set h := fun u => pr u - vh u with hh
  set g := fun u => ip u - m u with hg
  have cpr : Continuous pr := continuous_hermSum _ _
  have cip : Continuous ip := continuous_hermSum _ _
  have lpr : MemLp pr 2 (gaussianReal 0 1) := memLp_hermSum _ _ 2 (by simp)
  have lip : MemLp ip 2 (gaussianReal 0 1) := memLp_hermSum _ _ 2 (by simp)
  have lvh : MemLp vh 2 (gaussianReal 0 1) :=
    (memLp_const δ).mono' mv.aestronglyMeasurable (.of_forall bd)
  have lm : MemLp m 2 (gaussianReal 0 1) := (memLp_const Mm).mono' mm.aestronglyMeasurable (.of_forall mb)
  have lh : MemLp h 2 (gaussianReal 0 1) := lpr.sub lvh
  have lg : MemLp g 2 (gaussianReal 0 1) := lip.sub lm
  have mh : StronglyMeasurable h := (cpr.measurable.sub mv).stronglyMeasurable
  have mg : StronglyMeasurable g := (cip.measurable.sub mm).stronglyMeasurable
  have even_herm : ∀ (c' : ℕ → EuclideanSpace ℝ ι) (u : ℝ), hermSum N c' (-u) = hermSum N c' u := fun c' u => by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun z : ℝ => z • c' j) (He_neg_even j u)
  have hev : ∀ u, h (-u) = h u := fun u => by
    change pr (-u) - vh (-u) = pr u - vh u
    rw [ev, show pr (-u) = pr u from even_herm _ u]
  have gev : ∀ u, g (-u) = g u := fun u => by
    change ip (-u) - m (-u) = ip u - m u
    rw [prof.even, show ip (-u) = ip u from even_herm _ u]
  have hcen : ∫ u, h u ∂gaussianReal 0 1 = 0 := by
    rw [hh, integral_sub (lpr.integrable one_le_two) (lvh.integrable one_le_two), cen, sub_zero]
    exact integral_hermSum _ _
  have gcen : ∫ u, g u ∂gaussianReal 0 1 = 0 := by
    rw [hg, integral_sub (lip.integrable one_le_two) (lm.integrable one_le_two), prof.centered, sub_zero]
    exact integral_hermSum _ _
  have gsmall : eLpNorm g 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (Real.exp (-4 * T)) := by
    rw [eLpNorm_two_eq lg]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) approx)
    congr 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    change ‖ip u - m u‖ ^ 2 = ‖m u - ip u‖ ^ 2
    rw [norm_sub_rev]
  -- the three linear terms
  have Mg : eLpNorm (t⁻¹ • mehler c g) 2 (gaussianReal 0 1)
      ≤ ENNReal.ofReal (t⁻¹ * c ^ 2 * Real.exp (-4 * T)) := by
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 t0.le), mul_assoc,
      ENNReal.ofReal_mul (inv_nonneg.2 t0.le), ENNReal.ofReal_mul (sq_nonneg c)]
    exact mul_le_mul_right ((eLpNorm_mehler_even_le c0 c1 mg lg gev gcen).trans (mul_le_mul_right gsmall _)) _
  have opAh : eLpNorm (opA b t c d h) 2 (gaussianReal 0 1)
      ≤ ENNReal.ofReal (2 + B ^ 2) * eLpNorm h 2 (gaussianReal 0 1) := by
    have e : opA b t c d h = (b • fun u => h u - mehler (c ^ 2) h u) - t⁻¹ • mehler d h := rfl
    have c2 : (c ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg _) (pow_le_one₀ c0 c1.le)
    have a1 : eLpNorm (b • fun u => h u - mehler (c ^ 2) h u) 2 (gaussianReal 0 1)
        ≤ 2 * eLpNorm h 2 (gaussianReal 0 1) := by
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg b0, two_mul]
      refine (mul_le_of_le_one_left (zero_le) (ENNReal.ofReal_le_one.2 b1)).trans ?_
      exact (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl (eLpNorm_mehler_le c2 mh one_le_two (by simp)))
    have a2 : eLpNorm (t⁻¹ • mehler d h) 2 (gaussianReal 0 1)
        ≤ ENNReal.ofReal (B ^ 2) * eLpNorm h 2 (gaussianReal 0 1) := by
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 t0.le)]
      refine (mul_le_mul_right (eLpNorm_mehler_even_le d0 d1 mh lh hev hcen) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 t0.le)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have k1 : t⁻¹ * d ≤ w τ ^ 2 := by
        rw [inv_mul_le_iff₀ t0]
        exact dw
      have k2 : w τ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ wτ.1.le wτ.2.le 2
      rw [sq d, ← mul_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg (inv_nonneg.2 t0.le) d0) d1.le).trans (k1.trans k2)
    rw [e]
    refine (eLpNorm_sub_le one_le_two).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_add zero_le_two (sq_nonneg B), add_mul, ENNReal.ofReal_ofNat]
  -- the decomposition of the residual
  have rowvh := integrable_row_of_bound mv bd
  have rowm := integrable_row_of_bound mm mb
  have rowpr : ∀ x y : ℝ, Integrable (fun z => pr (x + y * z)) (gaussianReal 0 1) := integrable_row_hermSum _ _
  have rowip : ∀ x y : ℝ, Integrable (fun z => ip (x + y * z)) (gaussianReal 0 1) := integrable_row_hermSum _ _
  have split : ∀ u, vh₁ u - F u = (vh₁ u - profileRate θ₀ B t w N a α T τ u)
      + (opA b t c d h u + t⁻¹ • mehler c g u) := by
    intro u
    have e1 : profileRate θ₀ B t w N a α T τ u = opA b t c d pr u + t⁻¹ • mehler c ip u := rfl
    have e2 : opA b t c d h u = opA b t c d pr u - opA b t c d vh u := by
      unfold opA
      rw [hh, mehler_sub_of_integrable rowpr rowvh, mehler_sub_of_integrable rowpr rowvh]
      simp only [smul_sub]
      abel
    have e3 : mehler c g u = mehler c ip u - mehler c m u := by
      rw [hg, mehler_sub_of_integrable rowip rowm]
    rw [e1, e2, e3, hF, smul_sub]
    dsimp only
    abel
  have dw' : deriv w τ = t⁻¹ * (B * c - w τ * d) := (hw.deriv τ).deriv
  have res : (fun u => withLast (vh₁ u) (deriv w τ * u) - ε.1 • velocity ε q p' (withLast (vh u) (w τ * u)))
      = fun u => withLast (vh₁ u - F u) 0 - E u := by
    funext u
    have e : withLast (vh₁ u) (deriv w τ * u)
        = withLast (vh₁ u - F u) 0 + withLast (F u) (t⁻¹ * (B * c - w τ * d) * u) := by
      rw [dw']
      ext (i | i) <;> simp [withLast, joinE]
    rw [e]
    exact (sub_sub_eq_add_sub _ _ _).symm
  have mr : AEStronglyMeasurable (fun u => vh₁ u - F u) (gaussianReal 0 1) := by
    have m1 : AEStronglyMeasurable (fun u => vh₁ u - profileRate θ₀ B t w N a α T τ u) (gaussianReal 0 1) := by
      by_contra h
      rw [eLpNorm_of_not_aestronglyMeasurable h, add_top, top_le_iff] at close
      exact ENNReal.ofReal_ne_top close
    have m2 : StronglyMeasurable (profileRate θ₀ B t w N a α T τ) := by
      have a1 : Continuous (profile θ₀ B t w N a α T τ) := continuous_hermSum _ _
      have a2 : Continuous (inputPoly θ₀ B t w N a α T) := continuous_hermSum _ _
      exact ((((a1.stronglyMeasurable.sub (mmeh (c ^ 2) a1.measurable)).const_smul b).sub
        ((mmeh d a1.measurable).const_smul t⁻¹))).add ((mmeh c a2.measurable).const_smul t⁻¹)
    refine ((m1.add m2.aestronglyMeasurable).sub mF.aestronglyMeasurable).congr (.of_forall fun u => ?_)
    change _ - _ + _ - F u = vh₁ u - F u
    rw [sub_add_cancel]
  have nres : eLpNorm (fun u => withLast (vh₁ u - F u) 0) 2 (gaussianReal 0 1)
      = eLpNorm (fun u => vh₁ u - F u) 2 (gaussianReal 0 1) := by
    have n : ∀ y : EuclideanSpace ℝ ι, ‖withLast y 0‖ = ‖y‖ := fun y => by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_parts_sq, firstPart_withLast, lastPart_withLast, zero_pow two_ne_zero, add_zero]
    refine eLpNorm_congr_norm_ae ?_ ?_ (.of_forall fun u => n _)
    · exact (continuous_withLast.comp_aestronglyMeasurable (mr.prodMk aestronglyMeasurable_const) :)
    · exact mr
  have main : eLpNorm (fun u => vh₁ u - F u) 2 (gaussianReal 0 1)
      ≤ ENNReal.ofReal ((3 + B ^ 2) * |M| * l ^ (1.95 : ℝ))
        + ENNReal.ofReal (t⁻¹ * c ^ 2 * Real.exp (-4 * T)) := by
    have e : (fun u => vh₁ u - F u) = (fun u => vh₁ u - profileRate θ₀ B t w N a α T τ u)
        + (opA b t c d h + t⁻¹ • mehler c g) := funext split
    have nh : eLpNorm h 2 (gaussianReal 0 1) = eLpNorm (fun u => vh u - pr u) 2 (gaussianReal 0 1) :=
      eLpNorm_sub_comm _ _ _ _
    set A1 := eLpNorm (fun u => vh u - pr u) 2 (gaussianReal 0 1) with hA1
    set A2 := eLpNorm (fun u => vh₁ u - profileRate θ₀ B t w N a α T τ u) 2 (gaussianReal 0 1) with hA2
    have sum : A1 + A2 ≤ ENNReal.ofReal (|M| * l ^ (1.95 : ℝ)) :=
      close.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg l0.le _)))
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans ?_
    refine (add_le_add le_rfl ((eLpNorm_add_le one_le_two).trans (add_le_add opAh Mg))).trans ?_
    rw [nh, ← add_assoc]
    refine add_le_add ?_ le_rfl
    have k1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 + B ^ 2) := by
      rw [ENNReal.one_le_ofReal]
      linarith [sq_nonneg B]
    have k2 : ENNReal.ofReal (2 + B ^ 2) ≤ ENNReal.ofReal (3 + B ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)
    have h1 : A2 + ENNReal.ofReal (2 + B ^ 2) * A1 ≤ ENNReal.ofReal (3 + B ^ 2) * (A1 + A2) := by
      rw [mul_add, add_comm (ENNReal.ofReal (3 + B ^ 2) * A1)]
      exact add_le_add (le_mul_of_one_le_left (zero_le) k1) (mul_le_mul_left k2 _)
    refine h1.trans ((mul_le_mul_right sum _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [res]
  refine (eLpNorm_sub_le one_le_two).trans ?_
  rw [nres]
  refine (add_le_add main eE).trans ?_
  have n1 : 0 ≤ (3 + B ^ 2) * |M| * l ^ (1.95 : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (Real.rpow_nonneg l0.le _)
  have n2 : 0 ≤ t⁻¹ * c ^ 2 * Real.exp (-4 * T) :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 t0.le) (sq_nonneg _)) (Real.exp_pos _).le
  have n3 : 0 ≤ |C₀| * (δ ^ (3 / 2 : ℝ) + δ * Mm) :=
    mul_nonneg (abs_nonneg _) (add_nonneg (Real.rpow_nonneg δ0 _) (mul_nonneg δ0 Mm0))
  rw [← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_add (add_nonneg n1 n2) n3]
  refine ENNReal.ofReal_le_ofReal ?_
  have e32 : δ ^ (3 / 2 : ℝ) ≤ 4 * l ^ (1.425 : ℝ) := by
    rw [hδ, Real.mul_rpow zero_le_two (Real.rpow_nonneg l0.le _), ← Real.rpow_mul l0.le,
      show (0.95 : ℝ) * (3 / 2) = 1.425 by norm_num]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg l0.le _)
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (show (3 / 2 : ℝ) ≤ 2 by norm_num)).trans_eq ?_
    norm_num
  have eMm : δ * Mm ≤ 4 * (l ^ (0.95 : ℝ) * Mm) := by
    have h := mul_nonneg (Real.rpow_nonneg l0.le (0.95 : ℝ)) Mm0
    rw [hδ]
    linear_combination 2 * h
  have E' := mul_le_mul_of_nonneg_left (add_le_add e32 eMm) (abs_nonneg C₀)
  set a1 := l ^ (1.95 : ℝ)
  set a2 := t⁻¹ * c ^ 2 * Real.exp (-4 * T) with ha2
  set a3 := l ^ (1.425 : ℝ)
  set a4 := l ^ (0.95 : ℝ) * Mm
  have p1 : 0 ≤ a1 := Real.rpow_nonneg l0.le _
  have p3 : 0 ≤ a3 := Real.rpow_nonneg l0.le _
  have p4 : 0 ≤ a4 := mul_nonneg (Real.rpow_nonneg l0.le _) Mm0
  have q1 : 0 ≤ (1 + 4 * |C₀|) * a1 := mul_nonneg (by positivity) p1
  have q2 : 0 ≤ ((3 + B ^ 2) * |M| + 4 * |C₀|) * a2 :=
    mul_nonneg (add_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (by positivity)) n2
  have q3 : 0 ≤ ((3 + B ^ 2) * |M| + 1) * (a3 + a4) :=
    mul_nonneg (add_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) zero_le_one) (add_nonneg p3 p4)
  linear_combination E' + q1 + q2 + q3

end SGF.StartText
