module

public import SinkhornGradientFlow.Independent.ArrayDensity
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.DualPair

/-! # Lemma `ng:lem:code-array` (line 15969), step 7: the dual pairs

With `e^{-t f} = 1 / G_t`, `f` is a potential of the self pair of the array, and, when
`A_t` vanishes at the sites, also of the pair formed by the array and the block target. -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TauCeti Finset
open scoped ContDiff RealInnerProductSpace ENNReal

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- `Σ_i a_i δ_{x_i}` -/
def atomic (x : Fin n → EuclideanSpace ℝ ι) (a : Fin n → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i)

variable {x : Fin n → EuclideanSpace ℝ ι} {a : Fin n → ℝ} {s : ℝ → Fin n → ℝ} {τs t : ℝ}

lemma lintegral_atomic {f : EuclideanSpace ℝ ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(atomic x a) = ∑ i, ENNReal.ofReal (a i) * f (x i) := by
  rw [atomic, lintegral_finsetSum_measure]
  exact sum_congr rfl fun i _ => by rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]

lemma integral_atomic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ha : ∀ i, 0 ≤ a i) (f : EuclideanSpace ℝ ι → F) :
    ∫ y, f y ∂(atomic x a) = ∑ i, a i • f (x i) := by
  rw [atomic, integral_finsetSum_measure fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  exact sum_congr rfl fun i _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha i)]

lemma ae_atomic {P : EuclideanSpace ℝ ι → Prop} (h : ∀ i, P (x i)) : ∀ᵐ y ∂(atomic x a), P y := by
  have r : ∀ᵐ y ∂(atomic x a), y ∈ range x := by
    have m : MeasurableSet (range x)ᶜ := (finite_range x).measurableSet.compl
    rw [ae_iff, show {y | y ∉ range x} = (range x)ᶜ from rfl, atomic, Measure.finsetSum_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ m, indicator_of_notMem (by simp), smul_zero]
  filter_upwards [r] with y ⟨i, hi⟩
  exact hi ▸ h i

/-- a density with both conditional integrals equal to one is a coupling -/
lemma isCoupling_withDensity {E : Type*} [MeasurableSpace E] {μ ν : Measure E} [SFinite μ] [SFinite ν]
    {k : E × E → ℝ≥0∞} (hk : Measurable k) (h1 : ∀ᵐ y ∂μ, ∫⁻ z, k (y, z) ∂ν = 1)
    (h2 : ∀ᵐ z ∂ν, ∫⁻ y, k (y, z) ∂μ = 1) : IsCoupling ((μ.prod ν).withDensity k) μ ν := by
  refine ⟨Measure.ext fun A hA => ?_, Measure.ext fun A hA => ?_⟩
  · rw [Measure.fst_apply hA, withDensity_apply _ (measurable_fst hA), ← prod_univ,
      setLIntegral_prod _ hk.aemeasurable, Measure.restrict_univ,
      setLIntegral_congr_fun_ae hA (h1.mono fun y h _ => h), setLIntegral_one]
  · rw [Measure.snd_apply hA, withDensity_apply _ (measurable_snd hA), ← univ_prod,
      setLIntegral_prod_symm _ hk.aemeasurable, Measure.restrict_univ,
      setLIntegral_congr_fun_ae hA (h2.mono fun z h _ => h), setLIntegral_one]

/-- the potential with `e^{-t f} = 1 / G_t` -/
def pot (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (t : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  t⁻¹ * Real.log (Gs s x t y)

lemma contDiff_Gs (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (t : ℝ) :
    ContDiff ℝ ω (Gs s x t) := by
  unfold Gs
  exact ContDiff.sum fun j _ => contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)))

lemma measurable_pot : Measurable (pot s x t) :=
  (Real.measurable_log.comp (contDiff_Gs s x t).continuous.measurable).const_mul _

lemma exp_row (S : Scal s τs) (ht : t ∈ Ioo (-τs) τs) (t0 : t ≠ 0) (y z : EuclideanSpace ℝ ι) :
    Real.exp ((⟪y, z⟫ - pot s x t z) / t⁻¹) = ker s x (t, y) z := by
  have G0 := S.Gs_pos ht z (x := x)
  have : (⟪y, z⟫ - pot s x t z) / t⁻¹ = t * ⟪y, z⟫ - Real.log (Gs s x t z) := by
    rw [pot]; field_simp
  rw [this, Real.exp_sub, Real.exp_log G0, ker, div_eq_mul_inv]

lemma exp_dens (S : Scal s τs) (ht : t ∈ Ioo (-τs) τs) (t0 : t ≠ 0) (y z : EuclideanSpace ℝ ι) :
    Real.exp ((⟪y, z⟫ - pot s x t y - pot s x t z) / t⁻¹) = (Gs s x t y)⁻¹ * ker s x (t, y) z := by
  have G0 := S.Gs_pos ht y (x := x)
  have : (⟪y, z⟫ - pot s x t y - pot s x t z) / t⁻¹
      = (⟪y, z⟫ - pot s x t z) / t⁻¹ - Real.log (Gs s x t y) := by
    rw [pot]; field_simp; ring
  rw [this, Real.exp_sub, Real.exp_log G0, exp_row S ht t0, div_eq_inv_mul]

lemma sum_a_ker (S : Scal s τs) (ht : t ∈ Ioo (-τs) τs) (eq : ∀ i, s t i * Gs s x t (x i) = a i)
    (y : EuclideanSpace ℝ ι) : ∑ i, a i * ker s x (t, y) (x i) = Gs s x t y := by
  rw [Gs]
  refine sum_congr rfl fun i _ => ?_
  have G0 := (S.Gs_pos ht (x i) (x := x)).ne'
  rw [ker, ← eq i]
  field_simp

variable {q p : PTwo (EuclideanSpace ℝ ι)} {ε : Coeff} {h : EuclideanSpace ℝ ι → ℝ}

lemma integrable_ker_mul (S : Scal s τs) (ht : t ∈ Ioo (-τs) τs) (y : EuclideanSpace ℝ ι)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : ExpLe g) :
    Integrable (fun z => ker s x (t, y) z * g z) (stdGaussian (EuclideanSpace ℝ ι)) :=
  ((expLe_ker (x := x) S (p := (t, y)) ⟨ht, mem_univ _⟩).mul hg).integrable

lemma Fh_pos (S : Scal s τs) (ht : t ∈ Ioo (-τs) τs) (hm : Measurable h) (small : ∀ y, |h y| ≤ 1 / 2)
    (y : EuclideanSpace ℝ ι) : 0 < Fh s x (fun z => 1 + h z) (t, y) := by
  have pos : ∀ z, 0 < 1 + h z := fun z => by have := (abs_le.1 (small z)).1; linarith
  have e : ExpLe fun z => 1 + h z := by
    refine .of_bounded (measurable_const.add hm) (H := 3 / 2) fun z => ?_
    rw [abs_of_pos (pos z)]
    have := (abs_le.1 (small z)).2; linarith
  have i := integrable_ker_mul (x := x) S ht y e
  have kp : ∀ z, 0 < ker s x (t, y) z := fun z =>
    mul_pos (Real.exp_pos _) (inv_pos.2 (S.Gs_pos ht z))
  refine (integral_pos_iff_support_of_nonneg (fun z => (mul_pos (kp z) (pos z)).le) i).2 ?_
  have : Function.support (fun z => ker s x (t, y) z * (1 + h z)) = univ :=
    Set.eq_univ_of_forall fun z => (mul_pos (kp z) (pos z)).ne'
  rw [this]
  simp

/-- the self pair of the array -/
theorem dual_self (S : Scal s τs) (ht : t ∈ Ioo (-τs) τs) (t0 : t ≠ 0)
    (eq : ∀ i, s t i * Gs s x t (x i) = a i) (ha : ∀ i, 0 ≤ a i) (hq : q.meas = atomic x a)
    (hε : ε.1 = t⁻¹) : IsDualPair ε q q (pot s x t) (pot s x t) := by
  have m := measurable_pot (s := s) (x := x) (t := t)
  refine ⟨m, m, ?_⟩
  have km : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - pot s x t z.1 - pot s x t z.2) / ε.1)) := by fun_prop
  have row : ∀ y : EuclideanSpace ℝ ι,
      ∫⁻ z, ENNReal.ofReal (Real.exp ((⟪y, z⟫ - pot s x t y - pot s x t z) / ε.1)) ∂(q.meas) = 1 := by
    intro y
    have G0 := S.Gs_pos ht y (x := x)
    have kp : ∀ z, 0 ≤ ker s x (t, y) z := fun z =>
      (mul_pos (Real.exp_pos _) (inv_pos.2 (S.Gs_pos ht z))).le
    rw [hq, lintegral_atomic (by fun_prop)]
    have : ∀ i, ENNReal.ofReal (a i) * ENNReal.ofReal (Real.exp ((⟪y, x i⟫ - pot s x t y - pot s x t (x i)) / ε.1))
        = ENNReal.ofReal ((Gs s x t y)⁻¹ * (a i * ker s x (t, y) (x i))) := fun i => by
      rw [← ENNReal.ofReal_mul (ha i), hε, exp_dens S ht t0]; congr 1; ring
    rw [sum_congr rfl fun i _ => this i, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (inv_nonneg.2 G0.le) (mul_nonneg (ha i) (kp _)), ← mul_sum, sum_a_ker S ht eq,
      inv_mul_cancel₀ G0.ne', ENNReal.ofReal_one]
  refine isCoupling_withDensity km (.of_forall row) (.of_forall fun z => ?_)
  rw [← row z]
  refine lintegral_congr fun y => ?_
  dsimp only
  rw [real_inner_comm z y, sub_right_comm]

/-- the pair formed by the array and a block target with `F = G` at the sites -/
theorem dual_cross (S : Scal s τs) (ht : t ∈ Ioo (-τs) τs) (t0 : t ≠ 0)
    (eq : ∀ i, s t i * Gs s x t (x i) = a i) (ha : ∀ i, 0 ≤ a i) (hq : q.meas = atomic x a)
    (hε : ε.1 = t⁻¹) (hm : Measurable h) (small : ∀ y, |h y| ≤ 1 / 2) (hp : p.meas = tilt h)
    (sites : ∀ i, Fh s x (fun z => 1 + h z) (t, x i) = Gs s x t (x i)) :
    IsDualPair ε q p (pot s x t) (pot s x t) := by
  have m := measurable_pot (s := s) (x := x) (t := t)
  refine ⟨m, m, ?_⟩
  have km : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - pot s x t z.1 - pot s x t z.2) / ε.1)) := by fun_prop
  have pos : ∀ z, 0 ≤ 1 + h z := fun z => by have := (abs_le.1 (small z)).1; linarith
  have e : ExpLe fun z => 1 + h z := by
    refine .of_bounded (measurable_const.add hm) (H := 3 / 2) fun z => ?_
    rw [abs_of_nonneg (pos z)]
    have := (abs_le.1 (small z)).2; linarith
  refine isCoupling_withDensity km ?_ (.of_forall fun z => ?_)
  · rw [hq]
    refine ae_atomic fun i => ?_
    have G0 := S.Gs_pos ht (x i) (x := x)
    have kp : ∀ z, 0 ≤ ker s x (t, x i) z := fun z =>
      (mul_pos (Real.exp_pos _) (inv_pos.2 (S.Gs_pos ht z))).le
    have int := (integrable_ker_mul (x := x) S ht (x i) e).const_mul (Gs s x t (x i))⁻¹
    have m1 : Measurable fun z => ENNReal.ofReal (1 + h z) := (measurable_const.add hm).ennreal_ofReal
    have m2 : Measurable fun z => ENNReal.ofReal (Real.exp ((⟪x i, z⟫ - pot s x t (x i) - pot s x t z) / ε.1)) := by
      fun_prop
    rw [hp, tilt, lintegral_withDensity_eq_lintegral_mul _ m1 m2]
    have : ∀ z, ((fun z => ENNReal.ofReal (1 + h z)) * fun z =>
          ENNReal.ofReal (Real.exp ((⟪x i, z⟫ - pot s x t (x i) - pot s x t z) / ε.1))) z
        = ENNReal.ofReal ((Gs s x t (x i))⁻¹ * (ker s x (t, x i) z * (1 + h z))) := fun z => by
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (pos z), hε, exp_dens S ht t0]; congr 1; ring
    rw [lintegral_congr this, ← ofReal_integral_eq_lintegral_ofReal int
      (.of_forall fun z => mul_nonneg (inv_nonneg.2 G0.le) (mul_nonneg (kp z) (pos z))),
      integral_const_mul]
    change ENNReal.ofReal ((Gs s x t (x i))⁻¹ * Fh s x (fun z => 1 + h z) (t, x i)) = 1
    rw [sites, inv_mul_cancel₀ G0.ne', ENNReal.ofReal_one]
  · have G0 := S.Gs_pos ht z (x := x)
    have kp : ∀ y, 0 ≤ ker s x (t, z) y := fun y =>
      (mul_pos (Real.exp_pos _) (inv_pos.2 (S.Gs_pos ht y))).le
    rw [hq, lintegral_atomic (by fun_prop)]
    have : ∀ i, ENNReal.ofReal (a i) * ENNReal.ofReal (Real.exp ((⟪x i, z⟫ - pot s x t (x i) - pot s x t z) / ε.1))
        = ENNReal.ofReal ((Gs s x t z)⁻¹ * (a i * ker s x (t, z) (x i))) := fun i => by
      rw [← ENNReal.ofReal_mul (ha i), hε, real_inner_comm z (x i), sub_right_comm, exp_dens S ht t0]
      congr 1; ring
    rw [sum_congr rfl fun i _ => this i, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (inv_nonneg.2 G0.le) (mul_nonneg (ha i) (kp _)), ← mul_sum, sum_a_ker S ht eq,
      inv_mul_cancel₀ G0.ne', ENNReal.ofReal_one]

lemma fderiv_Gs (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (t : ℝ) (y u : EuclideanSpace ℝ ι) :
    fderiv ℝ (Gs s x t) y u = t * ∑ j, s t j * Real.exp (t * ⟪y, x j⟫) * ⟪u, x j⟫ := by
  have d : ∀ j, HasFDerivAt (fun y => s t j * Real.exp (t * ⟪y, x j⟫))
      (s t j • (Real.exp (t * ⟪y, x j⟫) • t • (innerSL ℝ (x j) : EuclideanSpace ℝ ι →L[ℝ] ℝ))) y := by
    intro j
    have a : HasFDerivAt (fun y => ⟪y, x j⟫) (innerSL ℝ (x j) : EuclideanSpace ℝ ι →L[ℝ] ℝ) y := by
      have : (fun y : EuclideanSpace ℝ ι => ⟪y, x j⟫) = fun y => innerSL ℝ (x j) y := by
        funext y; rw [innerSL_apply_apply, real_inner_comm]
      rw [this]; exact (innerSL ℝ (x j)).hasFDerivAt
    exact ((a.const_mul t).exp).const_mul (s t j)
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => d j
  rw [show Gs s x t = fun y => ∑ j, s t j * Real.exp (t * ⟪y, x j⟫) from rfl, h.fderiv, sum_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm u]
  ring

lemma fderiv_fderiv_Gs (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (t : ℝ)
    (y u w : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (Gs s x t)) y w u
      = t ^ 2 * ∑ j, s t j * Real.exp (t * ⟪y, x j⟫) * (⟪u, x j⟫ * ⟪w, x j⟫) := by
  have sm : ContDiff ℝ ∞ (Gs s x t) := (contDiff_Gs s x t).of_le le_top
  have d : DifferentiableAt ℝ (fderiv ℝ (Gs s x t)) y :=
    ((sm.fderiv_right (m := ∞) (by norm_num)).differentiable (by simp)) y
  have e1 : fderiv ℝ (fun z => fderiv ℝ (Gs s x t) z u) y w = fderiv ℝ (fderiv ℝ (Gs s x t)) y w u := by
    rw [fderiv_clm_apply d (differentiableAt_const u)]
    simp
  have e2 : (fun z => fderiv ℝ (Gs s x t) z u)
      = fun z => t * Gs (fun r j => s r j * ⟪u, x j⟫) x t z := by
    funext z
    rw [fderiv_Gs, Gs]
    exact congrArg _ (sum_congr rfl fun j _ => by ring)
  have dg : DifferentiableAt ℝ (Gs (fun r j => s r j * ⟪u, x j⟫) x t) y :=
    ((contDiff_Gs _ x t).of_le (le_top : (1 : WithTop ℕ∞) ≤ ω)).differentiable one_ne_zero y
  rw [← e1, e2, fderiv_const_mul dg, smul_apply, fderiv_Gs, smul_eq_mul, pow_two, mul_assoc]
  exact congrArg _ (congrArg _ (sum_congr rfl fun j _ => by ring))

end SGF.CodeArr
