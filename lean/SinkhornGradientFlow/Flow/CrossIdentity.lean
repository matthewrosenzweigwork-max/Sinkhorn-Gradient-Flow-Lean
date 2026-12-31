module
public import SinkhornGradientFlow.Flow.MidFisher
public import SinkhornGradientFlow.Nested.TargetScore

/-! # (sh:cross) and its consequence at a stationary measure, l. 9533–9580: the cross plan against a log-concave target

With `b(y) = (E[X | Y = y] - y)/ε` for the plan `(X, Y)` of `(q, p)` and `p ∝ e^{-U}`:
`E|X - Y|² = d ε + ε² (∫ |b + ∇U/2|² dp - I(p)/4)`. At a stationary measure of larger variance than `p`, together with the identity for the self
plan, `I(r_s) + 4 ∫ |b + ∇U/2|² dp ≤ I(p)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p s : PTwo (E d)} {U f : E d → ℝ} {m L : ℝ}

/-- `b(y) = (E[X | Y = y] - y)/ε` -/
def crossDrift (ε : Coeff) (q p : PTwo (E d)) (y : E d) : E d := ε.1⁻¹ • (condMean ε p q y - y)

/-- the Fisher information `∫ |∇U|² dp` of `p ∝ e^{-U}` -/
def fisherInfo (U : E d → ℝ) (p : PTwo (E d)) : ℝ := ∫ y, ‖∇ U y‖ ^ 2 ∂p.meas

theorem memLp_crossDrift (ε : Coeff) (q p : PTwo (E d)) : MemLp (crossDrift ε q p) 2 p.meas :=
  ((memLp_condMean ε p q).sub p.memLp_id).const_smul ε.1⁻¹

theorem integral_norm_sq_coord {F : E d → E d} {P : Measure (E d)} (hF : MemLp F 2 P) : ∫ y, ‖F y‖ ^ 2 ∂P = ∑ i, ∫ y, F y i ^ 2 ∂P := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  refine integral_finsetSum _ fun i _ => ?_
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ).comp_memLp' hF).integrable_sq

theorem integral_inner_coord {F G : E d → E d} {P : Measure (E d)} (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
    ∫ y, ⟪F y, G y⟫ ∂P = ∑ i, ∫ y, F y i * G y i ∂P := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => by simp only [mul_comm]
  · intro i _
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ).comp_memLp' hG).integrable_mul ((EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ).comp_memLp' hF)

/-- **(sh:cross)** -/
theorem cross_square (ε : Coeff) (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (q : PTwo (E d)) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂optimalPlan ε q p =
      d * ε.1 + ε.1 ^ 2 * (∫ y, ‖crossDrift ε q p y + (2⁻¹ : ℝ) • ∇ U y‖ ^ 2 ∂p.meas - fisherInfo U p / 4) := by
  have hε := ε.2
  set g := condMean ε p q
  have mg : MemLp g 2 p.meas := memLp_condMean ε p q
  have mU : MemLp (∇ U) 2 p.meas := memLp_gradient_potential hm hmL hU h1 h2 p
  have my : MemLp (fun y : E d => y) 2 p.meas := p.memLp_id
  have hgi := gibp_target (β := fun _ => 1) ε hm hmL hU h1 h2 hp q
  -- `∫ |x|² dq - ∫ |g|² dp = ε ∫ ⟨g, ∇U⟩ dp` and `∫ ⟨y, ∇U⟩ dp = d`
  have a1 : ∫ x, ‖x‖ ^ 2 ∂q.meas - ∫ y, ‖g y‖ ^ 2 ∂p.meas = ε.1 * ∫ y, ⟪g y, ∇ U y⟫ ∂p.meas := by
    rw [integral_norm_sq_coord q.memLp_id, integral_norm_sq_coord mg, integral_inner_coord mg mU, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hgi i).1
  have a2 : ∫ y, ⟪y, ∇ U y⟫ ∂p.meas = d := by
    rw [integral_inner_coord my mU, Finset.sum_congr rfl fun i _ => (hgi i).2.2.2]; simp
  -- `E⟨X, Y⟩ = ∫ ⟨g, y⟩ dp`
  have a3 : ∫ z, ⟪z.1, z.2⟫ ∂optimalPlan ε q p = ∫ y, ⟪g y, y⟫ ∂p.meas := by
    have h3 := integral_inner_optimalPlan ε p q
    rw [← map_swap_optimalPlan ε q p, integral_map measurable_swap.aemeasurable (by fun_prop)] at h3
    simp only [Prod.fst_swap, Prod.snd_swap] at h3
    rw [show ∫ z : E d × E d, ⟪z.1, z.2⟫ ∂optimalPlan ε q p = ∫ z : E d × E d, ⟪z.2, z.1⟫ ∂optimalPlan ε q p from
      integral_congr_ae (ae_of_all _ fun z => real_inner_comm _ _), h3]
    exact integral_congr_ae (ae_of_all _ fun y => real_inner_comm _ _)
  have e (y : E d) : ε.1 ^ 2 * ‖crossDrift ε q p y + (2⁻¹ : ℝ) • ∇ U y‖ ^ 2 = ‖g y‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪g y, y⟫ + ε.1 * ⟪g y, ∇ U y⟫ -
      ε.1 * ⟪y, ∇ U y⟫ + ε.1 ^ 2 / 4 * ‖∇ U y‖ ^ 2 := by
    have : ε.1 • (crossDrift ε q p y + (2⁻¹ : ℝ) • ∇ U y) = (g y - y) + (ε.1 / 2) • ∇ U y := by
      rw [crossDrift, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]; rfl
    calc _ = ‖ε.1 • (crossDrift ε q p y + (2⁻¹ : ℝ) • ∇ U y)‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_of_nonneg hε.le]
      _ = _ := by
        rw [this, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, inner_sub_left, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have i1 := mg.integrable_norm_pow two_ne_zero
  have i2 := my.integrable_norm_pow two_ne_zero
  have i3 := integrable_inner_of_memLp_two mg my
  have i4 := integrable_inner_of_memLp_two mg mU
  have i5 := integrable_inner_of_memLp_two my mU
  have i6 := mU.integrable_norm_pow two_ne_zero
  have a4 : ε.1 ^ 2 * ∫ y, ‖crossDrift ε q p y + (2⁻¹ : ℝ) • ∇ U y‖ ^ 2 ∂p.meas = ∫ y, ‖g y‖ ^ 2 ∂p.meas + ∫ y, ‖y‖ ^ 2 ∂p.meas -
      2 * ∫ y, ⟪g y, y⟫ ∂p.meas + ε.1 * ∫ y, ⟪g y, ∇ U y⟫ ∂p.meas - ε.1 * ∫ y, ⟪y, ∇ U y⟫ ∂p.meas + ε.1 ^ 2 / 4 * ∫ y, ‖∇ U y‖ ^ 2 ∂p.meas := by
    rw [← integral_const_mul]
    simp only [e]
    have j1 : Integrable (fun y => ‖g y‖ ^ 2 + ‖y‖ ^ 2) p.meas := i1.add i2
    have j2 : Integrable (fun y => ‖g y‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪g y, y⟫) p.meas := j1.sub (i3.const_mul 2)
    have j3 : Integrable (fun y => ‖g y‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪g y, y⟫ + ε.1 * ⟪g y, ∇ U y⟫) p.meas := j2.add (i4.const_mul ε.1)
    have j4 : Integrable (fun y => ‖g y‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪g y, y⟫ + ε.1 * ⟪g y, ∇ U y⟫ - ε.1 * ⟪y, ∇ U y⟫) p.meas := j3.sub (i5.const_mul ε.1)
    rw [integral_add j4 (i6.const_mul _), integral_sub j3 (i5.const_mul _), integral_add j2 (i4.const_mul _), integral_sub j1 (i3.const_mul _),
      integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [integral_norm_sub_sq_plan (isCoupling_optimalPlan ε q p), a3, mul_sub, a4, fisherInfo, a2]
  linear_combination a1

/-- `I(r_s) + 4 |b - ξ/2|² ≤ I(p)`, `ξ = -∇U` -/
theorem IsStationary.fisher_add_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hs : s ∈ stationaryAbove ε p) (hf : IsDualPair ε s s f f) :
    ∫ z, ‖∇ (midLog ε s f) z‖ ^ 2 ∂(midLaw ε s).meas + 4 * ∫ y, ‖crossDrift ε s p y + (2⁻¹ : ℝ) • ∇ U y‖ ^ 2 ∂p.meas ≤ fisherInfo U p := by
  have hε := ε.2
  have e1 := hs.1.integral_norm_sub_sq hm ⟨U, hU, h1, hp⟩
  have e2 := cross_square ε hm hmL hU h1 h2 hp s
  have e3 := hf.fisher_mid.2
  have e4 := hs.2
  rw [finrank_euclideanSpace_fin] at e3
  set A := ∫ z, ‖z.1 - z.2‖ ^ 2 ∂optimalPlan ε s s
  set B := ∫ y, ‖crossDrift ε s p y + (2⁻¹ : ℝ) • ∇ U y‖ ^ 2 ∂p.meas
  rw [e2] at e1
  rw [e3]
  have e5 : d * ε.1 - A + ε.1 ^ 2 * (B - fisherInfo U p / 4) ≤ 0 := by linarith
  have e6 : 4 / ε.1 ^ 2 * (d * ε.1 - A) + 4 * B - fisherInfo U p = 4 / ε.1 ^ 2 * (d * ε.1 - A + ε.1 ^ 2 * (B - fisherInfo U p / 4)) := by
    field_simp; ring
  have e7 : 4 / ε.1 ^ 2 * (d * ε.1 - A + ε.1 ^ 2 * (B - fisherInfo U p / 4)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) e5
  linarith

theorem fisherInfo_nonneg (U : E d → ℝ) (p : PTwo (E d)) : 0 ≤ fisherInfo U p := integral_nonneg fun _ => sq_nonneg _

/-- `I(r_s) ≤ I(p)` and `|ξ - b|² ≤ I(p)` -/
theorem IsStationary.fisher_mid_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hs : s ∈ stationaryAbove ε p) (hf : IsDualPair ε s s f f) :
    ∫ z, ‖∇ (midLog ε s f) z‖ ^ 2 ∂(midLaw ε s).meas ≤ fisherInfo U p ∧
    ∫ y, ‖crossDrift ε s p y + ∇ U y‖ ^ 2 ∂p.meas ≤ fisherInfo U p := by
  have h := IsStationary.fisher_add_le hm hmL hU h1 h2 hp hs hf
  have mU : MemLp (∇ U) 2 p.meas := memLp_gradient_potential hm hmL hU h1 h2 p
  have mb := memLp_crossDrift ε s p
  have i1 : Integrable (fun y => ‖crossDrift ε s p y + (2⁻¹ : ℝ) • ∇ U y‖ ^ 2) p.meas :=
    (mb.add (mU.const_smul (2⁻¹ : ℝ))).integrable_norm_pow two_ne_zero
  have i2 := mU.integrable_norm_pow two_ne_zero
  have i3 := (mb.add mU).integrable_norm_pow two_ne_zero
  have n1 : 0 ≤ ∫ z, ‖∇ (midLog ε s f) z‖ ^ 2 ∂(midLaw ε s).meas := integral_nonneg fun _ => sq_nonneg _
  have n2 : 0 ≤ ∫ y, ‖crossDrift ε s p y + (2⁻¹ : ℝ) • ∇ U y‖ ^ 2 ∂p.meas := integral_nonneg fun _ => sq_nonneg _
  refine ⟨by linarith, ?_⟩
  have h3 : ∫ y, ‖crossDrift ε s p y + ∇ U y‖ ^ 2 ∂p.meas ≤
      ∫ y, (2 * ‖crossDrift ε s p y + (2⁻¹ : ℝ) • ∇ U y‖ ^ 2 + 2⁻¹ * ‖∇ U y‖ ^ 2) ∂p.meas := by
    refine integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2⁻¹)) fun y => ?_
    have e1 : crossDrift ε s p y + ∇ U y = (crossDrift ε s p y + (2⁻¹ : ℝ) • ∇ U y) + (2⁻¹ : ℝ) • ∇ U y := by module
    have e2 : ‖(2⁻¹ : ℝ) • ∇ U y‖ = 2⁻¹ * ‖∇ U y‖ := by rw [norm_smul]; norm_num
    simp only
    rw [e1]
    set u := crossDrift ε s p y + (2⁻¹ : ℝ) • ∇ U y
    have e3 := norm_add_le u ((2⁻¹ : ℝ) • ∇ U y)
    rw [e2] at e3
    nlinarith [norm_nonneg (u + (2⁻¹ : ℝ) • ∇ U y), sq_nonneg (‖u‖ - 2⁻¹ * ‖∇ U y‖), norm_nonneg u, norm_nonneg (∇ U y)]
  rw [integral_add (i1.const_mul 2) (i2.const_mul 2⁻¹), integral_const_mul, integral_const_mul] at h3
  rw [fisherInfo] at h ⊢
  linarith

theorem mem_stationaryAbove_self (ε : Coeff) (p : PTwo (E d)) : p ∈ stationaryAbove ε p :=
  ⟨fun _ _ => sub_self _, le_rfl⟩

end SGF
