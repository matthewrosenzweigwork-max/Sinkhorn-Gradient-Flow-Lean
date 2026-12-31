module
public import SinkhornGradientFlow.Flow.ProductFlow
public import SinkhornGradientFlow.Flow.Wellposed

/-! # Product targets with separable potentials, and the factors of a flow

N111 (manuscript lines 4834–4856): for a product target with strongly convex factors the flow from a product law is the
product of the flows on the line. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {m : ℝ}

theorem pi_tilted (μ : Fin d → Measure ℝ) [∀ i, SigmaFinite (μ i)] (f : Fin d → ℝ → ℝ) :
    Measure.pi (fun i => (μ i).tilted (f i)) = (Measure.pi μ).tilted fun x => ∑ i, f i (x i) := by
  rw [pi_tilted_eq_withDensity, Measure.tilted]
  congr 1; funext y
  simp only [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i y => Real.exp (f i y)), ← Finset.prod_div_distrib,
    ENNReal.ofReal_prod_of_nonneg fun i _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)]

/-- a product of laws with potentials has the sum of the potentials -/
theorem hasPotential_piLaw {s : Fin d → PTwo ℝ} {U : Fin d → ℝ → ℝ} (hU : ∀ i, Measurable (U i))
    (hs : ∀ i, HasPotential (s i) (U i)) : HasPotential (piLaw s) fun x => ∑ i, U i (x i) := by
  have hs' (i : Fin d) : (s i).meas = volume.tilted fun x => -U i x := hs i
  have hg : Measurable fun x : E d => -∑ i, U i (x i) := by fun_prop
  show (piLaw s).meas = volume.tilted fun x : E d => -∑ i, U i (x i)
  rw [piLaw_meas]
  simp only [hs']
  rw [pi_tilted, ← (PiLp.volume_preserving_toLp (Fin d)).map_eq, ← Measure.map_tilted _ measurable_toLp_pi hg]
  congr 2; funext x
  simp

theorem hessian_separable {U : Fin d → ℝ → ℝ} (hU : ∀ i, ContDiff ℝ 2 (U i)) (x v : E d) :
    iteratedFDeriv ℝ 2 (fun x : E d => ∑ i, U i (x i)) x ![v, v] = ∑ i, iteratedDeriv 2 (U i) (x i) * v i ^ 2 := by
  have h1 (i : Fin d) : ContDiff ℝ 2 fun x : E d => U i (x i) := (hU i).comp (EuclideanSpace.proj i : E d →L[ℝ] ℝ).contDiff
  have h0 := congrFun (iteratedFDeriv_sum (𝕜 := ℝ) (u := Finset.univ) (i := 2) fun i _ => h1 i) x
  rw [h0, Finset.sum_apply, ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := (EuclideanSpace.proj i : E d →L[ℝ] ℝ).iteratedFDeriv_comp_right (hU i) x (i := 2) le_rfl
  have h3 := congrArg (fun F => F ![v, v]) h2
  refine h3.trans ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    Fin.prod_univ_two, smul_eq_mul]
  simp; ring

theorem isStronglyLogConcave_piLaw {s : Fin d → PTwo ℝ} {U : Fin d → ℝ → ℝ} (hU : ∀ i, ContDiff ℝ 2 (U i))
    (hm : ∀ i x, m ≤ iteratedDeriv 2 (U i) x) (hs : ∀ i, HasPotential (s i) (U i)) :
    IsStronglyLogConcave m (piLaw s) := by
  refine ⟨fun x => ∑ i, U i (x i), ?_, fun x v => ?_, hasPotential_piLaw (fun i => (hU i).continuous.measurable) hs⟩
  · exact ContDiff.sum fun i _ => (hU i).comp (EuclideanSpace.proj i : E d →L[ℝ] ℝ).contDiff
  · rw [hessian_separable hU, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i _) (sq_nonneg _)

theorem isStronglyLogConcave_line {s : PTwo ℝ} {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (hm : ∀ x, m ≤ iteratedDeriv 2 U x)
    (hs : HasPotential s U) : IsStronglyLogConcave m s := by
  refine ⟨U, hU, fun x v => ?_, hs⟩
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_two, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have := mul_le_mul_of_nonneg_right (hm x) (sq_nonneg v)
  simp; linarith

/-- **the factors of the flow**: with a separable strongly convex target, the flow from a product law is the product of
the flows on the line -/
theorem IsFlow.eq_piLaw {r s : Fin d → PTwo ℝ} {U : Fin d → ℝ → ℝ} (hm : 0 < m) (hU : ∀ i, ContDiff ℝ 2 (U i))
    (hmU : ∀ i x, m ≤ iteratedDeriv 2 (U i) x) (hs : ∀ i, HasPotential (s i) (U i)) {q : ℝ → PTwo (E d)}
    (hq : IsFlow (fun _ => ε) (SGF.piLaw s) q) (h0 : q 0 = SGF.piLaw r) :
    ∃ Q : Fin d → ℝ → PTwo ℝ, (∀ i, IsFlow (fun _ => ε) (s i) (Q i) ∧ Q i 0 = r i) ∧
      ∀ t, 0 ≤ t → q t = SGF.piLaw fun i => Q i t := by
  choose Q hQ hQ0 using fun i =>
    exists_isFlow (ε := fun _ => ε) continuous_const hm (isStronglyLogConcave_line (hU i) (hmU i) (hs i)) (r i)
  refine ⟨Q, fun i => ⟨hQ i, hQ0 i⟩, fun t ht => ?_⟩
  exact IsFlow.eqOn (ε := fun _ => ε) continuous_const hm (isStronglyLogConcave_piLaw hU hmU hs) hq (IsFlow.piLaw hQ)
    (h0.trans (congrArg SGF.piLaw (funext fun i => (hQ0 i).symm))) ht

end SGF
