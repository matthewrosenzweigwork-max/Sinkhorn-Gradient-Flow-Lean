module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Defs.Flow
import SinkhornGradientFlow.Iteration.DefectForm
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.Indices
import SinkhornGradientFlow.Iteration.DefectSum
import SinkhornGradientFlow.Nested.TargetComparison
import SinkhornGradientFlow.Nested.TargetScore
import SinkhornGradientFlow.GaussianTarget.Reference
import SinkhornGradientFlow.Flow.IsometryFlow
import SinkhornGradientFlow.Flow.MeanDivergence
import SinkhornGradientFlow.Inverse.FourierInverse
import SinkhornGradientFlow.Plans.SelfFactor
import SinkhornGradientFlow.Flow.StationaryDensity

/-! # Dependence on the relative Fisher information

Manuscript, Section 7.2, lines 9210–9245, and lines 2079–2087: the comparison of a measure of `𝒲_ε(p)` with `p`, and the bound of
`m_φ(p)` in terms of `J = ∫ |Σ⁻¹ y - ∇U(y)|² dp`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {p : PTwo (E d)} {U : E d → ℝ} {e : OrthonormalBasis (Fin d) ℝ (E d)} {β ρ : Fin d → ℝ}

/-- **(point)** in an eigenbasis of `Σ`, with the largest eigenvalue -/
theorem sinkhornDiv_le_defect_eigen [NeZero d] (h : IsMatchedTarget ε p U) (he : IsEigenbasis p e β)
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (q : PTwo (E d)) :
    sinkhornDiv ε q p ≤ (⨆ i, β i) / ε.1 * defect ε q p e ρ (relativeScore e β U) +
      ε.1 ^ 2 / 4 * ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas := by
  have hε := ε.2
  set T := eigenIso e with hT
  set U' : E d → ℝ := fun z => U (T.symm z) with hU'
  have hU : ContDiff ℝ 2 U := h.contDiff
  have hU1 : ContDiff ℝ 1 U := h.contDiff
  have c1 : ContDiff ℝ 2 U' := hU.comp (contDiff_isometry T.symm)
  have c2 := hessianGE_comp_isometry_symm T hU h.lower
  have c3 := hessianLE_comp_isometry_symm T hU h.upper
  have c4 := hasPotential_mapIso T hU.continuous.measurable h.potential
  have hβ' (i : Fin d) : ∫ y, y i ^ 2 ∂(PTwo.mapIso T p).meas = β i := by
    rw [integral_mapIso T p fun y => y i ^ 2, ← h.integral_sq_eigen he i]
    simp only [hT, eigenIso_apply]
  have hψ := measurable_relativeScore (e := e) (β := β) hU1
  have hψ' : Measurable (relScore β U') := by
    have cf : Continuous (gradient U') := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (c1.continuous_fderiv (by norm_num))
    have : Continuous (relScore β U') := by
      unfold relScore
      exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)
    exact this.measurable
  have eJ (i : Fin d) : ∫ y, relScore β U' y i ^ 2 ∂(PTwo.mapIso T p).meas =
      ∫ y, ⟪relativeScore e β U y, e i⟫ ^ 2 ∂p.meas := by
    rw [integral_mapIso T p fun y => relScore β U' y i ^ 2]
    simp only [hT, hU', relScore_eigenIso hU1]
  have eB (q p : PTwo (E d)) (i : Fin d) : ∀ᵐ x ∂q.meas, condMean ε (PTwo.mapIso T q) (PTwo.mapIso T p) (T x) i =
      ⟪condMean ε q p x, e i⟫ := by
    filter_upwards [ae_condMean_mapIso T ε q p] with x hx
    rw [hx, hT, eigenIso_apply]
  have eS (i : Fin d) : selfDefect ε (PTwo.mapIso T q) (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) =
      selfDefect ε q (e i) (ρ i) := by
    rw [selfDefect_eq_integral _ _ ((EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i) (hρ i).1.ne',
      selfDefect_eq_integral _ _ (e.norm_eq_one i) (hρ i).1.ne']
    simp only [inner_basisFun]
    rw [integral_mapIso T q fun y => y i * condMean ε (PTwo.mapIso T q) (PTwo.mapIso T q) y i,
      integral_mapIso T q fun y => y i ^ 2]
    have : ∫ x, T x i * condMean ε (PTwo.mapIso T q) (PTwo.mapIso T q) (T x) i ∂q.meas =
        ∫ x, ⟪x, e i⟫ * ⟪condMean ε q q x, e i⟫ ∂q.meas := by
      refine integral_congr_ae ?_
      filter_upwards [eB q q i] with x hx
      rw [hx, hT, eigenIso_apply]
    rw [this]
    simp only [hT, eigenIso_apply]
  have eC (i : Fin d) : crossDefect ε (PTwo.mapIso T q) (PTwo.mapIso T p) (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i)
      (relScore β U') = crossDefect ε q p (e i) (ρ i) (relativeScore e β U) := by
    rw [crossDefect_eq_integral _ _ _ _ _ hψ', crossDefect_eq_integral _ _ _ _ _ hψ]
    simp only [inner_basisFun]
    rw [integral_mapIso T p fun y => (ρ i * y i - condMean ε (PTwo.mapIso T p) (PTwo.mapIso T q) y i +
      ε.1 / 2 * relScore β U' y i) ^ 2]
    refine integral_congr_ae ?_
    filter_upwards [eB p q i] with y hy
    rw [hy]
    simp only [hT, hU', relScore_eigenIso hU1, eigenIso_apply]
  have eD : defect ε (PTwo.mapIso T q) (PTwo.mapIso T p) (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U') =
      defect ε q p e ρ (relativeScore e β U) := by
    unfold defect
    exact Finset.sum_congr rfl fun i _ => by rw [eS, eC]
  obtain ⟨k1, k2, k3⟩ := target_comparison (ε := ε) (by norm_num) (by norm_num) c1 c2 c3 c4 hβ' hρ (PTwo.mapIso T q)
  simp only [eS, eC, eJ] at k1 k2 k3
  have k4 := k3 (⨆ i, β i) ⟨exists_eq_ciSup_of_finite, by rintro _ ⟨i, rfl⟩; exact le_ciSup (Set.finite_range β).bddAbove i⟩
  rw [eD, relFisher, Finset.sum_congr rfl fun i _ => eJ i, ← integral_norm_relativeScore_sq h] at k4
  rw [sinkhornDiv_mapIso] at k2
  exact k2.trans k4

/-- **l. 9224–9238**: the two squares, the divergence and the distance at a measure of `𝒲_ε(p)`; `β_*` is the largest eigenvalue -/
theorem stationary_fisher (d : ℕ) [NeZero d] (ε : Coeff) : ∃ C : ℝ, 0 < C ∧ ∀ (p : PTwo (E d)) (U : E d → ℝ)
    (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ), IsMatchedTarget ε p U → IsEigenbasis p e β →
    (∀ i, IsCorrelation ε (β i) (ρ i)) → ∀ s ∈ stationaryAbove ε p,
      let ψ := relativeScore e β U
      let J : ℝ := ∫ y, ‖ψ y‖ ^ 2 ∂p.meas
      let D : ℝ := defect ε s p e ρ ψ
      ∫ x, x ∂s.meas = 0 ∧ D = totalVar p - totalVar s + ε.1 ^ 2 / 4 * J ∧ D ≤ ε.1 ^ 2 / 4 * J ∧
      sinkhornDiv ε s p ≤ (⨆ i, β i) / ε.1 * D + ε.1 ^ 2 / 4 * J ∧ sinkhornDiv ε s p ≤ C * J ∧ (J = 0 → s = p) ∧
      ∀ φ, IsTest φ → gap φ s p ^ 2 ≤ dist s p ^ 2 ∧
        ∀ l : ℝ, 1 ≤ l → dist s p ^ 2 ≤ C / l ^ 2 + C * Real.exp (C * l ^ 2) * √J := by
  have hε := ε.2
  obtain ⟨a, M, ha, H⟩ := common_gaussian_moment d ε
  obtain ⟨C₁, hC₁⟩ : ∃ C : ℝ, ∀ q ∈ gaussianSet (E d) a M, ∀ p ∈ gaussianSet (E d) a M, ∀ R : ℝ, 1 ≤ R →
      dist q p ^ 2 ≤ C / R ^ 2 + C * Real.exp (C * R ^ 2) * √(sinkhornDiv ε q p) := by
    obtain ⟨C, hC⟩ := fourier_inverse d ε a (M + M) ha
    refine ⟨C, fun q hq p hp R hR => hC q p ?_ R hR⟩
    rw [lintegral_add_measure, ENNReal.ofReal_add (NNReal.coe_nonneg M) (NNReal.coe_nonneg M), ENNReal.ofReal_coe_nnreal]
    exact add_le_add hq hp
  set C₂ := ε.1 / 2 + ε.1 ^ 2 / 4 with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set C₃ := max C₁ 1 with hC₃
  have h31 : 1 ≤ C₃ := le_max_right _ _
  have h30 : 0 < C₃ := by linarith
  set C := C₂ + C₃ * (1 + √C₂) with hC
  have hC0 : 0 < C := by positivity
  have c1 : C₂ ≤ C := by have : 0 ≤ C₃ * (1 + √C₂) := by positivity
                         linarith
  have c2 : C₃ ≤ C := by have : 0 ≤ C₃ * √C₂ := by positivity
                         linarith
  have c3 : C₃ * √C₂ ≤ C := by linarith
  refine ⟨C, hC0, fun p U e β ρ hU he hρ s hs => ?_⟩
  intro ψ J D
  obtain ⟨hp, -, hst⟩ := H p U hU
  have hG := hasGaussianMoment_of_mem_gaussianSet ha hp
  have hsG := hst s hs.1
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hD0 : 0 ≤ D := defect_nonneg ε s p fun i => (hρ i).1.le
  have hV : ∀ᵐ x ∂s.meas, velocity ε s p x = 0 := (isStationary_iff ε hG).1 hs.1
  -- the means
  have m1 : ∫ x, x ∂s.meas = 0 := by
    rw [← hU.centred, ← integral_condMean ε s p, ← integral_condMean ε s s]
    refine integral_congr_ae (hV.mono fun x hx => ?_)
    exact (sub_eq_zero.1 hx).symm
  have v1 (q : PTwo (E d)) (hq : ∫ x, x ∂q.meas = 0) : totalVar q = ∑ i, ∫ x, ⟪x, e i⟫ ^ 2 ∂q.meas := by
    rw [totalVar, hq]
    simp only [sub_zero]
    exact (sum_integral_inner_sq (e := e) q q.memLp_id).symm
  have d1 : D = totalVar p - totalVar s + ε.1 ^ 2 / 4 * J := by
    have k := (defect_eigen hU he hρ s).1
    rw [v1 p hU.centred, v1 s m1, show J = _ from integral_norm_relativeScore_sq hU, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have z : ∫ x, ⟪x, e i⟫ * ⟪velocity ε s p x, e i⟫ ∂s.meas = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hV.mono fun x hx => by simp only [hx, inner_zero_left, mul_zero])]
      exact integral_zero _ _
    rw [k i, z, hU.integral_sq_eigen he i]
    ring
  have d2 : D ≤ ε.1 ^ 2 / 4 * J := by linarith [hs.2]
  have s1 : sinkhornDiv ε s p ≤ (⨆ i, β i) / ε.1 * D + ε.1 ^ 2 / 4 * J := sinkhornDiv_le_defect_eigen hU he hρ s
  have s2 : sinkhornDiv ε s p ≤ C₂ * J := by
    have hβ : (⨆ i, β i) ≤ 2 := ciSup_le fun i => (hU.eigen_bounds he i).2
    calc _ ≤ 2 / ε.1 * (ε.1 ^ 2 / 4 * J) + ε.1 ^ 2 / 4 * J := s1.trans (by gcongr)
      _ = _ := by rw [hC₂]; field_simp; ring
  refine ⟨m1, d1, d2, s1, s2.trans (by gcongr), fun hJ0 => ?_, fun φ hφ => ⟨?_, fun l hl => ?_⟩⟩
  · rw [hJ0, mul_zero] at s2
    exact (sinkhornDiv_eq_zero_iff ε s p).1 (le_antisymm s2 (sinkhornDiv_nonneg ε s p))
  · have := hφ.abs_gap_sub_le s p p
    rw [show gap φ p p = 0 from sub_self _, sub_zero] at this
    rw [← sq_abs]
    gcongr
  · have hl0 : 0 < l := by linarith
    have hq : √(sinkhornDiv ε s p) ≤ √C₂ * √J := by
      rw [← Real.sqrt_mul hC₂0.le]; exact Real.sqrt_le_sqrt s2
    have x1 : Real.exp (C₁ * l ^ 2) ≤ Real.exp (C * l ^ 2) := by
      gcongr; exact (le_max_left _ _).trans c2
    have := hC₁ s hsG p hp l hl
    calc _ ≤ C₁ / l ^ 2 + C₁ * Real.exp (C₁ * l ^ 2) * √(sinkhornDiv ε s p) := this
      _ ≤ C₃ / l ^ 2 + C₃ * Real.exp (C * l ^ 2) * (√C₂ * √J) := by
          have : C₁ ≤ C₃ := le_max_left _ _
          gcongr
      _ = C₃ / l ^ 2 + C₃ * √C₂ * Real.exp (C * l ^ 2) * √J := by ring
      _ ≤ _ := by gcongr

/-- the choice of the cut-off, l. 9239–9243 -/
theorem le_of_cutoff {C J m : ℝ} (hC : 0 < C) (hJ : 0 < J) (hm : m ≤ 2)
    (h : ∀ l : ℝ, 1 ≤ l → m ^ 2 ≤ C / l ^ 2 + C * Real.exp (C * l ^ 2) * √J) :
    m ≤ (2 * √(2 + 4 * C) + √(8 * C ^ 2 + 8 * C)) / √(1 + max 0 (Real.log (1 / J))) := by
  set T := Real.log (1 / J) with hT
  have hL0 : 0 < 1 + max 0 T := by have := le_max_left 0 T; linarith
  rw [le_div_iff₀ (Real.sqrt_pos.2 hL0)]
  have r1 : 0 ≤ √(8 * C ^ 2 + 8 * C) := Real.sqrt_nonneg _
  have r2 : 0 ≤ √(2 + 4 * C) := Real.sqrt_nonneg _
  rcases le_total T (1 + 4 * C) with hc | hc
  · have : √(1 + max 0 T) ≤ √(2 + 4 * C) := by
      refine Real.sqrt_le_sqrt ?_
      have : max 0 T ≤ 1 + 4 * C := max_le (by positivity) hc
      linarith
    calc m * √(1 + max 0 T) ≤ 2 * √(1 + max 0 T) := by gcongr
      _ ≤ 2 * √(2 + 4 * C) := by gcongr
      _ ≤ _ := by linarith
  · have hT0 : 0 < T := by linarith
    rw [max_eq_right hT0.le]
    set l := √(T / (4 * C)) with hl
    have hl2 : l ^ 2 = T / (4 * C) := Real.sq_sqrt (by positivity)
    have hl1 : 1 ≤ l := by
      rw [hl, Real.one_le_sqrt, le_div_iff₀ (by positivity)]; linarith
    have hJe : √J = Real.exp (-(T / 2)) := by
      have : J = Real.exp (-T) := by rw [hT, one_div, Real.log_inv, neg_neg, Real.exp_log hJ]
      rw [this, Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1; ring
    have h1 := h l hl1
    have h2 : C * Real.exp (C * l ^ 2) * √J ≤ C * (4 / T) := by
      rw [hl2, hJe, mul_assoc, ← Real.exp_add]
      have : C * (T / (4 * C)) + -(T / 2) = -(T / 4) := by field_simp; ring
      rw [this, Real.exp_neg]
      gcongr
      rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      linarith [Real.add_one_le_exp (T / 4)]
    have h3 : m ^ 2 ≤ (4 * C ^ 2 + 4 * C) / T := by
      calc m ^ 2 ≤ C / l ^ 2 + C * (4 / T) := h1.trans (by gcongr)
        _ = _ := by rw [hl2]; field_simp
    rw [le_div_iff₀ hT0] at h3
    have h4 : (m * √(1 + T)) ^ 2 ≤ 8 * C ^ 2 + 8 * C := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [sq_nonneg m]
    have := Real.le_sqrt_of_sq_le h4
    linarith

/-- **l. 9239–9245, and l. 2079–2087**: `m_φ(p) ≤ C_{d,ε} (1 + log₊(1/J))^{-1/2}` for `J > 0`, and `m_φ(p) = 0` for `J = 0`. The
number `μ` is `m_φ(p)` as in Theorem 2.12 -/
theorem fisher_test_bound (d : ℕ) [NeZero d] (ε : Coeff) : ∃ C : ℝ, 0 < C ∧ ∀ (p : PTwo (E d)) (U : E d → ℝ)
    (e : OrthonormalBasis (Fin d) ℝ (E d)) (β : Fin d → ℝ), IsMatchedTarget ε p U → IsEigenbasis p e β → ∀ φ, IsTest φ → ∀ μ : ℝ,
      IsGreatest ((fun s => gap φ s p) '' stationaryAbove ε p) μ →
      let J : ℝ := ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas
      (0 < J → μ ≤ C / √(1 + max 0 (Real.log (1 / J)))) ∧ (J = 0 → μ = 0) := by
  have hε := ε.2
  obtain ⟨C, hC, H⟩ := stationary_fisher d ε
  refine ⟨2 * √(2 + 4 * C) + √(8 * C ^ 2 + 8 * C), by positivity, fun p U e β hU he φ hφ μ hμ => ?_⟩
  intro J
  have hβ (i) : 0 < β i := by have := (hU.eigen_bounds he i).1; linarith
  choose ρ hρ using fun i => (existsUnique_isCorrelation ε (hβ i)).exists
  obtain ⟨s, hs, rfl⟩ := hμ.1
  obtain ⟨-, -, -, -, -, h0, h1⟩ := H p U e β ρ hU he hρ s hs
  refine ⟨fun hJ => ?_, fun hJ => ?_⟩
  · refine le_of_cutoff hC hJ ?_ fun l hl => (h1 φ hφ).1.trans ((h1 φ hφ).2 l hl)
    obtain ⟨a, b, hab, ha, hb⟩ := hφ
    have a1 : (a : ℝ) ≤ 1 := by
      have : a ≤ 1 := le_trans (by simp) hab
      exact_mod_cast this
    have k (q : PTwo (E d)) : |∫ x, φ x ∂q.meas| ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := q.meas) (f := φ) (C := 1) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact (ha x).trans a1)
      simpa using this
    have k1 := abs_le.1 (k s)
    have k2 := abs_le.1 (k p)
    simp only [gap]
    linarith [k1.2, k2.1]
  · simp only [gap, h0 hJ, sub_self]

end SGF
