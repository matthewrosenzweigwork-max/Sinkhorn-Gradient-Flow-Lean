module
public import SinkhornGradientFlow.Flow.SmoothDistance
import SinkhornGradientFlow.Flow.LipschitzNorm
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-! # (sh:smooth), l. 9692–9820, the conclusion -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U g : E d → ℝ} {m L k Λ : ℝ}

section
variable (hm : 0 < m) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (hp : HasPotential p U) (h : IsDualPair ε p p g g)
include hm hU h1 hp h

/-- `qR = ∫ R_x dq(x)` has a finite second moment -/
theorem hasFiniteMoment_rows (hmL : m ≤ L) (h2 : HessianLE L U) {K : ℝ≥0} (hK : LipschitzWith K (∇ (crossLog ε p g U))) (q : PTwo (E d)) :
    HasFiniteMoment 2 (rowKernel ε p h.measurable_left ∘ₘ q.meas) := by
  have hε := ε.2
  have hsc : IsStronglyLogConcave m p := ⟨U, hU, h1, hp⟩
  -- the conditional mean is square integrable
  have mT : MemLp (condMean ε p p) 2 q.meas := by
    have e : condMean ε p p = fun y => y - ε.1 • (∇ (crossLog ε p g U) y + ∇ U y) := funext fun y => by
      rw [(gradient_crossLog hm hU h1 hp h).2 y, neg_add_rev, neg_add_cancel_comm, crossDrift, smul_neg, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
      abel
    rw [e]
    exact q.memLp_id.sub (((memLp_of_lipschitz hK q).add (memLp_gradient_potential hm hmL hU h1 h2 q)).const_smul ε.1)
  have h3 (x : E d) : ∫⁻ y, ‖y‖ₑ ^ 2 ∂rowKernel ε p h.measurable_left x ≤ ENNReal.ofReal (d / m + ‖condMean ε p p x‖ ^ 2) := by
    have m2 := h.memLp_id_rowLaw (.inr rfl) x
    have h4 := h.divergence_condMean (.inr rfl) x
    have h5 := h.divergence_condMean_cross_le hsc hm (hsc.hasGaussianMoment hm) x
    rw [finrank_euclideanSpace_fin] at h5
    have h6 : ε.1 * divergence (condMean ε p p) x ≤ d / m := by
      calc _ ≤ ε.1 * (d / (m * ε.1)) := mul_le_mul_of_nonneg_left h5 hε.le
        _ = _ := by field_simp
    rw [rowKernel_apply]
    calc ∫⁻ y, ‖y‖ₑ ^ 2 ∂rowLaw ε p g x = ENNReal.ofReal (∫ y, ‖y‖ ^ 2 ∂rowLaw ε p g x) := by
          rw [ofReal_integral_eq_lintegral_ofReal (m2.integrable_norm_pow two_ne_zero) (ae_of_all _ fun _ => sq_nonneg _)]
          exact lintegral_congr fun y => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  have h7 : ∫⁻ y, ‖y‖ₑ ^ 2 ∂(rowKernel ε p h.measurable_left ∘ₘ q.meas) < ⊤ := by
    rw [Measure.lintegral_bind (rowKernel ε p h.measurable_left).aemeasurable (by fun_prop)]
    refine (lintegral_mono h3).trans_lt ?_
    exact ((integrable_const _).add (mT.integrable_norm_pow two_ne_zero)).lintegral_lt_top
  have := h.isMarkovKernel_rowKernel_self
  refine (hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num) 0 _).2 ?_
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) h7)
  rw [edist_comm, edist_zero_right]; norm_num

end

/-- the constant in (sh:smooth) as a function of `κ = L/m` -/
def smoothConst (κ : ℝ) : ℝ := 2 + (2 * κ + 2) * √(8 * κ)

theorem smoothConst_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ smoothConst κ := by unfold smoothConst; positivity

/-- **(sh:smooth)** -/
theorem dist_heat_heat_le_of_energy [NeZero d] (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hme : m * ε.1 ≤ 1) (q : PTwo (E d)) (hS : sinkhornDiv ε q p ≤ 2 * ε.1 ^ 2 * fisherInfo U p) :
    dist (PTwo.heat ε.1 q) (PTwo.heat ε.1 p) ≤ smoothConst (L / m) * (ε.1 * √(fisherInfo U p)) := by
  have hε := ε.2
  have hκ : 1 ≤ L / m := (one_le_div hm).2 hmL
  set κ := L / m
  set I := fisherInfo U p
  have hI : 0 ≤ I := fisherInfo_nonneg U p
  obtain ⟨g, h⟩ := exists_isDualPair_self ε p
  have hR := h.isMarkovKernel_rowKernel_self
  obtain ⟨k, Λ, hk, hΛ, c1, c2, hc⟩ := exists_row_curvature hm hU h1 hp h h2
  obtain ⟨b1, b2⟩ := curvature_bounds hε hm hmL hme hk hΛ c1 c2
  have hk0 : 0 < k := hm.trans_le hk
  have hlip := lipschitz_gradient_crossLog hm hU h1 hp h hk0.le hΛ.le (hc 0)
  -- the law `qR`
  let Q : PTwo (E d) := WassersteinSpace.mk ⟨rowKernel ε p h.measurable_left ∘ₘ q.meas, inferInstance⟩ (hasFiniteMoment_rows hm hU h1 hp h hmL h2 hlip q)
  have eQ : Q.meas = rowKernel ε p h.measurable_left ∘ₘ q.meas := PTwo.meas_mk _ _
  have hcp := isCoupling_optimalPlan ε q p
  -- `W₂²(p, qR) ≤ 8 κ ε² I`
  have d1 : dist p Q ≤ √(8 * κ) * (ε.1 * √I) := by
    obtain ⟨e1, e2⟩ := h.klDiv_optimalPlan_rows_le q
    have e3 := dist_sq_le_klDiv_compProd (μ := optimalPlan ε q p) (P := p) (Q := Q) hcp.fst_eq hcp.snd_eq.symm eQ (by positivity : 0 ≤ 2 / k)
      (ae_of_all _ fun x ν hν => rowKernel_transport hm hU h1 hp h hk0 (fun x => (hc x).1) x ν hν) e1
    set KL := (klDiv (optimalPlan ε q p) (q.meas ⊗ₘ rowKernel ε p h.measurable_left)).toReal
    have e4 : KL ≤ 2 * ε.1 * I := by
      have : ε.1 * KL ≤ ε.1 * (2 * ε.1 * I) := by linarith
      exact le_of_mul_le_mul_left this hε
    have e5 : 2 / k ≤ 4 * κ * ε.1 := by
      rw [div_le_iff₀ hk0]
      have := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 4 * κ * ε.1)
      have e6 : 4 * κ * ε.1 * (2 * κ * ε.1)⁻¹ = 2 := by field_simp; norm_num
      linarith
    refine (sq_le_sq₀ dist_nonneg (by positivity)).1 (e3.trans ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hI]
    calc _ ≤ 4 * κ * ε.1 * (2 * ε.1 * I) := mul_le_mul e5 e4 ENNReal.toReal_nonneg (by positivity)
      _ = _ := by ring
  -- `‖∇ log a_p‖_{L²(p)} ≤ √I`
  obtain ⟨_, s2⟩ := IsStationary.fisher_mid_le hm hmL hU h1 h2 hp (mem_stationaryAbove_self ε p) h
  have g2 := (gradient_crossLog hm hU h1 hp h).2
  have g3 : ∫ y, ‖∇ (crossLog ε p g U) y‖ ^ 2 ∂p.meas ≤ I := by simp only [g2, norm_neg]; exact s2
  have n1 : √(∫ y, ‖∇ (crossLog ε p g U) y‖ ^ 2 ∂Q.meas) ≤ (1 + (2 * κ + 1) * √(8 * κ)) * √I := by
    have e1 := sqrt_integral_norm_sq_le hlip Q p
    have e2 := Real.sqrt_le_sqrt g3
    rw [Real.coe_toNNReal _ (by positivity), dist_comm] at e1
    have e3 : Λ + ε.1⁻¹ ≤ (2 * κ + 1) / ε.1 := by rw [add_div, one_div]; linarith
    have e4 := mul_le_mul e3 d1 dist_nonneg (by positivity)
    have e5 : (2 * κ + 1) / ε.1 * (√(8 * κ) * (ε.1 * √I)) = (2 * κ + 1) * √(8 * κ) * √I := by field_simp
    rw [e5] at e4
    linarith
  -- `W₂(H_ε q, qR) ≤ ε ‖∇ log a_p‖_{L²(qR)}`
  have d2 : dist Q (PTwo.heat ε.1 q) ≤ ε.1 * ((1 + (2 * κ + 1) * √(8 * κ)) * √I) := by
    have mg := h.measurable_left
    have mG := measurable_rowPotential ε p mg
    obtain ⟨_, e1, e2⟩ := heat_transport (μ := q.meas ⊗ₘ rowKernel ε p h.measurable_left) (P := Q) (φ := crossLog ε p g U)
      (c := fun x => (rowPotential ε p g x - ‖x‖ ^ 2 / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1)) (Measure.fst_compProd _ _)
      (by rw [Measure.snd_compProd, eQ]) hε ((gradient_crossLog hm hU h1 hp h).1.of_le (by norm_num)) (by fun_prop)
      (compProd_rowKernel_heatRow hm hU h1 hp h q) ((memLp_of_lipschitz hlip Q).integrable_norm_pow two_ne_zero)
    have hJ : 0 ≤ ∫ y, ‖∇ (crossLog ε p g U) y‖ ^ 2 ∂Q.meas := integral_nonneg fun _ => sq_nonneg _
    have e3 : dist Q (PTwo.heat ε.1 q) ≤ ε.1 * √(∫ y, ‖∇ (crossLog ε p g U) y‖ ^ 2 ∂Q.meas) :=
      (sq_le_sq₀ dist_nonneg (by positivity)).1 (by rw [mul_pow, Real.sq_sqrt hJ]; exact e1.trans e2)
    exact e3.trans (mul_le_mul_of_nonneg_left n1 hε.le)
  -- `W₂(p, H_ε p) ≤ ε √I`
  have d3 : dist p (PTwo.heat ε.1 p) ≤ ε.1 * √I := by
    obtain ⟨_, K, _, _, e1, e2⟩ := cross_transport hm hmL hU h1 h2 hp h
    exact (sq_le_sq₀ dist_nonneg (by positivity)).1 (by
      rw [mul_pow, Real.sq_sqrt hI]; exact (e1.trans e2).trans (mul_le_mul_of_nonneg_left s2 (by positivity)))
  have t1 := dist_triangle (PTwo.heat ε.1 q) Q (PTwo.heat ε.1 p)
  have t2 := dist_triangle Q p (PTwo.heat ε.1 p)
  rw [dist_comm] at d2
  rw [dist_comm] at d1
  have e : smoothConst κ * (ε.1 * √I) = ε.1 * ((1 + (2 * κ + 1) * √(8 * κ)) * √I) + √(8 * κ) * (ε.1 * √I) + ε.1 * √I := by
    unfold smoothConst; ring
  rw [e]
  linarith

end SGF
