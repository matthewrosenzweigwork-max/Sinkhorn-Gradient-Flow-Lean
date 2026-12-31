module
public import SinkhornGradientFlow.Flow.CrossTransport
public import SinkhornGradientFlow.Flow.MidTransport
import SinkhornGradientFlow.Functional.HWI.Lebesgue
import SinkhornGradientFlow.Plans.Payoff
import SinkhornGradientFlow.Plans.SelfFactor
import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-! # Distance, entropy and (sh:energy), l. 9640–9690: the energy of a stationary measure of larger variance

If `s` is stationary for `p ∝ e^{-U}` and `Var p ≤ Var s`, then `S_ε(s, p) ≤ 2 ε² I(p)`, `I(p) = ∫ |∇U|² dp ≤ d L`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p s : PTwo (E d)} {U f g : E d → ℝ} {m L : ℝ}

/-- **HWI for two laws with positive densities** -/
theorem integral_log_sub_le {P Q : PTwo (E d)} {ψ χ : E d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hχ : Measurable χ)
    (hP : P.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (ψ x))) (hQ : Q.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (χ x)))
    (hi : Integrable (fun y => ‖∇ ψ y‖ ^ 2) P.meas) (hj : Integrable χ Q.meas) :
    ∫ x, ψ x ∂P.meas - ∫ x, χ x ∂Q.meas ≤ dist P Q * √(∫ y, ‖∇ ψ y‖ ^ 2 ∂P.meas) := by
  have mψ : Measurable ψ := hψ.continuous.measurable
  have key {ρ : E d → ℝ} (hρ : Measurable ρ) (k : E d → ℝ) :
      ∫ x, k x ∂(volume.withDensity fun x => ENNReal.ofReal (Real.exp (ρ x))) = ∫ x, Real.exp (ρ x) * k x := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hPp : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (Real.exp (ψ x))) := hP ▸ inferInstance
  have hQp : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (Real.exp (χ x))) := hQ ▸ inferInstance
  have h1 : Integrable fun x => Real.exp (χ x) * Real.log (Real.exp (χ x)) := by
    rw [hQ, integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hj
    refine hj.congr (ae_of_all _ fun x => ?_)
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have h2 := (integral_mul_log_sub_le (r := fun x => Real.exp (ψ x)) (s := fun x => Real.exp (χ x)) (Real.contDiff_exp.comp hψ) (fun x => Real.exp_pos _)
    (hP ▸ WassersteinSpace.hasFiniteMoment P) (by simp only [Real.log_exp]; rw [← hP]; exact hi) (by fun_prop) (fun x => (Real.exp_pos _).le)
    (hQ ▸ WassersteinSpace.hasFiniteMoment Q) h1).2
  simp only [Real.log_exp] at h2
  rw [← key mψ, ← key hχ, ← hP, ← hQ] at h2
  rw [WassersteinSpace.dist_def]
  exact h2

/-- `W₂(r_s, p) ≤ (3ε/2) √I(p)` and `∫ r_s log r_s - ∫ p log p ≤ (3ε/2) I(p)` -/
theorem mid_entropy_sub_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hs : s ∈ stationaryAbove ε p) (hf : IsDualPair ε s s f f) :
    dist (midLaw ε s) p ≤ 3 * ε.1 / 2 * √(fisherInfo U p) ∧
    ∫ z, midLog ε s f z ∂(midLaw ε s).meas - ∫ y, potLog U y ∂p.meas ≤ 3 * ε.1 / 2 * fisherInfo U p := by
  have hε := ε.2
  have hI := fisherInfo_nonneg U p
  obtain ⟨k1, k2⟩ := IsStationary.fisher_mid_le hm hmL hU h1 h2 hp hs hf
  obtain ⟨a, b, h⟩ := exists_isDualPair ε s p
  obtain ⟨j, K, _, _, k3, k4⟩ := cross_transport hm hmL hU h1 h2 hp h
  have d1 : dist p (PTwo.heat ε.1 s) ≤ ε.1 * √(fisherInfo U p) :=
    (sq_le_sq₀ dist_nonneg (by positivity)).1 (by
      rw [mul_pow, Real.sq_sqrt hI]; exact (k3.trans k4).trans (mul_le_mul_of_nonneg_left k2 (by positivity)))
  have d2 := hf.dist_mid_heat_le
  have d3 := Real.sqrt_le_sqrt k1
  have d4 : dist (midLaw ε s) p ≤ 3 * ε.1 / 2 * √(fisherInfo U p) := by
    have := dist_triangle_right (midLaw ε s) p (PTwo.heat ε.1 s)
    have := mul_le_mul_of_nonneg_left d3 (half_pos hε).le
    linarith
  refine ⟨d4, ?_⟩
  have mU : Measurable U := hU.continuous.measurable
  have h3 := integral_log_sub_le (hf.contDiff_midLog.of_le (by simp)) (by unfold potLog; fun_prop) hf.midLaw_eq
    (hp.meas_eq_potLog (target_moments hm hU h1).1) hf.fisher_mid.1 j
  refine h3.trans ((mul_le_mul d4 d3 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
  rw [mul_assoc, Real.mul_self_sqrt hI]

/-- **(sh:energy)**: `S_ε(s, p) ≤ 2 ε² I(p)` -/
theorem sinkhornDiv_stationary_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hs : s ∈ stationaryAbove ε p) : sinkhornDiv ε s p ≤ 2 * ε.1 ^ 2 * fisherInfo U p := by
  have hε := ε.2
  obtain ⟨a, b, h⟩ := exists_isDualPair ε s p
  obtain ⟨f, hf⟩ := exists_isDualPair_self ε s
  obtain ⟨g, hg⟩ := exists_isDualPair_self ε p
  obtain ⟨_, K, _, k1, _, k2⟩ := cross_transport hm hmL hU h1 h2 hp h
  have k3 := mul_le_mul_of_nonneg_left (IsStationary.fisher_mid_le hm hmL hU h1 h2 hp hs hf).2 (sq_nonneg ε.1)
  have e1 := (mid_entropy_sub_le hm hmL hU h1 h2 hp hs hf).2
  have e2 := (mid_entropy_sub_le hm hmL hU h1 h2 hp (mem_stationaryAbove_self ε p) hg).2
  have m1 := hf.mid_transport.2.2
  have m2 := hg.mid_transport.2.2
  have a1 {q : PTwo (E d)} {f : E d → ℝ} (hf : IsDualPair ε q q f f) : ∫ x, logA ε f x ∂q.meas =
      (payoff ε q q / 2 - (∫ x, ‖x‖ ^ 2 ∂q.meas) / 2) / ε.1 - d / 4 * Real.log (2 * Real.pi * ε.1) := by
    have iq : Integrable (fun x : E d => ‖x‖ ^ 2 / 2) q.meas := (q.memLp_id.integrable_norm_pow two_ne_zero).div_const 2
    have jf := ((isDualPair_spec ε q q).2.2 f f hf).1
    have jc : Integrable (fun x => (f x - ‖x‖ ^ 2 / 2) / ε.1) q.meas := (jf.sub iq).div_const _
    simp only [logA]
    rw [integral_sub jc (integrable_const _), integral_div, integral_sub jf iq, integral_div, (payoff_spec ε q q).1 f f hf]
    simp
  rw [a1 hf] at m1
  rw [a1 hg] at m2
  have e3 : sinkhornDiv ε s p = ε.1 * (K - ∫ y, potLog U y ∂p.meas +
      ((payoff ε s s / 2 - (∫ x, ‖x‖ ^ 2 ∂s.meas) / 2) / ε.1 - d / 4 * Real.log (2 * Real.pi * ε.1)) +
      ((payoff ε p p / 2 - (∫ x, ‖x‖ ^ 2 ∂p.meas) / 2) / ε.1 - d / 4 * Real.log (2 * Real.pi * ε.1))) := by
    rw [k1, sinkhornDiv_eq_payoff]; field_simp; ring
  have e4 : K ≤ ε.1 / 2 * fisherInfo U p := by
    have : ε.1 * (2 * K) ≤ ε.1 * (ε.1 * fisherInfo U p) := by linarith
    have := le_of_mul_le_mul_left this hε
    linarith
  rw [e3, show 2 * ε.1 ^ 2 * fisherInfo U p = ε.1 * (2 * ε.1 * fisherInfo U p) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  linarith

/-- `I(p) = ∫ ΔU dp ≤ d L` -/
theorem fisherInfo_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U) (hp : HasPotential p U) :
    fisherInfo U p ≤ d * L := by
  have mU : MemLp (∇ U) 2 p.meas := memLp_gradient_potential hm hmL hU h1 h2 p
  rw [fisherInfo, integral_norm_sq_coord mU]
  have h3 (i : Fin d) : ∫ y, ∇ U y i ^ 2 ∂p.meas ≤ L := by
    set e := EuclideanSpace.basisFun (Fin d) ℝ i with he
    have ce : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i
    have mi : MemLp (fun y => fderiv ℝ U y e) 2 p.meas := by
      have := (EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ).comp_memLp' mU
      refine this.ae_eq (ae_of_all _ fun y => ?_)
      exact gradient_apply y i
    have hc : ContDiff ℝ 1 fun y => fderiv ℝ U y e := (hU.fderiv_right (by norm_num)).clm_apply contDiff_const
    have e2 (y) : fderiv ℝ (fun y => fderiv ℝ U y e) y e = iteratedFDeriv ℝ 2 U y ![e, e] := by
      rw [iteratedFDeriv_two_apply, fderiv_clm_apply ((hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y) (differentiableAt_const _)]
      simp
    have b1 (y) : m ≤ iteratedFDeriv ℝ 2 U y ![e, e] := by simpa [ce] using h1 y e
    have b2 (y) : iteratedFDeriv ℝ 2 U y ![e, e] ≤ L := by simpa [ce] using h2 y e
    have ii : Integrable (fun y => fderiv ℝ (fun y => fderiv ℝ U y e) y e) p.meas := by
      refine Integrable.of_bound ((hc.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable L (ae_of_all _ fun y => ?_)
      rw [e2, Real.norm_of_nonneg (hm.le.trans (b1 y))]; exact b2 y
    have h4 := hp.integral_fderiv (hU.of_le (by norm_num)) hc e (mi.integrable (by norm_num)) (mi.integrable_mul mi) ii
    calc ∫ y, ∇ U y i ^ 2 ∂p.meas = ∫ y, fderiv ℝ U y e * fderiv ℝ U y e ∂p.meas :=
          integral_congr_ae (ae_of_all _ fun y => by simp only; rw [gradient_apply, sq])
      _ = ∫ y, fderiv ℝ (fun y => fderiv ℝ U y e) y e ∂p.meas := h4.symm
      _ ≤ ∫ _, L ∂p.meas := integral_mono ii (integrable_const _) fun y => by simp only; rw [e2]; exact b2 y
      _ = L := by simp
  calc _ ≤ ∑ _i : Fin d, L := Finset.sum_le_sum fun i _ => h3 i
    _ = d * L := by simp

end SGF
