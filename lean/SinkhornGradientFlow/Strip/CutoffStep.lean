module
public import SinkhornGradientFlow.Strip.Boxes
import SinkhornGradientFlow.Dense.Perturb
import SinkhornGradientFlow.Dense.Approx
import SinkhornGradientFlow.Generic.LogRatio

/-! # The cutoff of the real log ratio, with the rate of the loss of curvature (l. 7715–7726) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling SGF.Dense SGF.Strip
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.OneTarget
variable {d : ℕ} {m L lam μ : ℝ}

/-- the cutoff loses at most `C / log T` of the margins -/
theorem cutoff_margins_rate (h1 : m + μ ≤ lam) (h2 : lam ≤ L - μ) {U : E d → ℝ} (hU : IsClass (m + μ) (L - μ) U) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T, Real.exp 1 ≤ T →
    IsClass (m + μ - C / Real.log T) (L - μ + C / Real.log T) fun x => lam * ‖x‖ ^ 2 / 2 - logCutoff T x * (lam * ‖x‖ ^ 2 / 2 - U x) := by
  have cU := hU.1
  have cU2 : ContDiff ℝ 2 U := hU.contDiff_two
  have cQ : ContDiff ℝ ∞ fun x : E d => lam * ‖x‖ ^ 2 / 2 := contDiff_quadratic
  have cQ2 : ContDiff ℝ 2 fun x : E d => lam * ‖x‖ ^ 2 / 2 := cQ.of_le (by simp)
  set g : E d → ℝ := fun x => lam * ‖x‖ ^ 2 / 2 - U x with hgd
  have cg : ContDiff ℝ ∞ g := cQ.sub cU
  have hg2 : ∀ x v, iteratedFDeriv ℝ 2 g x ![v, v] = lam * ‖v‖ ^ 2 - iteratedFDeriv ℝ 2 U x ![v, v] := fun x v => by
    rw [hgd, hessian_sub cQ2 cU2, hessian_quadratic]
  have hgK : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ (L - μ) - (m + μ) := fun x => norm_iteratedFDeriv_two_le (cQ2.sub cU2) (by linarith) fun v => by
    rw [hg2, abs_le]
    have a1 := hU.2.1 x v
    have a2 := hU.2.2 x v
    constructor <;> nlinarith [sq_nonneg ‖v‖]
  obtain ⟨C, hC, hcut⟩ := cutoff_error_le cg (by linarith) hgK
  refine ⟨C, hC, fun R hRe => ?_⟩
  have hR1 : 1 < R := (Real.one_lt_exp_iff.2 one_pos).trans_le hRe
  have cp : ContDiff ℝ ∞ fun x => logCutoff R x * g x := (contDiff_logCutoff hR1).mul cg
  have cp2 : ContDiff ℝ 2 fun x => logCutoff R x * g x := cp.of_le (by simp)
  have hH : ∀ x v, |iteratedFDeriv ℝ 2 (fun x => lam * ‖x‖ ^ 2 / 2 - logCutoff R x * g x) x ![v, v] -
      ((1 - logCutoff R x) * (lam * ‖v‖ ^ 2) + logCutoff R x * iteratedFDeriv ℝ 2 U x ![v, v])| ≤ C / Real.log R * ‖v‖ ^ 2 := fun x v => by
    rw [hessian_sub cQ2 cp2, hessian_quadratic]
    have h3 := hcut R hRe x v
    rw [hg2] at h3
    rw [show ∀ P H : ℝ, lam * ‖v‖ ^ 2 - P - ((1 - logCutoff R x) * (lam * ‖v‖ ^ 2) + logCutoff R x * H) = -(P - logCutoff R x * (lam * ‖v‖ ^ 2 - H)) from fun _ _ => by ring, abs_neg]
    exact h3
  refine ⟨cQ.sub cp, fun x v => ?_, fun x v => ?_⟩
  · obtain ⟨t0, t1⟩ := logCutoff_mem R x
    have h4 := (abs_le.1 (hH x v)).1
    have h6 := mul_le_mul_of_nonneg_left (hU.2.1 x v) t0
    have h7 : 0 ≤ (1 - logCutoff R x) * ((lam - (m + μ)) * ‖v‖ ^ 2) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    nlinarith
  · obtain ⟨t0, t1⟩ := logCutoff_mem R x
    have h4 := (abs_le.1 (hH x v)).2
    have h6 := mul_le_mul_of_nonneg_left (hU.2.2 x v) t0
    have h7 : 0 ≤ (1 - logCutoff R x) * ((L - μ - lam) * ‖v‖ ^ 2) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    nlinarith

/-- **l. 7716–7726**: the cutoff of the real log ratio -/
theorem cutoff_step {p : PTwo (E d)} {U g : E d → ℝ} {μ : ℝ} (hμ : 0 < μ) (h1 : m + μ ≤ lam) (h2 : lam ≤ L - μ) (hm : 0 < m) (hU : IsClass (m + μ) (L - μ) U)
    (hp : HasPotential p U) (hg : IsDens p g) (hgc : Continuous g) :
    ∃ C : ℝ, ∀ δ > 0, ∀ᶠ T in atTop, ∃ (pT : PTwo (E d)) (gT : E d → ℝ) (c : ℝ),
      IsClass (m + μ - C / Real.log T) (L - μ + C / Real.log T) (fun x => lam * ‖x‖ ^ 2 / 2 - logCutoff T x * (lam * ‖x‖ ^ 2 / 2 - U x)) ∧
      HasPotential pT (fun x => lam * ‖x‖ ^ 2 / 2 - logCutoff T x * (lam * ‖x‖ ^ 2 / 2 - U x)) ∧ IsDens pT gT ∧ dist pT p ≤ δ ∧ |c - 1| ≤ δ ∧
      ∀ x, ‖x‖ ≤ T → gT x = c * g x := by
  obtain ⟨C, hC, hcut⟩ := cutoff_margins_rate h1 h2 hU
  refine ⟨C, fun δ hδ => ?_⟩
  set UT : ℝ → E d → ℝ := fun T x => lam * ‖x‖ ^ 2 / 2 - logCutoff T x * (lam * ‖x‖ ^ 2 / 2 - U x) with hUT
  have hrate : Tendsto (fun T => C / Real.log T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  -- from a certain time on the laws exist and the loss is at most `μ / 2`
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (Real.exp 1)).and (hrate.eventually (ge_mem_nhds (half_pos hμ))))
  have hlaw : ∀ T ≥ T₀, ∃ pT : PTwo (E d), HasPotential pT (UT T) := fun T hT =>
    (hcut T (hT₀ T hT).1).exists_law (by linarith [(hT₀ T hT).2])
  have : Nonempty (PTwo (E d)) := ⟨p⟩
  choose! pT hpT using hlaw
  have hclass : ∀ T ≥ T₀, IsClass (m + μ - μ / 2) (L - μ + μ / 2) (UT T) := fun T hT =>
    (hcut T (hT₀ T hT).1).mono (by linarith [(hT₀ T hT).2]) (by linarith [(hT₀ T hT).2])
  have hZ := hp.density.1
  have key : ∀ t : ℕ → ℝ, Tendsto t atTop atTop → (∀ n, T₀ ≤ t n) →
      Tendsto (fun n => ∫ x, Real.exp (-UT (t n) x)) atTop (𝓝 (∫ x, Real.exp (-U x))) ∧ Tendsto (fun n => pT (t n)) atTop (𝓝 p) := fun t ht ht0 => by
    refine tendsto_of_local (by linarith) (fun n => hclass _ (ht0 n)) (hU.mono (by linarith) (by linarith)) ?_ (fun n => hpT _ (ht0 n)) hp
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    filter_upwards [ht.eventually (eventually_ge_atTop (max B 2))] with n hn x hx
    have h4 : (1 : ℝ) < t n := by linarith [(le_max_right B 2).trans hn]
    simp only [hUT]
    rw [logCutoff_eq_one h4 ((hB x hx).trans ((le_max_left _ _).trans hn)), one_mul, sub_sub_cancel, dist_self]
    exact he
  have hlim : Tendsto (fun T => (∫ x, Real.exp (-U x)) * (∫ x, Real.exp (-UT T x))⁻¹) atTop (𝓝 1) ∧ Tendsto pT atTop (𝓝 p) := by
    constructor
    · refine tendsto_of_seq_tendsto fun t ht => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop T₀))
      refine (tendsto_add_atTop_iff_nat N).1 ?_
      have h3 := (key (fun n => t (n + N)) ((tendsto_add_atTop_iff_nat N).2 ht) fun n => hN _ (Nat.le_add_left _ _)).1
      have h5 := (h3.inv₀ hZ.ne').const_mul (∫ x, Real.exp (-U x))
      rwa [mul_inv_cancel₀ hZ.ne'] at h5
    · refine tendsto_of_seq_tendsto fun t ht => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop T₀))
      refine (tendsto_add_atTop_iff_nat N).1 ?_
      exact (key (fun n => t (n + N)) ((tendsto_add_atTop_iff_nat N).2 ht) fun n => hN _ (Nat.le_add_left _ _)).2
  have hge : g = dens U := eq_dens hp hU.1.continuous hgc (fun x => (hg.1 x).le) hg.2
  filter_upwards [hlim.1.eventually (Metric.closedBall_mem_nhds 1 hδ), hlim.2.eventually (Metric.closedBall_mem_nhds p hδ), eventually_ge_atTop (max T₀ 2)] with T a1 a2 a3
  have hT : T₀ ≤ T := (le_max_left _ _).trans a3
  have hT1 : 1 < T := by linarith [(le_max_right T₀ 2).trans a3]
  refine ⟨pT T, dens (UT T), (∫ x, Real.exp (-U x)) * (∫ x, Real.exp (-UT T x))⁻¹, hcut T (hT₀ T hT).1, hpT T hT, isDens_dens (hpT T hT), a2, a1, fun x hx => ?_⟩
  have e1 : UT T x = U x := by simp only [hUT]; rw [logCutoff_eq_one hT1 hx, one_mul, sub_sub_cancel]
  rw [hge, dens, dens, e1]
  field_simp

end SGF.OneTarget
