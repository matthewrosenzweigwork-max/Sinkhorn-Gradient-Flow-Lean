module
public import SinkhornGradientFlow.Flow.Travel
public import SinkhornGradientFlow.Flow.Oscillation
public import SinkhornGradientFlow.Flow.GaussianConcave

/-! # The logarithmic rate cannot be improved

The last part of Theorem 2.3 (manuscript lines 4600–4735): for the standard Gaussian target and every entropy bound
there are, for every horizon `T ≥ 2`, initial laws with an analytic density between `1/2` and `2` whose flow stays at
distance `c / √(1 + log T)` from the target up to time `T`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ} {ε : Coeff} {γ : PTwo (E d)}

/-- **the energy of the oscillating laws** is Gaussian small in the frequency -/
theorem exists_sinkhornDiv_oscLaw_le (ε : Coeff) (hγ : γ.meas = multivariateGaussian 0 1) :
    ∃ C > 0, ∃ k > 0, k ≤ 1 / 2 ∧ ∀ (a : ℝ) (n : ℝ) (i : Fin d) (q : PTwo (E d)), 0 < a → a ≤ 1 / 4 →
      (q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (oscDensity a n i x)) →
      sinkhornDiv ε q γ ≤ C * Real.exp (-(k * n ^ 2)) := by
  have hε := ε.2
  obtain ⟨r, hr, -⟩ := existsUnique_isCorrelation ε one_pos
  set ρ : Fin d → ℝ := fun _ => r
  have hρ (i : Fin d) : IsCorrelation ε ((fun _ => 1 : Fin d → ℝ) i) (ρ i) := hr
  have hγ' : γ.meas = multivariateGaussian 0 (Matrix.diagonal fun _ => 1) := by rw [hγ, Matrix.diagonal_one]
  have hf := isDualPair_gaussPot hγ' hρ
  have hrk : ε.1 * r = 1 - r ^ 2 := by have := hr.eq; linarith
  have hr0 := hr.pos
  have hr1 := hr.sq_lt_one
  have hm (x : E d) : Measurable fun y => Real.exp (planLog ε (gaussPot ε ρ) (x, y)) :=
    ((measurable_planLog hf.measurable_left).comp measurable_prodMk_left).exp
  have hker (x : E d) : gaussRow ε ρ x = γ.meas.withDensity fun y =>
      ENNReal.ofReal (Real.exp (planLog ε (gaussPot ε ρ) (x, y))) := by rw [hγ']; exact gausskernel hρ x
  have hrow (x : E d) : Integrable (fun y => Real.exp (planLog ε (gaussPot ε ρ) (x, y))) γ.meas ∧
      ∫ y, Real.exp (planLog ε (gaussPot ε ρ) (x, y)) ∂γ.meas = 1 := by
    have h1 : Integrable (fun _ : E d => (1 : ℝ)) (gaussRow ε ρ x) := integrable_const _
    have h2 : ∫ _, (1 : ℝ) ∂(gaussRow ε ρ x) = 1 := by simp
    rw [hker, integrable_withDensity_ofReal_iff (hm x) fun y => (Real.exp_pos _).le] at h1
    rw [hker, integral_withDensity_ofReal (hm x) fun y => (Real.exp_pos _).le] at h2
    simpa using And.intro h1 h2
  set K := ∫ z, |planLog ε (gaussPot ε ρ) z| ∂(γ.meas.prod γ.meas)
  have hK : 0 ≤ K := integral_nonneg fun z => abs_nonneg _
  refine ⟨ε.1 * (5 / 2 + 4 * K), by positivity, ε.1 * r / 2, by positivity, by rw [hrk]; nlinarith,
    fun a n i q ha ha' hq => ?_⟩
  have hδ : 0 < Real.exp (-(ε.1 * r / 2 * n ^ 2)) := Real.exp_pos _
  have hP (x : E d) : |∫ y, Real.exp (planLog ε (gaussPot ε ρ) (x, y)) * oscDensity a n i y ∂γ.meas - 1| ≤
      Real.exp (-(ε.1 * r / 2 * n ^ 2)) := by
    rw [← integral_withDensity_ofReal (hm x) fun y => (Real.exp_pos _).le, ← hker, integral_oscDensity, gaussRow,
      integral_cos_coord_gaussian _ (Matrix.PosSemidef.diagonal fun _ => by positivity), add_sub_cancel_left, abs_mul,
      abs_of_pos ha]
    have e1 : Real.exp (-(n ^ 2 * Matrix.diagonal (fun i => ε.1 * ρ i) i i / 2)) = Real.exp (-(ε.1 * r / 2 * n ^ 2)) := by
      congr 1; simp [ρ]; ring
    have e2 : Real.exp (-(n ^ 2 / 2)) ≤ Real.exp (-(ε.1 * r / 2 * n ^ 2)) := by
      refine Real.exp_le_exp.2 ?_
      rw [hrk]
      nlinarith [mul_nonneg (sq_nonneg n) (sq_nonneg r)]
    rw [e1]
    have h1 := abs_le.1 (Real.abs_cos_le_one (n * (scalePoint ρ x) i))
    have h2 := Real.exp_pos (-(n ^ 2 / 2))
    have h3 : |Real.exp (-(ε.1 * r / 2 * n ^ 2)) * Real.cos (n * (scalePoint ρ x) i) - Real.exp (-(n ^ 2 / 2))| ≤
        2 * Real.exp (-(ε.1 * r / 2 * n ^ 2)) := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    nlinarith [abs_nonneg (Real.exp (-(ε.1 * r / 2 * n ^ 2)) * Real.cos (n * (scalePoint ρ x) i) - Real.exp (-(n ^ 2 / 2)))]
  refine (sinkhornDiv_perturb_le hf hrow continuous_oscDensity.measurable
    (fun x => by linarith [(oscDensity_mem (n := n) (i := i) ha.le ha' x).1]) (fun x => (oscDensity_mem ha.le ha' x).2)
    hq hδ hP).trans_eq (by ring)

/-- **the lower bound of Theorem 2.3** -/
theorem gaussian_rate_lower [NeZero d] (ε : Coeff) (hγ : γ.meas = multivariateGaussian 0 1) {M : ℝ} (hM : 0 < M) :
    ∃ c > 0, ∀ T ≥ 2, ∃ q, IsFlow (fun _ => ε) γ q ∧
      InformationTheory.klDiv (q 0).meas γ.meas ≤ ENNReal.ofReal M ∧
      (∃ u : E d → ℝ, AnalyticOnNhd ℝ u univ ∧ (∀ x, 1 / 2 ≤ u x ∧ u x ≤ 2) ∧
        (q 0).meas = γ.meas.withDensity fun x => ENNReal.ofReal (u x)) ∧
      ∀ t, 0 ≤ t → t ≤ T → c / √(1 + Real.log T) ≤ dist (q t) γ := by
  obtain ⟨C, hC, k, hk, hk2, hS⟩ := exists_sinkhornDiv_oscLaw_le ε hγ
  obtain ⟨m, hm, hmγ⟩ := exists_isStronglyLogConcave_gaussian Matrix.PosDef.one hγ
  -- the amplitude
  set a := min (1 / 4) (√M / 2) with ha
  have ha0 : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 / 4 := min_le_left _ _
  have haM : (2 * a) ^ 2 ≤ M := by
    have h1 : 2 * a ≤ √M := by linarith [min_le_right (1 / 4) (√M / 2)]
    calc _ ≤ √M ^ 2 := by gcongr
      _ = M := Real.sq_sqrt hM.le
  -- the frequency
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ 144 * C / k * ((2 + s) * Real.exp (-s)) ≤ a ^ 2 := by
    have h1 : Tendsto (fun s : ℝ => 144 * C / k * ((2 + s) * Real.exp (-s))) atTop (𝓝 0) := by
      have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 2).add
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      have h3 := h2.const_mul (144 * C / k)
      simp only [pow_zero, one_mul, pow_one, mul_zero, add_zero] at h3
      exact h3.congr fun s => by ring
    obtain ⟨s, h2, h3⟩ := ((h1.eventually_lt_const (sq_pos_of_pos ha0)).and (eventually_ge_atTop 0)).exists
    exact ⟨s, h3, h2.le⟩
  set B := √((2 + s) / k) with hB
  have hB2 : B ^ 2 = (2 + s) / k := Real.sq_sqrt (by positivity)
  have hB1 : 1 ≤ B := by
    rw [hB, Real.one_le_sqrt, le_div_iff₀ hk]; linarith
  refine ⟨a / (12 * B), by positivity, fun T hT => ?_⟩
  set L := 1 + Real.log T with hL
  have hL1 : 1 ≤ L := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T); linarith
  have hTL : T ≤ Real.exp L := by
    have : T = Real.exp (Real.log T) := (Real.exp_log (by linarith)).symm
    rw [this]; exact Real.exp_le_exp.2 (by linarith)
  set n := B * √L with hn
  have hn2 : n ^ 2 = B ^ 2 * L := by rw [hn, mul_pow, Real.sq_sqrt (show 0 ≤ L by linarith)]
  have hn1 : 1 ≤ n := one_le_mul_of_one_le_of_one_le hB1 (Real.one_le_sqrt.2 hL1)
  obtain ⟨q₀, hq₀⟩ := exists_oscLaw hγ ha0.le ha1 n (0 : Fin d)
  obtain ⟨q, hq, hq0⟩ := exists_isFlow (ε := fun _ => ε) continuous_const hm hmγ q₀
  refine ⟨q, hq, ?_, ⟨oscDensity a n 0, analyticOnNhd_oscDensity, oscDensity_mem ha0.le ha1, hq0 ▸ hq₀⟩, fun t ht htT => ?_⟩
  · rw [hq0]
    exact (klDiv_oscLaw_le ha0.le ha1 hq₀).trans (ENNReal.ofReal_le_ofReal haM)
  have h1 := le_dist_oscLaw hγ ha0.le ha1 hn1 hq₀
  have h2 : dist (q t) q₀ ^ 2 ≤ (a / (12 * n)) ^ 2 := by
    have h3 := hq.dist_sq_le ht
    rw [hq0] at h3
    have h4 := hS a n 0 q₀ ha0 ha1 hq₀
    have hSn := sinkhornDiv_nonneg ε q₀ γ
    calc dist (q t) q₀ ^ 2 ≤ t * sinkhornDiv ε q₀ γ := h3.1.trans h3.2
      _ ≤ Real.exp L * (C * Real.exp (-(k * n ^ 2))) := by gcongr; exact htT.trans hTL
      _ = C * (Real.exp (-L) * Real.exp (-(s * L))) := by
        have : k * n ^ 2 = 2 * L + s * L := by rw [hn2, hB2]; field_simp
        rw [this, mul_left_comm, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ C * (L⁻¹ * Real.exp (-s)) := by
        have h5 : Real.exp (-L) ≤ L⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp L])
        have h6 : Real.exp (-(s * L)) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by nlinarith)
        gcongr
      _ ≤ a ^ 2 / (144 * n ^ 2) := by
        rw [le_div_iff₀ (by positivity), hn2, hB2]
        calc _ = 144 * C / k * ((2 + s) * Real.exp (-s)) := by field_simp
          _ ≤ _ := hs
      _ = _ := by ring
  have h3 : dist (q t) q₀ ≤ a / (12 * n) := (abs_le_of_sq_le_sq' h2 (by positivity)).2
  have h4 := dist_triangle_left q₀ γ (q t)
  have h5 : a / (12 * B) / √L = a / (12 * n) := by rw [hn, div_div]; ring_nf
  have h6 : a / (6 * n) = 2 * (a / (12 * n)) := by ring
  rw [h5]
  linarith

end SGF
