module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Flow.IterMoments
import SinkhornGradientFlow.Empirical.SelfSystem
import SinkhornGradientFlow.Plans.Moments
import SinkhornGradientFlow.Stationary.GaussianAverage
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Averages over a sample

The variance of an average over a sample of size `l`, Chebyshev's inequality for it, and the Gaussian moments of the two samples with a
threshold that does not depend on the target or on the scale (l. 12243–12247 and 12261–12266). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ξ : ℕ → Ω → ℝ} {r : PTwo ℝ}

/-- the average of `f` over a sample has mean `∫ f dr` and variance at most `∫ f² dr / l` -/
theorem sample_average_variance (hξ : ∀ i, HasLaw (ξ i) r.meas Pr) (hi : iIndepFun ξ Pr) {f : ℝ → ℝ} (mf : Measurable f) (hf : MemLp f 2 r.meas) (l : ℕ) [NeZero l] :
    MemLp (fun w => ∫ x, f x ∂(empirical fun i : Fin l => ξ i w).meas) 2 Pr ∧
      ∫ w, (∫ x, f x ∂(empirical fun i : Fin l => ξ i w).meas) ∂Pr = ∫ x, f x ∂r.meas ∧
      Var[fun w => ∫ x, f x ∂(empirical fun i : Fin l => ξ i w).meas; Pr] ≤ (∫ x, f x ^ 2 ∂r.meas) / l := by
  have l0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have m : ∀ i, MemLp (fun w => f (ξ i w)) 2 Pr := fun i => by
    have h := hf
    rw [← (hξ i).map_eq] at h
    exact (memLp_map_measure_iff mf.aestronglyMeasurable (hξ i).aemeasurable).1 h
  have e : (fun w => ∫ x, f x ∂(empirical fun i : Fin l => ξ i w).meas) = fun w => (l : ℝ)⁻¹ * (∑ i : Fin l, fun w => f (ξ i w)) w := by
    funext w; rw [integral_empirical, Finset.sum_apply]
  have ms : MemLp (∑ i : Fin l, fun w => f (ξ i w)) 2 Pr := memLp_finsetSum' _ fun i _ => m i
  have a : ∀ i, ∫ w, f (ξ i w) ∂Pr = ∫ x, f x ∂r.meas := fun i => (hξ i).integral_comp hf.aestronglyMeasurable
  have b : ∀ i, Var[fun w => f (ξ i w); Pr] ≤ ∫ x, f x ^ 2 ∂r.meas := fun i => by
    have h1 := variance_le_expectation_sq (X := fun w => f (ξ i w)) (μ := Pr) (m i).aestronglyMeasurable
    refine h1.trans_eq ?_
    exact (hξ i).integral_comp (f := fun x => f x ^ 2) (hf.aestronglyMeasurable.pow 2)
  have ind : Set.Pairwise (↑(Finset.univ : Finset (Fin l)) : Set (Fin l)) fun (i j : Fin l) => (fun w => f (ξ i w)) ⟂ᵢ[Pr] fun w => f (ξ j w) := fun i _ j _ hij => by
    have h : IndepFun (ξ i) (ξ j) Pr := hi.indepFun (Fin.val_ne_of_ne hij)
    exact h.comp mf mf
  refine ⟨e ▸ ms.const_mul _, ?_, ?_⟩
  · rw [e, integral_const_mul]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum (f := fun (i : Fin l) w => f (ξ i w)) _ fun i _ => (m i).integrable one_le_two, Finset.sum_congr rfl fun (i : Fin l) _ => a i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ l0.ne']
  · rw [e, variance_const_mul, IndepFun.variance_sum (X := fun (i : Fin l) w => f (ξ i w)) (fun i _ => m i) ind]
    have h2 : ∑ i : Fin l, Var[fun w => f (ξ i w); Pr] ≤ l * ∫ x, f x ^ 2 ∂r.meas := by
      refine (Finset.sum_le_sum fun (i : Fin l) _ => b i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ ≤ ((l : ℝ)⁻¹) ^ 2 * (l * ∫ x, f x ^ 2 ∂r.meas) := by gcongr
      _ = _ := by field_simp

/-- **Chebyshev's inequality for an average over a sample** -/
theorem sample_chebyshev (hξ : ∀ i, HasLaw (ξ i) r.meas Pr) (hi : iIndepFun ξ Pr) {f : ℝ → ℝ} (mf : Measurable f) (hf : MemLp f 2 r.meas) (l : ℕ) [NeZero l]
    {t : ℝ} (ht : 0 < t) :
    Pr {w | t ≤ |∫ x, f x ∂(empirical fun i : Fin l => ξ i w).meas - ∫ x, f x ∂r.meas|} ≤ ENNReal.ofReal ((∫ x, f x ^ 2 ∂r.meas) / (l * t ^ 2)) := by
  obtain ⟨m, e, v⟩ := sample_average_variance hξ hi mf hf l
  have h := meas_ge_le_variance_div_sq m ht
  rw [e] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← div_div]
  gcongr

/-- the mean deviation of an average over a sample -/
theorem sample_deviation (hξ : ∀ i, HasLaw (ξ i) r.meas Pr) (hi : iIndepFun ξ Pr) {f : ℝ → ℝ} (mf : Measurable f) (hf : MemLp f 2 r.meas) (l : ℕ) [NeZero l] :
    ∫⁻ w, ENNReal.ofReal |∫ x, f x ∂(empirical fun i : Fin l => ξ i w).meas - ∫ x, f x ∂r.meas| ∂Pr ≤ ENNReal.ofReal √((∫ x, f x ^ 2 ∂r.meas) / l) := by
  obtain ⟨m, e, v⟩ := sample_average_variance hξ hi mf hf l
  set A : Ω → ℝ := fun w => ∫ x, f x ∂(empirical fun i : Fin l => ξ i w).meas with hA
  have m1 : MemLp (fun w => A w - ∫ x, f x ∂r.meas) 2 Pr := m.sub (memLp_const _)
  have h1 : eLpNorm (fun w => A w - ∫ x, f x ∂r.meas) 1 Pr ≤ eLpNorm (fun w => A w - ∫ x, f x ∂r.meas) 2 Pr :=
    eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have h2 : ∫⁻ w, ENNReal.ofReal |A w - ∫ x, f x ∂r.meas| ∂Pr = eLpNorm (fun w => A w - ∫ x, f x ∂r.meas) 1 Pr := by
    rw [eLpNorm_one_eq_lintegral_eNorm m1.aestronglyMeasurable]
    exact lintegral_congr fun w => by rw [← Real.norm_eq_abs, ofReal_norm]
  rw [h2]
  refine h1.trans ?_
  have h3 : Var[A; Pr] = ∫ w, (A w - ∫ x, f x ∂r.meas) ^ 2 ∂Pr := by rw [variance_eq_integral m.aemeasurable, e]
  have h4 := TauCeti.eLpNorm_two_sq_eq_lintegral m1.aestronglyMeasurable
  have h5 : eLpNorm (fun w => A w - ∫ x, f x ∂r.meas) 2 Pr ^ 2 = ENNReal.ofReal Var[A; Pr] := by
    rw [h4, h3, ofReal_integral_eq_lintegral_ofReal m1.integrable_sq (ae_of_all _ fun w => sq_nonneg _)]
    exact lintegral_congr fun w => by rw [← Real.eNorm_of_nonneg (sq_nonneg _), eNorm_pow]
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, h5, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg (integral_nonneg fun x => sq_nonneg _) (Nat.cast_nonneg l))]
  exact ENNReal.ofReal_le_ofReal v

/-- **l. 12261–12266**: Chebyshev's inequality for the Gaussian moment of a sample of size `l` -/
theorem sample_moment {c C : ℝ} (hc : 0 < c) (r : PTwo ℝ) (hr : GaussianMomentLE (2 * c) C r.meas) (Ω : Type) [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, HasLaw (ξ i) r.meas Pr) (hi : iIndepFun ξ Pr)
    (l : ℕ) [NeZero l] :
    Pr {w | 2 * C < ∫ x, Real.exp (c * x ^ 2) ∂(empirical fun i : Fin l => ξ i w).meas} ≤ ENNReal.ofReal (1 / (C * l)) := by
  have hr' : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * c * x ^ 2)) ∂r.meas ≤ ENNReal.ofReal C := by
    refine le_trans (le_of_eq ?_) hr
    simp only [Real.norm_eq_abs, sq_abs]
  have C1 : 1 ≤ C := by
    have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal C := by
      refine le_trans ?_ hr'
      calc ENNReal.ofReal 1 = ∫⁻ _ : ℝ, ENNReal.ofReal 1 ∂r.meas := by simp
        _ ≤ _ := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    by_contra! h2
    exact absurd h1 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 h2))
  have C0 : 0 < C := by linarith
  have mf : Measurable fun x : ℝ => Real.exp (c * x ^ 2) := by fun_prop
  have sq : ∀ x : ℝ, Real.exp (c * x ^ 2) ^ 2 = Real.exp (2 * c * x ^ 2) := fun x => by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have i2 : Integrable (fun x : ℝ => Real.exp (2 * c * x ^ 2)) r.meas :=
    ⟨by fun_prop, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)]
      exact hr'.trans_lt ENNReal.ofReal_lt_top⟩
  have hf : MemLp (fun x : ℝ => Real.exp (c * x ^ 2)) 2 r.meas := (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).2 (by simpa only [sq] using i2)
  have M2 : ∫ x : ℝ, Real.exp (c * x ^ 2) ^ 2 ∂r.meas ≤ C := by
    simp only [sq]
    rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun x => (Real.exp_pos _).le)] at hr'
    exact (ENNReal.ofReal_le_ofReal_iff C0.le).1 hr'
  have M1 : ∫ x : ℝ, Real.exp (c * x ^ 2) ∂r.meas ≤ C := by
    refine le_trans (integral_mono (hf.integrable one_le_two) hf.integrable_sq fun x => ?_) M2
    have : 1 ≤ Real.exp (c * x ^ 2) := Real.one_le_exp (by positivity)
    simp only
    nlinarith
  have l0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  refine (measure_mono fun w hw => ?_).trans ((sample_chebyshev hξ hi mf hf l C0).trans (ENNReal.ofReal_le_ofReal ?_))
  · have hw : 2 * C < ∫ x, Real.exp (c * x ^ 2) ∂(empirical fun i : Fin l => ξ i w).meas := hw
    refine le_trans ?_ (le_abs_self (∫ x, Real.exp (c * x ^ 2) ∂(empirical fun i : Fin l => ξ i w).meas - ∫ x, Real.exp (c * x ^ 2) ∂r.meas))
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right M2 (mul_pos C0 l0).le]

/-- the Gaussian moment of a rescaled sample, in the original units -/
theorem integral_exp_sq_rescaled {l : ℕ} [NeZero l] (x : Fin l → ℝ) (c : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ y, Real.exp (c * τ ^ 2 * y ^ 2) ∂(empirical fun i => x i / τ).meas = ∫ y, Real.exp (c * y ^ 2) ∂(empirical x).meas := by
  rw [integral_empirical, integral_empirical]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; field_simp

/-- **l. 12243–12247**: the Gaussian moments of both samples in rescaled units, the first clause of `sampling_event`. The threshold depends on
`δ` only: not on `τ` or on the target -/
theorem sample_gaussian_moments : ∃ c C : ℝ, 0 < c ∧ ∀ δ > 0, ∃ n₀ : ℕ, ∀ τ : ℝ, 0 < τ → ∀ (U : ℝ → ℝ) (p γ : PTwo ℝ), IsRankTarget U p →
    γ.meas = gaussianReal 0 1 → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ),
      IsSampling Pr γ p ξ ζ → ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
        Pr {w | ¬ (∫ x, Real.exp (c * τ ^ 2 * x ^ 2) ∂(empirical fun i : Fin N => ξ i w / τ).meas +
          ∫ y, Real.exp (c * τ ^ 2 * y ^ 2) ∂(empirical fun j : Fin M => ζ j w / τ).meas ≤ C)} ≤ ENNReal.ofReal δ := by
  obtain ⟨cp, Cp, hcp, Hp⟩ := target_gaussian
  have hi : Integrable (fun x : ℝ => Real.exp (1 / 4 * x ^ 2)) (gaussianReal 0 1) :=
    (integrable_exp_sq_gaussianReal (κ := 1 / 2) (by norm_num)).congr (ae_of_all _ fun x => by ring_nf)
  set c : ℝ := min cp (1 / 4) / 2 with hc
  have c0 : 0 < c := by positivity
  set C : ℝ := max (max Cp (∫ x, Real.exp (1 / 4 * x ^ 2) ∂gaussianReal 0 1)) 1 with hC
  have C1 : 1 ≤ C := le_max_right _ _
  have mono : ∀ (r : Measure ℝ) (a C' : ℝ), 2 * c ≤ a → C' ≤ C → GaussianMomentLE a C' r → GaussianMomentLE (2 * c) C r := fun r a C' ha hC' h =>
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ha (sq_nonneg _)))).trans (h.trans (ENNReal.ofReal_le_ofReal hC'))
  have cc : 2 * c = min cp (1 / 4) := by rw [hc]; ring
  refine ⟨c, 4 * C, c0, fun δ hδ => ?_⟩
  obtain ⟨n₀, hn⟩ := exists_nat_ge (2 / δ)
  refine ⟨n₀, fun τ hτ U p γ hU hγ Ω _ Pr _ ξ ζ hs N M _ _ hN hM => ?_⟩
  have mp : GaussianMomentLE (2 * c) C p.meas := mono _ cp Cp (cc.trans_le (min_le_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)) (Hp U p hU).2
  have mγ : GaussianMomentLE (2 * c) C γ.meas := by
    refine mono _ (1 / 4) _ (cc.trans_le (min_le_right _ _)) ((le_max_right _ _).trans (le_max_left _ _)) ?_
    rw [GaussianMomentLE, hγ]; simp only [Real.norm_eq_abs, sq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have big : ∀ (l : ℕ) [NeZero l], n₀ ≤ l → ENNReal.ofReal (1 / (C * l)) ≤ ENNReal.ofReal (δ / 2) := fun l _ hl => by
    refine ENNReal.ofReal_le_ofReal ?_
    have l0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    have h1 : 2 / δ ≤ l := hn.trans (by exact_mod_cast hl)
    rw [div_le_iff₀ hδ] at h1
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_le_mul_of_nonneg_right C1 (mul_pos hδ l0).le]
  have a1 := (sample_moment c0 γ mγ Ω Pr ξ hs.hasLaw_init hs.iIndep_init N).trans (big N hN)
  have a2 := (sample_moment c0 p mp Ω Pr ζ hs.hasLaw_target hs.iIndep_target M).trans (big M hM)
  refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans ((add_le_add a1 a2).trans_eq ?_))
  · by_contra hcon
    simp only [mem_union, not_or, notMem_ofPred_iff, not_lt] at hcon
    refine hw ?_
    rw [integral_exp_sq_rescaled (fun i : Fin N => ξ i w) c hτ, integral_exp_sq_rescaled (fun j : Fin M => ζ j w) c hτ]
    linarith [hcon.1, hcon.2]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end SGF.IterationText
