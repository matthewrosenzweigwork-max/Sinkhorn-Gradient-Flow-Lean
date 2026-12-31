module
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Equal-weight quadrature for a centred Gaussian (Lemma C.4, `ng:lem:code-quadrature`, line 15878)

For all large `J` there are `J` distinct nodes whose uniform law has the Gaussian moments up to
order `r`: an independent sample, corrected by a small diffeomorphism.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal
namespace SGF.Quad

variable (B : ℝ) (r : ℕ)

/-- the centred Gaussian of variance `B²` -/
noncomputable def gam (B : ℝ) : Measure ℝ := gaussianReal 0 (B ^ 2).toNNReal

instance (B : ℝ) : IsProbabilityMeasure (gam B) := by unfold gam; infer_instance

local notation "γ" => gam B

/-- a sample with distinct points satisfying the strong law for countably many integrable functions -/
lemma exists_sample (hB : 0 < B) {ι : Type*} [Countable ι] (g : ι → ℝ → ℝ) (hg : ∀ i, Measurable (g i))
    (hi : ∀ i, Integrable (g i) γ) :
    ∃ u : ℕ → ℝ, Injective u ∧ ∀ i, Tendsto (fun n : ℕ => (∑ s ∈ Finset.range n, g i (u s)) / n)
      atTop (𝓝 (∫ x, g i x ∂γ)) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (ℕ → ℝ), μ = Measure.infinitePi fun _ => γ := ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hv : ((B ^ 2).toNNReal : ℝ≥0) ≠ 0 := by
    exact (Real.toNNReal_pos.2 (pow_pos hB 2)).ne'
  have : NullSingletonClass (γ) := nullSingletonClass_gaussianReal (μ := 0) hv
  have hind : iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) => ω n) μ := by
    rw [hμ]
    exact iIndepFun_infinitePi (P := fun _ : ℕ => γ) (X := fun _ x => x) fun _ => measurable_id
  have hmp : ∀ n : ℕ, MeasurePreserving (fun ω : ℕ → ℝ => ω n) μ γ := fun n => by
    rw [hμ]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ => γ) n
  have hlaw : ∀ n : ℕ, μ.map (fun ω => ω n) = γ := fun n => (hmp n).map_eq
  have h1 : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n : ℕ => (∑ s ∈ Finset.range n, g i (ω s)) / n) atTop
      (𝓝 (∫ x, g i x ∂γ)) := by
    rw [ae_all_iff]
    intro i
    have hint : ∫ ω, g i (ω 0) ∂μ = ∫ x, g i x ∂γ := by
      rw [← hlaw 0, integral_map (measurable_pi_apply 0).aemeasurable
        (hg i).aestronglyMeasurable]
    have hX0 : Integrable (fun ω : ℕ → ℝ => g i (ω 0)) μ :=
      (hmp 0).integrable_comp_of_integrable (hi i)
    have hpw : Pairwise fun n m => IndepFun (fun ω : ℕ → ℝ => g i (ω n)) (fun ω => g i (ω m)) μ :=
      fun n m h => (hind.indepFun h).comp (hg i) (hg i)
    have hid : ∀ n, IdentDistrib (fun ω : ℕ → ℝ => g i (ω n)) (fun ω => g i (ω 0)) μ μ := by
      intro n
      refine ⟨((hg i).comp (measurable_pi_apply n)).aemeasurable,
        ((hg i).comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
      have e : ∀ m : ℕ, μ.map (fun ω => g i (ω m)) = Measure.map (g i) γ := by
        intro m
        rw [← hlaw m, Measure.map_map (hg i) (measurable_pi_apply m)]
        rfl
      rw [e n, e 0]
    have h := strong_law_ae_real (μ := μ) (fun (n : ℕ) (ω : ℕ → ℝ) => g i (ω n)) hX0 hpw hid
    rw [hint] at h
    exact h
  have h2 : ∀ᵐ ω ∂μ, ∀ n m : ℕ, n ≠ m → ω n ≠ ω m := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro m
    rcases eq_or_ne n m with h | h
    · exact Eventually.of_forall fun _ h' => absurd h h'
    have hpair : μ.map (fun ω => (ω n, ω m)) = (γ).prod γ := by
      have := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply n).aemeasurable
        (measurable_pi_apply m).aemeasurable).1 (hind.indepFun h)
      rwa [hlaw, hlaw] at this
    have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have h0 : ((γ).prod γ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply hD]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_)
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
        ext y; simp [eq_comm]
      simp [this]
    rw [← hpair, Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply m)) hD] at h0
    refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) h0)
    simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hω
    exact hω.2
  obtain ⟨u, hu1, hu2⟩ := (h1.and h2).exists
  exact ⟨u, fun n m h => by_contra fun hne => hu2 n m hne h, hu1⟩

/-! ### the correction fields -/

/-- cutoff, `1` on `[-1,1]`, supported in `[-2,2]` -/
noncomputable def chi : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def bl (l : Fin r) (x : ℝ) : ℝ := ((l : ℝ) + 1) * x ^ (l : ℕ) * chi x

lemma contDiff_bl (l : Fin r) : ContDiff ℝ 2 (bl r l) :=
  (contDiff_const.mul (contDiff_id.pow _)).mul chi.contDiff

lemma bl_supp (l : Fin r) (x : ℝ) (h : 2 ≤ |x|) : bl r l x = 0 := by
  have : chi x = 0 := chi.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  simp [bl, this]

lemma bound_bl : ∃ S : ℝ, 1 ≤ S ∧ ∀ (l : Fin r) (x : ℝ), |bl r l x| ≤ S ∧ |deriv (bl r l) x| ≤ S := by
  have h : ∀ l : Fin r, ∃ S : ℝ, ∀ x, |bl r l x| ≤ S ∧ |deriv (bl r l) x| ≤ S := by
    intro l
    have hc : HasCompactSupport (bl r l) := by
      have : HasCompactSupport (chi : ℝ → ℝ) := chi.hasCompactSupport
      exact this.mul_left
    obtain ⟨S1, h1⟩ := hc.exists_bound_of_continuous (contDiff_bl r l).continuous
    obtain ⟨S2, h2⟩ := hc.deriv.exists_bound_of_continuous
      ((contDiff_bl r l).continuous_deriv (by norm_num))
    exact ⟨max S1 S2, fun x => ⟨(h1 x).trans (le_max_left _ _), (h2 x).trans (le_max_right _ _)⟩⟩
  choose S hS using h
  refine ⟨1 + ∑ l, |S l|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    fun l x => ?_⟩
  have : S l ≤ 1 + ∑ l, |S l| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun l => |S l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans ?_)
    linarith
  exact ⟨(hS l x).1.trans this, (hS l x).2.trans this⟩

noncomputable def Tv (v : Fin r → ℝ) (x : ℝ) : ℝ := x + ∑ l, v l * bl r l x

lemma strictMono_Tv {S : ℝ} (hS : ∀ (l : Fin r) (x : ℝ), |bl r l x| ≤ S ∧ |deriv (bl r l) x| ≤ S)
    (v : Fin r → ℝ) (hv : (r : ℝ) * S * ‖v‖ < 1) : StrictMono (Tv r v) := by
  refine strictMono_of_deriv_pos fun x => ?_
  have h : HasDerivAt (Tv r v) (1 + ∑ l, v l * deriv (bl r l) x) x := by
    refine (hasDerivAt_id x).add (HasDerivAt.fun_sum fun l _ => ?_)
    exact (((contDiff_bl r l).differentiable two_ne_zero) x).hasDerivAt.const_mul _
  rw [h.deriv]
  have : |∑ l, v l * deriv (bl r l) x| ≤ (r : ℝ) * S * ‖v‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ l : Fin r, |v l * deriv (bl r l) x| ≤ S * ‖v‖ := by
      intro l
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hS l x).2 (norm_le_pi_norm v l) (abs_nonneg _)
        ((abs_nonneg _).trans (hS l x).2)
    refine (Finset.sum_le_sum fun l _ => this l).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have := (abs_le.1 this).1
  linarith

/-- the limit Gram matrix is injective -/
lemma gram_injective (hB : 0 < B) (a : Fin r → ℝ)
    (h : ∀ k : Fin r, ∑ l, a l * ∫ x, ((k : ℝ) + 1) * x ^ (k : ℕ) * bl r l x ∂γ = 0) : a = 0 := by
  have hv : ((B ^ 2).toNNReal : ℝ≥0) ≠ 0 := by
    exact (Real.toNNReal_pos.2 (pow_pos hB 2)).ne'
  set q : ℝ → ℝ := fun x => ∑ k : Fin r, a k * (((k : ℝ) + 1) * x ^ (k : ℕ)) with hq
  have hqc : Continuous q := by
    refine continuous_finsetSum _ fun k _ => continuous_const.mul
      (continuous_const.mul (continuous_id.pow _))
  have hfc : ∀ k l : Fin r, Continuous fun x => ((k : ℝ) + 1) * x ^ (k : ℕ) * bl r l x := fun k l =>
    (continuous_const.mul (continuous_id.pow _)).mul (contDiff_bl r l).continuous
  have hfi : ∀ k l : Fin r, Integrable (fun x => ((k : ℝ) + 1) * x ^ (k : ℕ) * bl r l x) γ := by
    intro k l
    refine (hfc k l).integrable_of_hasCompactSupport ?_
    have h1 : HasCompactSupport (bl r l) := by
      have : HasCompactSupport (chi : ℝ → ℝ) := chi.hasCompactSupport
      exact this.mul_left
    exact h1.mul_left
  have hint : ∫ x, q x ^ 2 * chi x ∂γ = 0 := by
    have e : ∀ x, q x ^ 2 * chi x
        = ∑ k : Fin r, a k * ∑ l : Fin r, a l * (((k : ℝ) + 1) * x ^ (k : ℕ) * bl r l x) := by
      intro x
      rw [sq, hq]
      simp only
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by unfold bl; ring
    simp_rw [e]
    rw [integral_finsetSum _ fun k _ => (integrable_finsetSum _ fun l _ =>
      (hfi k l).const_mul _).const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun l _ => (hfi k l).const_mul _]
    simp_rw [integral_const_mul]
    rw [h k, mul_zero]
  have hcont : Continuous fun x => q x ^ 2 * chi x := (hqc.pow 2).mul chi.continuous
  have hnn : ∀ x, 0 ≤ q x ^ 2 * chi x := fun x => mul_nonneg (sq_nonneg _) chi.nonneg
  have hcs : Integrable (fun x => q x ^ 2 * chi x) γ :=
    hcont.integrable_of_hasCompactSupport (chi.hasCompactSupport.mul_left)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hcs).1 hint
  have hvol : (fun x => q x ^ 2 * chi x) =ᵐ[volume] 0 :=
    (show volume ≪ γ from gaussianReal_absolutelyContinuous' 0 hv).ae_eq hae
  have hzero := (hcont.ae_eq_iff_eq volume continuous_const).1 hvol
  have hq0 : ∀ x ∈ Ioo (-1 : ℝ) 1, q x = 0 := by
    intro x hx
    have h1 : chi x = 1 := by
      refine chi.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (abs_lt.2 hx).le
    have := congrFun hzero x
    simp only [h1, mul_one] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  set p : Polynomial ℝ := ∑ k : Fin r, Polynomial.C (a k * ((k : ℝ) + 1)) * Polynomial.X ^ (k : ℕ)
    with hp
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (Set.Infinite.mono ?_ (Ioo_infinite (by norm_num :
      (-1 : ℝ) < 1)))
    intro x hx
    have := hq0 x hx
    simp only [mem_ofPred_eq, Polynomial.IsRoot.def, hp, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← this, hq]
    exact Finset.sum_congr rfl fun k _ => by ring
  funext k
  have := congrArg (fun q => q.coeff (k : ℕ)) hp0
  simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single k (fun l _ hl => by
    rw [ite_eq_right (fun e => hl (Fin.ext e.symm)), mul_zero]) (by simp)] at this
  simp only [ite_true, mul_one, mul_eq_zero] at this
  exact this.resolve_right (by positivity)

end SGF.Quad
