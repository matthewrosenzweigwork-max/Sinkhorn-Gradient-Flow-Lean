module
public import SinkhornGradientFlow.Linear.Parts
public import SinkhornGradientFlow.Functional.StronglyLogConcave
public import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # The space `𝒢_p`

Gradients of test functions are dense in it, it contains the gradients of smooth functions of finite energy (l. 5168–5175), and its
dimension is infinite (l. 5272–5279). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ}

instance instCompleteSpaceGradientFields (p : PTwo V) : CompleteSpace (GradientFields p) :=
  (Submodule.isClosed_topologicalClosure (Submodule.span ℝ {H : Lp V 2 p.meas | ∃ φ : V → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    H =ᵐ[p.meas] gradient φ})).completeSpace_coe

/-- a test function -/
def IsTest (φ : V → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

theorem IsTest.memLp {φ : V → ℝ} (h : IsTest φ) (p : PTwo V) : MemLp (gradient φ) 2 p.meas :=
  (continuous_gradient (h.1.of_le (by exact WithTop.coe_le_coe.2 le_top))).memLp_of_hasCompactSupport (hasCompactSupport_gradient h.2)

/-- the gradient of a test function as an element of `𝒢_p` -/
def IsTest.field {φ : V → ℝ} (h : IsTest φ) (p : PTwo V) : GradientFields p :=
  ⟨(h.memLp p).toLp, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, h.1, h.2, (h.memLp p).coeFn_toLp⟩)⟩

theorem IsTest.coeFn_field {φ : V → ℝ} (h : IsTest φ) (p : PTwo V) : (h.field p).toLp =ᵐ[p.meas] gradient φ := (h.memLp p).coeFn_toLp

theorem gradient_add_smul {φ ψ : V → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) (c : ℝ) :
    IsTest (fun x => φ x + c * ψ x) ∧ gradient (fun x => φ x + c * ψ x) = fun x => gradient φ x + c • gradient ψ x := by
  refine ⟨⟨hφ.1.add (contDiff_const.mul hψ.1), hφ.2.add hψ.2.mul_left⟩, funext fun x => ?_⟩
  have h1 := (hφ.1.differentiable (by simp) x).hasFDerivAt
  have h2 := (hψ.1.differentiable (by simp) x).hasFDerivAt
  have h3 : fderiv ℝ (fun x => φ x + c * ψ x) x = _ := (h1.add (h2.const_mul c)).fderiv
  rw [gradient, h3, map_add, map_smul]; rfl

/-- **test gradients are dense in `𝒢_p`** -/
theorem exists_test_near (H : GradientFields p) {η : ℝ} (hη : 0 < η) : ∃ (φ : V → ℝ) (h : IsTest φ), ‖H - h.field p‖ < η := by
  obtain ⟨H, hH⟩ := H
  obtain ⟨K, hK, hd⟩ := Metric.mem_closure_iff.1 hH η hη
  have h1 : ∃ (φ : V → ℝ) (_ : IsTest φ), K =ᵐ[p.meas] gradient φ := by
    refine Submodule.span_induction (p := fun (K : Lp V 2 p.meas) _ => ∃ (φ : V → ℝ) (_ : IsTest φ), K =ᵐ[p.meas] gradient φ) ?_ ?_ ?_ ?_ hK
    · rintro K ⟨φ, h1, h2, h3⟩; exact ⟨φ, ⟨h1, h2⟩, h3⟩
    · refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero⟩, (Lp.coeFn_zero _ _ _).trans (ae_of_all _ fun x => ?_)⟩
      simp [gradient]
    · rintro K K' - - ⟨φ, h1, h2⟩ ⟨ψ, h3, h4⟩
      obtain ⟨h5, h6⟩ := gradient_add_smul h1 h3 1
      refine ⟨_, h5, ?_⟩
      rw [h6]
      filter_upwards [Lp.coeFn_add K K', h2, h4] with x h7 h8 h9
      rw [h7, Pi.add_apply, h8, h9, one_smul]
    · rintro c K - ⟨φ, h1, h2⟩
      obtain ⟨h5, h6⟩ := gradient_add_smul (φ := fun _ => 0) (ψ := φ) ⟨contDiff_const, HasCompactSupport.zero⟩ h1 c
      refine ⟨_, h5, ?_⟩
      rw [h6]
      filter_upwards [Lp.coeFn_smul c K, h2] with x h7 h8
      rw [h7, Pi.smul_apply, h8]; simp [gradient]
  obtain ⟨φ, hφ, h2⟩ := h1
  refine ⟨φ, hφ, ?_⟩
  have h3 : K = (hφ.memLp p).toLp := Lp.ext (h2.trans (hφ.memLp p).coeFn_toLp.symm)
  rw [dist_eq_norm, h3] at hd
  exact hd

/-- a field of `𝒢_p` orthogonal to all test gradients vanishes -/
theorem eq_zero_of_inner_test (H : GradientFields p) (h : ∀ (φ : V → ℝ) (hφ : IsTest φ), ⟪H, hφ.field p⟫ = 0) : H = 0 := by
  by_contra h0
  have h1 : 0 < ‖H‖ := norm_pos_iff.2 h0
  obtain ⟨φ, hφ, h2⟩ := exists_test_near H h1
  have h3 : ‖H‖ ^ 2 = ⟪H, H - hφ.field p⟫ := by rw [inner_sub_right, h φ hφ, sub_zero, real_inner_self_eq_norm_sq]
  have h4 := real_inner_le_norm H (H - hφ.field p)
  nlinarith

theorem inner_eq_integral (H K : GradientFields p) : ⟪H, K⟫ = ∫ x, ⟪H.toLp x, K.toLp x⟫ ∂p.meas := L2.inner_def H.toLp K.toLp

theorem norm_toLp_eq (H : GradientFields p) : ‖H.toLp‖ = ‖H‖ := rfl

/-- **cutoffs**: the gradient of a smooth function of finite energy belongs to `𝒢_p` -/
theorem mem_gradientSpace {v : V → ℝ} (hv : ContDiff ℝ ∞ v) (h1 : MemLp v 2 p.meas) (h2 : MemLp (gradient v) 2 p.meas) :
    h2.toLp ∈ gradientSpace p := by
  let f : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  have hf : ContDiff ℝ ∞ (f : V → ℝ) := f.contDiff
  have hfc : HasCompactSupport (f : V → ℝ) := f.hasCompactSupport
  obtain ⟨C, hC⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support (hfc.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with ha
  have ha0 : ∀ n, 0 < a n := fun n => by positivity
  have ha1 : ∀ n, a n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hat : Tendsto a atTop (𝓝 0) := by simpa [ha] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  set φ : ℕ → V → ℝ := fun n x => f (a n • x) * v x with hφ
  have hφt : ∀ n, IsTest (φ n) := fun n => by
    refine ⟨(hf.comp (contDiff_const_smul (a n))).mul hv, HasCompactSupport.mul_right ?_⟩
    exact hfc.comp_smul (ha0 n).ne'
  have hg : ∀ n x, gradient (φ n) x = f (a n • x) • gradient v x + (v x * a n) • gradient f (a n • x) := fun n x => by
    have h3 := ((hf.differentiable (by simp) (a n • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (a n))).mul
      (hv.differentiable (by simp) x).hasFDerivAt
    have h4 : fderiv ℝ (φ n) x = _ := h3.fderiv
    refine ext_inner_left ℝ fun w => ?_
    simp only [inner_add_right, real_inner_smul_right, inner_gradient, h4]
    simp
    ring
  -- convergence in `L²`
  have hlim : Tendsto (fun n => eLpNorm (gradient (φ n) - gradient v) 2 p.meas) atTop (𝓝 0) := by
    have hb : MemLp (fun x => ‖gradient v x‖ + C * ‖v x‖) 2 p.meas := h2.norm.add (h1.norm.const_mul C)
    refine tendsto_eLpNorm_sub_of_ae_tendsto (by simp) (Eventually.of_forall fun n => ((hφt n).memLp p).aestronglyMeasurable) hb (C := 1)
      (Eventually.of_forall fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_of_nonneg (by positivity), hg]
      have e : f (a n • x) • gradient v x + (v x * a n) • gradient f (a n • x) - gradient v x =
          (f (a n • x) - 1) • gradient v x + (v x * a n) • gradient f (a n • x) := by rw [sub_smul, one_smul]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [f.nonneg (x := a n • x), f.le_one (x := a n • x)]
      · rw [norm_smul, norm_mul, norm_gradient_eq, Real.norm_of_nonneg (ha0 n).le]
        have h3 := hC (a n • x)
        have h4 : ‖v x‖ * a n ≤ ‖v x‖ := mul_le_of_le_one_right (norm_nonneg _) (ha1 n)
        calc _ ≤ ‖v x‖ * C := mul_le_mul h4 h3 (norm_nonneg _) (norm_nonneg _)
          _ = _ := mul_comm _ _
    · have h3 : Tendsto (fun n => a n • x) atTop (𝓝 0) := by simpa using hat.smul_const x
      have h4 : Tendsto (fun n => f (a n • x)) atTop (𝓝 1) := by
        have := (hf.continuous.tendsto 0).comp h3
        rwa [f.one_of_mem_closedBall (Metric.mem_closedBall_self (by exact zero_le_one))] at this
      have h5 : Tendsto (fun n => (v x * a n) • gradient f (a n • x)) atTop (𝓝 0) := by
        have h6 : Continuous (gradient (f : V → ℝ)) := continuous_gradient (hf.of_le (by exact WithTop.coe_le_coe.2 le_top))
        have := (hat.const_mul (v x)).smul ((h6.tendsto 0).comp h3)
        simpa using this
      simp only [hg]
      simpa using (h4.smul_const (gradient v x)).add h5
  refine mem_closure_of_tendsto ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (hφt n).memLp p) _ h2).2 hlim) (Eventually.of_forall fun n => ?_)
  exact Submodule.subset_span ⟨φ n, (hφt n).1, (hφt n).2, ((hφt n).memLp p).coeFn_toLp⟩

/-- **`𝒢_p` has infinite dimension** -/
theorem not_finiteDimensional [Nontrivial V] (hm : 0 < m) (hp : IsStronglyLogConcave m p) : ¬ FiniteDimensional ℝ (GradientFields p) := by
  intro hfin
  obtain ⟨e, he⟩ := exists_norm_eq V (zero_le_one' ℝ)
  -- bumps with disjoint supports
  let f : ∀ n : ℕ, ContDiffBump ((4 * n : ℝ) • e) := fun n => ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hf : ∀ n, IsTest (f n : V → ℝ) := fun n => ⟨(f n).contDiff, (f n).hasCompactSupport⟩
  have hc : ∀ n, Continuous (gradient (f n : V → ℝ)) := fun n =>
    continuous_gradient ((hf n).1.of_le (by exact WithTop.coe_le_coe.2 le_top))
  have hsupp : ∀ n x, gradient (f n : V → ℝ) x ≠ 0 → dist x ((4 * n : ℝ) • e) ≤ 1 := fun n x hx => by
    have h1 : x ∈ tsupport (f n : V → ℝ) := tsupport_fderiv_subset ℝ (subset_tsupport _ fun h => hx (by
      rw [← norm_eq_zero, norm_gradient_eq, h, norm_zero]))
    rwa [(f n).tsupport_eq] at h1
  have horth : Pairwise fun i j => ⟪(hf i).field p, (hf j).field p⟫ = 0 := fun i j hij => by
    beta_reduce
    rw [inner_eq_integral]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(hf i).coeFn_field p, (hf j).coeFn_field p] with x h1 h2
    rw [h1, h2]
    by_contra h3
    have h4 := hsupp i x fun h => h3 (by rw [h]; exact inner_zero_left _)
    have h5 := hsupp j x fun h => h3 (by rw [h]; exact inner_zero_right _)
    have h6 : dist ((4 * i : ℝ) • e) ((4 * j : ℝ) • e) ≤ 2 := by
      have := dist_triangle_left ((4 * i : ℝ) • e) ((4 * j : ℝ) • e) x
      linarith
    rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, ← mul_sub, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h6
    have h7 : (1 : ℝ) ≤ ‖(i : ℝ) - j‖ := by
      rw [Real.norm_eq_abs]
      have h8 : (i : ℤ) - j ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs h8
    linarith
  have hne : ∀ n, (hf n).field p ≠ 0 := fun n h => by
    have h1 : gradient (f n : V → ℝ) =ᵐ[p.meas] 0 := by
      refine ((hf n).coeFn_field p).symm.trans ?_
      rw [h]; exact Lp.coeFn_zero _ _ _
    have h2 : gradient (f n : V → ℝ) = 0 :=
      (Continuous.ae_eq_iff_eq volume (hc n) continuous_const).1 ((hp.volume_absolutelyContinuous hm).ae_eq h1)
    have h3 : ∀ x, fderiv ℝ (f n : V → ℝ) x = 0 := fun x => by
      rw [← norm_eq_zero, ← norm_gradient_eq, h2]; simp
    have h4 := is_const_of_fderiv_eq_zero ((hf n).1.differentiable (by simp)) h3 ((4 * n : ℝ) • e) ((4 * n : ℝ) • e + (2 : ℝ) • e)
    rw [(f n).one_of_mem_closedBall (Metric.mem_closedBall_self (f n).rIn_pos.le), (f n).zero_of_le_dist] at h4
    · exact one_ne_zero h4
    · rw [dist_self_add_left, norm_smul, he]; norm_num
  have h1 := linearIndependent_of_ne_zero_of_inner_eq_zero hne horth
  have h2 : Finite ℕ := h1.finite
  exact _root_.not_finite ℕ

end SGF.Lin
