module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-! # The inverse of a small displacement with compact support

Manuscript, lines 5392–5393: the inverse maps of `y ↦ y + δ J(y)` converge to the identity in `C²` and agree with it off a fixed compact set.

The parameter is cut off, `δ ↦ χ(δ)` with `χ(δ) = δ` for small `δ`, so that the inverse `T(δ, z)` exists for all `δ` and is smooth in both variables
together. Everything that is smooth in `(δ, z)` and does not depend on `δ` for `z` outside a compact set then converges uniformly with all derivatives
in `z`. -/

public section
open Filter Topology Set
open scoped NNReal ContDiff
noncomputable section
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- the derivatives in the second variable of a jointly smooth map are jointly continuous -/
theorem continuous_iteratedFDeriv_partial {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ × V → W} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    Continuous fun w : ℝ × V => iteratedFDeriv ℝ k (fun z => g (w.1, z)) w.2 := by
  have e : ∀ w : ℝ × V, iteratedFDeriv ℝ k (fun z => g (w.1, z)) w.2 =
      (ContinuousMultilinearMap.compContinuousLinearMapL (F := W) (fun _ : Fin k => ContinuousLinearMap.inr ℝ ℝ V)) (iteratedFDeriv ℝ k g w) := fun w => by
    have h1 : ContDiff ℝ ∞ fun u : ℝ × V => g ((w.1, 0) + u) := hg.comp (contDiff_const.add contDiff_id)
    have h2 := (ContinuousLinearMap.inr ℝ ℝ V).iteratedFDeriv_comp_right h1 w.2 (i := k) (by exact_mod_cast le_top)
    rw [iteratedFDeriv_comp_add_left] at h2
    have e1 : (fun u : ℝ × V => g ((w.1, 0) + u)) ∘ ContinuousLinearMap.inr ℝ ℝ V = fun z => g (w.1, z) := by funext z; simp
    have e2 : ((w.1, 0) : ℝ × V) + ContinuousLinearMap.inr ℝ ℝ V w.2 = w := by simp
    rw [e1, e2] at h2
    exact h2
  rw [funext e]
  exact (ContinuousLinearMap.continuous _).comp (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))

omit [FiniteDimensional ℝ V] in
/-- **uniform convergence of the derivatives**: if `g(δ, z)` is jointly smooth and does not depend on `δ` for `z` outside the compact set `K` then all derivatives in `z`
converge uniformly as `δ → 0` -/
theorem iteratedFDeriv_partial_close {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ × V → W} (hg : ContDiff ℝ ∞ g) {K : Set V}
    (hK : IsCompact K) (hout : ∀ δ, ∀ z ∉ K, g (δ, z) = g (0, z)) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, |δ| < δ₁ → ∀ z,
      ‖iteratedFDeriv ℝ k (fun z => g (δ, z)) z - iteratedFDeriv ℝ k (fun z => g (0, z)) z‖ ≤ η := by
  have c := continuous_iteratedFDeriv_partial hg k
  have c0 : Continuous fun w : ℝ × V => iteratedFDeriv ℝ k (fun z => g (0, z)) w.2 :=
    c.comp (f := fun w : ℝ × V => ((0 : ℝ), w.2)) (by fun_prop)
  have h : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ K, ‖iteratedFDeriv ℝ k (fun z => g (δ, z)) z - iteratedFDeriv ℝ k (fun z => g (0, z)) z‖ < η := by
    refine hK.eventually_forall_of_forall_eventually (P := fun δ z => ‖iteratedFDeriv ℝ k (fun z => g (δ, z)) z - iteratedFDeriv ℝ k (fun z => g (0, z)) z‖ < η)
      fun z _ => ?_
    refine ((c.sub c0).norm.tendsto ((0 : ℝ), z)).eventually_lt_const ?_
    simpa using hη
  obtain ⟨δ₁, h1, h2⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ₁, h1, fun δ hδ z => ?_⟩
  by_cases hz : z ∈ K
  · exact (h2 (by simpa using hδ) z hz).le
  · have e : (fun z => g (δ, z)) =ᶠ[𝓝 z] fun z => g (0, z) :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hz) fun y hy => hout δ y hy
    rw [e.iteratedFDeriv ℝ k |>.eq_of_nhds, sub_self, norm_zero]
    exact hη.le

/-- the inverse of the displacement with a parameter that is cut off -/
theorem exists_displacement_inverse {J : V → V} (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    ∃ (χ : ℝ → ℝ) (T : ℝ × V → V), ContDiff ℝ ∞ χ ∧ χ 0 = 0 ∧ (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, |δ| < δ₀ → χ δ = δ) ∧ ContDiff ℝ ∞ T ∧
      (∀ δ y, T (δ, y + χ δ • J y) = y) ∧ (∀ δ z, T (δ, z) + χ δ • J (T (δ, z)) = z) ∧ (∀ δ, ∀ z ∉ tsupport J, T (δ, z) = z) ∧
      ∀ δ y, 0 < LinearMap.det ((ContinuousLinearMap.id ℝ V + χ δ • fderiv ℝ J y : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hJc hJ (by simp)
  have dJ : Differentiable ℝ J := hJ.differentiable (by simp)
  have K0 : (0 : ℝ) ≤ K := NNReal.coe_nonneg K
  -- the cut-off of the parameter
  let b : ContDiffBump (0 : ℝ) := ⟨1 / (4 * (K + 1)), 1 / (2 * (K + 1)), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [K0]⟩
  set χ : ℝ → ℝ := fun δ => δ * b δ with hχ
  have cχ : ContDiff ℝ ∞ χ := contDiff_id.mul b.contDiff
  have hsmall : ∀ δ, |χ δ| * K ≤ 1 / 2 := fun δ => by
    by_cases h : |δ| < 1 / (2 * (K + 1))
    · have h1 : |χ δ| ≤ |δ| := by
        rw [hχ, abs_mul, abs_of_nonneg b.nonneg]; exact mul_le_of_le_one_right (abs_nonneg _) b.le_one
      rw [lt_div_iff₀ (by positivity)] at h
      nlinarith [abs_nonneg δ, abs_nonneg (χ δ), mul_le_mul_of_nonneg_right h1 K0]
    · have h1 : b δ = 0 := b.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact not_lt.1 h)
      rw [hχ]; dsimp only; rw [h1]; simp
  have hinj : ∀ δ y y', y + χ δ • J y = y' + χ δ • J y' → y = y' := fun δ y y' h => by
    have h1 : y - y' = χ δ • (J y' - J y) := by rw [smul_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
    have h2 : ‖y - y'‖ ≤ |χ δ| * (K * ‖y - y'‖) := by
      conv_lhs => rw [h1, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [norm_sub_rev y y']; exact hK.norm_sub_le y' y
    rw [← sub_eq_zero, ← norm_eq_zero]
    nlinarith [norm_nonneg (y - y'), mul_le_mul_of_nonneg_right (hsmall δ) (norm_nonneg (y - y'))]
  have hlin : ∀ δ y v, v + χ δ • fderiv ℝ J y v = 0 → v = 0 := fun δ y v h => by
    have h1 : ‖fderiv ℝ J y v‖ ≤ K * ‖v‖ := (fderiv ℝ J y).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hK) v
    have h2 : ‖v‖ ≤ |χ δ| * (K * ‖v‖) := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_right (hsmall δ) (norm_nonneg v)]
  -- the inverse exists, by contraction
  have hex : ∀ w : ℝ × V, ∃ y, y + χ w.1 • J y = w.2 := fun w => by
    have hc : ContractingWith ⟨|χ w.1| * K, by positivity⟩ fun y => w.2 - χ w.1 • J y := by
      refine ⟨NNReal.coe_lt_coe.1 (by change |χ w.1| * K < 1; linarith [hsmall w.1]), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev x y]
      change _ ≤ |χ w.1| * K * _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK.norm_sub_le y x) (abs_nonneg _)
    have h : w.2 - χ w.1 • J (hc.fixedPoint _) = hc.fixedPoint _ := hc.fixedPoint_isFixedPt
    exact ⟨hc.fixedPoint _, (sub_eq_iff_eq_add.1 h).symm⟩
  choose T hT using hex
  have hT' : ∀ δ y, T (δ, y + χ δ • J y) = y := fun δ y => hinj δ _ _ (hT (δ, y + χ δ • J y))
  -- the inverse is smooth in both variables together, by the inverse function theorem for `(δ, y) ↦ (δ, y + χ(δ) J(y))`
  have cT : ContDiff ℝ ∞ T := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    set Ψ : ℝ × V → ℝ × V := fun u => (u.1, u.2 + χ u.1 • J u.2) with hΨ
    have cΨ : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk (contDiff_snd.add ((cχ.comp contDiff_fst).smul (hJ.comp contDiff_snd)))
    set a : ℝ × V := (w.1, T w) with ha
    have hΨa : Ψ a = w := Prod.ext rfl (hT w)
    have d : HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ ℝ V).prod (ContinuousLinearMap.snd ℝ ℝ V +
        (χ a.1 • (fderiv ℝ J a.2).comp (ContinuousLinearMap.snd ℝ ℝ V) + ((fderiv ℝ χ a.1).comp (ContinuousLinearMap.fst ℝ ℝ V)).smulRight (J a.2)))) a := by
      have d1 : HasFDerivAt (fun u : ℝ × V => χ u.1) ((fderiv ℝ χ a.1).comp (ContinuousLinearMap.fst ℝ ℝ V)) a :=
        ((cχ.differentiable (by simp)) a.1).hasFDerivAt.comp a hasFDerivAt_fst
      have d2 : HasFDerivAt (fun u : ℝ × V => J u.2) ((fderiv ℝ J a.2).comp (ContinuousLinearMap.snd ℝ ℝ V)) a :=
        (dJ a.2).hasFDerivAt.comp a hasFDerivAt_snd
      exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (d1.smul d2))
    set D := (ContinuousLinearMap.fst ℝ ℝ V).prod (ContinuousLinearMap.snd ℝ ℝ V +
        (χ a.1 • (fderiv ℝ J a.2).comp (ContinuousLinearMap.snd ℝ ℝ V) + ((fderiv ℝ χ a.1).comp (ContinuousLinearMap.fst ℝ ℝ V)).smulRight (J a.2))) with hD
    have Dinj : Function.Injective (D : ℝ × V →ₗ[ℝ] ℝ × V) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨s, v⟩ h
      have h1 : s = 0 := congrArg Prod.fst h
      have h2 : v + (χ a.1 • fderiv ℝ J a.2 v + (fderiv ℝ χ a.1 s) • J a.2) = 0 := congrArg Prod.snd h
      subst h1
      rw [map_zero, zero_smul, add_zero] at h2
      rw [hlin _ _ _ h2]; rfl
    set e : (ℝ × V) ≃L[ℝ] ℝ × V := (LinearEquiv.ofInjectiveEndo (D : ℝ × V →ₗ[ℝ] ℝ × V) Dinj).toContinuousLinearEquiv with he
    have de : HasFDerivAt Ψ (e : ℝ × V →L[ℝ] ℝ × V) a := by
      have : (e : ℝ × V →L[ℝ] ℝ × V) = D := by ext u <;> rfl
      rw [this]; exact d
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have c1 := cΨ.contDiffAt.to_localInverse de hn
    have r1 : ∀ᶠ u in 𝓝 (Ψ a), Ψ (cΨ.contDiffAt.localInverse de hn u) = u := (cΨ.contDiffAt.hasStrictFDerivAt de hn).eventually_right_inverse
    rw [hΨa] at c1 r1
    refine (contDiff_snd.contDiffAt.comp w c1).congr_of_eventuallyEq ?_
    filter_upwards [r1] with u hu
    set v := cΨ.contDiffAt.localInverse de hn u
    have h1 : (Ψ v).1 = u.1 := by rw [hu]
    have h2 : (Ψ v).2 = u.2 := by rw [hu]
    change v.1 = u.1 at h1
    change v.2 + χ v.1 • J v.2 = u.2 at h2
    rw [h1] at h2
    exact hinj u.1 _ _ ((hT u).trans h2.symm)
  refine ⟨χ, T, cχ, by simp [hχ], ⟨1 / (4 * (K + 1)), by positivity, fun δ hδ => ?_⟩, cT, hT', fun δ z => hT (δ, z), fun δ z hz => ?_, ?_⟩
  · rw [hχ]; dsimp only; rw [b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hδ.le), mul_one]
  · have h := hT' δ z
    rwa [image_eq_zero_of_notMem_tsupport hz, smul_zero, add_zero] at h
  -- the determinant has no zero on the connected set `ℝ × V` and equals one at the origin
  · set F : ℝ × V → ℝ := fun w => LinearMap.det ((ContinuousLinearMap.id ℝ V + χ w.1 • fderiv ℝ J w.2 : V →L[ℝ] V) : V →ₗ[ℝ] V) with hF
    have cF : Continuous F := by
      refine ContinuousLinearMap.continuous_det.comp (continuous_const.add ((cχ.continuous.comp continuous_fst).smul ?_))
      exact (hJ.continuous_fderiv (by simp)).comp continuous_snd
    have nF : ∀ w, F w ≠ 0 := fun w h => by
      obtain ⟨v, hv, h1⟩ := (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' |> (Submodule.ne_bot_iff _).1
      exact h1 (hlin w.1 w.2 v hv)
    intro δ y
    by_contra h
    have h0 : F (0, 0) = 1 := by simp [hF, hχ]
    obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ (δ, y)) (mem_univ ((0 : ℝ), (0 : V))) cF.continuousOn
      ⟨not_lt.1 h, by rw [h0]; norm_num⟩
    exact nF w hw

/-- **l. 5392–5393**: the inverse maps `S δ` of `y ↦ y + δ J(y)` converge to the identity in `C²` and agree with it off the support of `J` -/
theorem inverse_displacement {J : V → V} (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ S : ℝ → V → V,
      (∀ δ : ℝ, |δ| < δ₀ → ContDiff ℝ ∞ (S δ) ∧ (∀ y, S δ (y + δ • J y) = y) ∧ (∀ z, S δ z + δ • J (S δ z) = z) ∧ ∀ z ∉ tsupport J, S δ z = z) ∧
      ∀ k ≤ 2, ∀ η : ℝ, 0 < η → ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, |δ| < δ₁ → ∀ z, ‖iteratedFDeriv ℝ k (fun z => S δ z - z) z‖ ≤ η := by
  obtain ⟨χ, T, -, h0, ⟨δ₀, hδ₀, h1⟩, cT, a1, a2, a3, -⟩ := exists_displacement_inverse hJ hJc
  refine ⟨δ₀, hδ₀, fun δ z => T (δ, z), fun δ hδ => ⟨cT.comp (contDiff_const.prodMk contDiff_id), fun y => ?_, fun z => ?_, a3 δ⟩, fun k _ η hη => ?_⟩
  · simpa only [h1 δ hδ] using a1 δ y
  · simpa only [h1 δ hδ] using a2 δ z
  · have t0 : ∀ z, T (0, z) = z := fun z => by simpa [h0] using a2 0 z
    obtain ⟨δ₁, h2, h3⟩ := iteratedFDeriv_partial_close (g := fun w : ℝ × V => T w - w.2) (cT.sub contDiff_snd) hJc
      (fun δ z hz => by dsimp only; rw [a3 δ z hz, t0]) k hη
    refine ⟨δ₁, h2, fun δ hδ z => ?_⟩
    have h4 := h3 δ hδ z
    have e : (fun z : V => T (0, z) - z) = fun _ => 0 := by funext z; rw [t0, sub_self]
    dsimp only at h4
    rw [e] at h4
    have e2 : iteratedFDeriv ℝ k (fun _ : V => (0 : V)) z = 0 := by simp
    rwa [e2, sub_zero] at h4

end SGF.Lin
