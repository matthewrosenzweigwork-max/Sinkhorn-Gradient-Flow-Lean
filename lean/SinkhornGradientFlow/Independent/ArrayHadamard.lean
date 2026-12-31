module

public import SinkhornGradientFlow.Independent.DerivBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Dividing a smooth function by a power of the time variable

A smooth `f(t,z)` with `f = O(t^N)` locally uniformly is `t^N g` with `g` smooth (step 7 of Lemma
`ng:lem:code-array`, line 15969). -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace SGF.CodeArr

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- `(t,z) ↦ (r t, z)` -/
def scaleL (r : ℝ) : ℝ × V →L[ℝ] ℝ × V :=
  (r • ContinuousLinearMap.fst ℝ ℝ V).prod (ContinuousLinearMap.snd ℝ ℝ V)

omit [FiniteDimensional ℝ V] in
lemma scaleL_apply (r : ℝ) (p : ℝ × V) : scaleL r p = (r * p.1, p.2) := rfl

omit [FiniteDimensional ℝ V] in
lemma norm_scaleL_le {r : ℝ} (hr : |r| ≤ 1) : ‖scaleL (V := V) r‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [one_mul, scaleL_apply, Prod.norm_def, Prod.norm_def]
  refine max_le_max ?_ le_rfl
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hr

omit [FiniteDimensional ℝ V] in
lemma continuous_scaleL : Continuous fun r : ℝ => scaleL (V := V) r := by
  have : (fun r : ℝ => scaleL (V := V) r) = fun r =>
      (ContinuousLinearMap.inl ℝ ℝ V).comp (r • ContinuousLinearMap.fst ℝ ℝ V)
        + (ContinuousLinearMap.inr ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ ℝ V) := by
    funext r
    refine ContinuousLinearMap.ext fun p => ?_
    simp [scaleL_apply]
  rw [this]
  fun_prop

/-- the average `∫₀¹ Φ(r t, z) dr` of a smooth function is smooth -/
lemma contDiffOn_average {τ : ℝ} {Φ : ℝ × V → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ (Ioo (-τ) τ ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p => ∫ r : Icc (0 : ℝ) 1, Φ (scaleL (r : ℝ) p)) (Ioo (-τ) τ ×ˢ univ) := by
  set D : Set (ℝ × V) := Ioo (-τ) τ ×ˢ univ with hD
  have oD : IsOpen D := isOpen_Ioo.prod isOpen_univ
  intro p0 hp0
  have h0 : |p0.1| < τ := abs_lt.2 ⟨hp0.1.1, hp0.1.2⟩
  set τ' := (|p0.1| + τ) / 2 with hτ'
  have a : |p0.1| < τ' := by rw [hτ']; linarith
  have b : τ' < τ := by rw [hτ']; linarith
  set R := ‖p0.2‖ + 1 with hR
  set U : Set (ℝ × V) := Ioo (-τ') τ' ×ˢ Metric.ball 0 R with hU
  have oU : IsOpen U := isOpen_Ioo.prod Metric.isOpen_ball
  have p0U : p0 ∈ U := ⟨abs_lt.1 a, by rw [mem_ball_zero_iff, hR]; linarith⟩
  set K : Set (ℝ × V) := Icc (-τ') τ' ×ˢ Metric.closedBall 0 R with hK
  have Kc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have KD : K ⊆ D := fun q hq => ⟨Icc_subset_Ioo (by linarith) b hq.1, mem_univ _⟩
  have mapsU : ∀ r : Icc (0 : ℝ) 1, ∀ p ∈ U, scaleL (r : ℝ) p ∈ K := by
    intro r p hp
    refine ⟨abs_le.1 ?_, Metric.ball_subset_closedBall hp.2⟩
    rw [scaleL_apply, abs_mul, abs_of_nonneg r.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) r.2.2).trans (abs_lt.2 ⟨hp.1.1, hp.1.2⟩).le
  have bd : ∀ i : ℕ, ∃ M : ℝ, ∀ q ∈ K, ‖iteratedFDerivWithin ℝ i Φ D q‖ ≤ M := fun i =>
    Kc.exists_bound_of_continuousOn
      ((hΦ.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) oD.uniqueDiffOn).mono KD)
  choose M hM using bd
  have formula : ∀ (i : ℕ) (r : Icc (0 : ℝ) 1), ∀ p ∈ U,
      iteratedFDeriv ℝ i (fun p => Φ (scaleL (r : ℝ) p)) p
        = (iteratedFDerivWithin ℝ i Φ D (scaleL (r : ℝ) p)).compContinuousLinearMap
          fun _ => scaleL (r : ℝ) := by
    intro i r p hp
    set L := scaleL (V := V) (r : ℝ) with hL
    have o : IsOpen (L ⁻¹' D) := oD.preimage L.continuous
    have pD : L p ∈ D := KD (mapsU r p hp)
    have h := L.iteratedFDerivWithin_comp_right (i := i) hΦ oD.uniqueDiffOn o.uniqueDiffOn pD
      (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen i o (show p ∈ L ⁻¹' D from pD)] at h
    exact h
  have main := SGF.Bnd.integral_contDiffOn (α := Icc (0 : ℝ) 1) (μ := volume) (s := U)
    (f := fun p r => Φ (scaleL (r : ℝ) p)) (b := fun i _ => max (M i) 0) oU
    (fun i => integrable_const _)
    (fun r => by
      have sm : ContDiff ℝ ∞ (fun p : ℝ × V => scaleL (r : ℝ) p) :=
        ContinuousLinearMap.contDiff (scaleL (V := V) (r : ℝ))
      exact hΦ.comp sm.contDiffOn fun p hp => KD (mapsU r p hp))
    (fun i p hp => by
      have e : (fun r : Icc (0 : ℝ) 1 => iteratedFDeriv ℝ i (fun p => Φ (scaleL (r : ℝ) p)) p)
          = fun r : Icc (0 : ℝ) 1 => (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
              (fun _ : Fin i => ℝ × V) (fun _ : Fin i => ℝ × V) ℝ fun _ => scaleL (r : ℝ))
            (iteratedFDerivWithin ℝ i Φ D (scaleL (r : ℝ) p)) := by
        funext r
        rw [formula i r p hp]
        rfl
      rw [e]
      have c1 : Continuous fun r : Icc (0 : ℝ) 1 => scaleL (V := V) (r : ℝ) :=
        continuous_scaleL.comp continuous_subtype_val
      have c2 : Continuous fun r : Icc (0 : ℝ) 1 => iteratedFDerivWithin ℝ i Φ D (scaleL (r : ℝ) p) :=
        (hΦ.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) oD.uniqueDiffOn).comp_continuous
          (c1.clm_apply continuous_const) fun r => KD (mapsU r p hp)
      refine Continuous.aestronglyMeasurable ?_
      exact ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin i => ℝ × V) (fun _ : Fin i => ℝ × V) ℝ).cont.comp
        (continuous_pi fun _ => c1)).clm_apply c2)
    (fun i r p hp => by
      rw [formula i r p hp]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have n1 : ∏ _k : Fin i, ‖scaleL (V := V) (r : ℝ)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
          norm_scaleL_le (by rw [abs_of_nonneg r.2.1]; exact r.2.2)
      exact (mul_le_of_le_one_right (norm_nonneg _) n1).trans
        ((hM i _ (mapsU r p hp)).trans (le_max_left _ _)))
  exact (main.1.contDiffAt (oU.mem_nhds p0U)).contDiffWithinAt

/-- **division by a power of `t`** -/
theorem exists_factor {τ : ℝ} (N : ℕ) : ∀ f : ℝ × V → ℝ, ContDiffOn ℝ ∞ f (Ioo (-τ) τ ×ˢ univ) →
    (∀ p0 ∈ Ioo (-τ) τ ×ˢ (univ : Set V), ∃ C : ℝ, ∀ᶠ p in 𝓝 ((0 : ℝ), p0.2), |f p| ≤ C * |p.1| ^ N) →
    ∃ g : ℝ × V → ℝ, ContDiffOn ℝ ∞ g (Ioo (-τ) τ ×ˢ univ) ∧
      ∀ p ∈ Ioo (-τ) τ ×ˢ (univ : Set V), f p = p.1 ^ N * g p := by
  induction N with
  | zero => exact fun f hf _ => ⟨f, hf, fun p _ => by simp⟩
  | succ N ih =>
    intro f hf hb
    set D : Set (ℝ × V) := Ioo (-τ) τ ×ˢ univ with hD
    have oD : IsOpen D := isOpen_Ioo.prod isOpen_univ
    set Φ : ℝ × V → ℝ := fun q => fderiv ℝ f q (1, 0) with hΦ
    have Φs : ContDiffOn ℝ ∞ Φ D :=
      (hf.fderiv_of_isOpen oD (by norm_num)).clm_apply contDiffOn_const
    set g1 : ℝ × V → ℝ := fun p => ∫ r : Icc (0 : ℝ) 1, Φ (scaleL (r : ℝ) p) with hg1
    have g1s : ContDiffOn ℝ ∞ g1 D := contDiffOn_average Φs
    have memD : ∀ p ∈ D, ∀ r ∈ Icc (0 : ℝ) 1, scaleL r p ∈ D := by
      intro p hp r hr
      refine ⟨abs_lt.1 ?_, mem_univ _⟩
      rw [scaleL_apply, abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans_lt (abs_lt.2 ⟨hp.1.1, hp.1.2⟩)
    have zero : ∀ z : V, (hz : ((0 : ℝ), z) ∈ D) → f (0, z) = 0 := by
      intro z hz
      obtain ⟨C, hC⟩ := hb (0, z) hz
      have := hC.self_of_nhds
      simpa using this
    have ftc : ∀ p ∈ D, f p = p.1 * g1 p := by
      intro p hp
      have h0D : ((0 : ℝ), p.2) ∈ D := by
        have := memD p hp 0 (left_mem_Icc.2 zero_le_one)
        rwa [scaleL_apply, zero_mul] at this
      have der : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r => f (r * p.1, p.2)) (p.1 * Φ (scaleL r p)) r := by
        intro r hr
        rw [uIcc_of_le zero_le_one] at hr
        have q := memD p hp r hr
        have d : HasFDerivAt f (fderiv ℝ f (scaleL r p)) (r * p.1, p.2) :=
          (((hf.contDiffAt (oD.mem_nhds q)).differentiableAt (by simp)).hasFDerivAt)
        have l : HasDerivAt (fun r : ℝ => (r * p.1, p.2)) (p.1, (0 : V)) r := by
          have := ((hasDerivAt_id r).mul_const p.1).prodMk (hasDerivAt_const r p.2)
          simpa using this
        have := d.comp_hasDerivAt r l
        refine this.congr_deriv ?_
        rw [hΦ]
        have e : ((p.1, (0 : V)) : ℝ × V) = p.1 • ((1 : ℝ), (0 : V)) := by simp
        rw [e, map_smul, smul_eq_mul]
      have ci : ContinuousOn (fun r => p.1 * Φ (scaleL r p)) (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (Φs.continuousOn.comp ?_ fun r hr => memD p hp r hr)
        exact (continuous_scaleL.clm_apply continuous_const).continuousOn
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt der ci.intervalIntegrable
      rw [intervalIntegral.integral_const_mul] at this
      simp only [one_mul, zero_mul, Prod.mk.eta] at this
      rw [zero p.2 h0D, sub_zero] at this
      rw [← this]
      congr 1
      rw [hg1]
      simp only
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      exact (integral_subtype_comap measurableSet_Icc fun r => Φ (scaleL r p)).symm
    have bound : ∀ p0 ∈ D, ∃ C : ℝ, ∀ᶠ p in 𝓝 ((0 : ℝ), p0.2), |g1 p| ≤ C * |p.1| ^ N := by
      intro p0 hp0
      obtain ⟨C, hC⟩ := hb p0 hp0
      refine ⟨C, ?_⟩
      have τ0 : 0 < τ := lt_of_le_of_lt (abs_nonneg p0.1) (abs_lt.2 ⟨hp0.1.1, hp0.1.2⟩)
      have inD : ∀ᶠ p in 𝓝 ((0 : ℝ), p0.2), p ∈ D :=
        oD.mem_nhds ⟨⟨neg_neg_of_pos τ0, τ0⟩, mem_univ _⟩
      have nz : ∀ q : ℝ × V, q ∈ D → q.1 ≠ 0 → |f q| ≤ C * |q.1| ^ (N + 1) → |g1 q| ≤ C * |q.1| ^ N := by
        intro q hq q0 h
        rw [ftc q hq, abs_mul, pow_succ, ← mul_assoc, mul_comm |q.1|] at h
        exact le_of_mul_le_mul_right h (abs_pos.2 q0)
      filter_upwards [(inD.and hC).eventually_nhds] with p hp
      have pD : p ∈ D := hp.self_of_nhds.1
      rcases ne_or_eq p.1 0 with h | h
      · exact nz p pD h hp.self_of_nhds.2
      · -- continuity in `t`
        have tend : Tendsto (fun t : ℝ => (t, p.2)) (𝓝[≠] 0) (𝓝 p) := by
          have : p = (0, p.2) := by rw [← h]
          rw [this]
          exact (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
        have l1 : Tendsto (fun t : ℝ => |g1 (t, p.2)|) (𝓝[≠] 0) (𝓝 |g1 p|) :=
          ((g1s.continuousOn.continuousAt (oD.mem_nhds pD)).tendsto.comp tend).abs
        have l2 : Tendsto (fun t : ℝ => C * |t| ^ N) (𝓝[≠] 0) (𝓝 (C * |p.1| ^ N)) := by
          rw [h]
          exact (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
        refine le_of_tendsto_of_tendsto l1 l2 ?_
        filter_upwards [tend.eventually hp, self_mem_nhdsWithin] with t ht t0
        exact nz (t, p.2) ht.1 t0 ht.2
    obtain ⟨g, gs, hg⟩ := ih g1 g1s bound
    exact ⟨g, gs, fun p hp => by rw [ftc p hp, hg p hp, pow_succ]; ring⟩

end SGF.CodeArr
