module
public import SinkhornGradientFlow.Independent.TrigPerturbation

/-!
# The perturbation step of Lemmas 5.6, 5.7, 5.8

Data: nodes `w i`, displacements `τ i`, frequencies `l k` with `cos ⟨l k, w i⟩ = χ k i` and
`sin ⟨l k, w i⟩ = 0`. The gradient is recorded through vectors `u k`, images of `l k` under an
injective linear map (any convenient coordinates).
-/

@[expose] public section
open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace SGF.Trig

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {κ ι β : Type*} [Fintype κ] [Fintype ι] [Fintype β]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- value and gradient of `tpoly l p` at `w i + t τ i`, in the coordinates `u`;
`z = 0` discards the values -/
def jet (χ : κ → ι → ℝ) (φ : κ → ι → ℝ) (u : κ → W) (z t : ℝ) (p : κ → ℝ × ℝ) : ι → ℝ × W :=
  fun i => (z * ∑ k, χ k i * ((p k).1 * cos (t * φ k i) + (p k).2 * sin (t * φ k i)),
    ∑ k, (χ k i * (-(p k).1 * sin (t * φ k i) + (p k).2 * cos (t * φ k i))) • u k)

lemma jet_add (χ φ : κ → ι → ℝ) (u : κ → W) (z t : ℝ) (p q : κ → ℝ × ℝ) :
    jet χ φ u z t (p + q) = jet χ φ u z t p + jet χ φ u z t q := by
  funext i
  refine Prod.ext ?_ ?_
  · simp only [jet, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp only [jet, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib, ← add_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring

lemma jet_smul (χ φ : κ → ι → ℝ) (u : κ → W) (z t c : ℝ) (p : κ → ℝ × ℝ) :
    jet χ φ u z t (c • p) = c • jet χ φ u z t p := by
  funext i
  refine Prod.ext ?_ ?_
  · simp only [jet, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp only [jet, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.smul_sum,
      smul_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring

lemma jet_sum (χ φ : κ → ι → ℝ) (u : κ → W) (z t : ℝ) (s : Finset β) (p : β → κ → ℝ × ℝ) :
    jet χ φ u z t (∑ b ∈ s, p b) = ∑ b ∈ s, jet χ φ u z t (p b) := by
  have h0 : jet χ φ u z t 0 = 0 := by
    have := jet_smul χ φ u z t 0 0
    rwa [zero_smul, zero_smul] at this
  exact map_sum (⟨⟨jet χ φ u z t, h0⟩, jet_add χ φ u z t⟩ : (κ → ℝ × ℝ) →+ (ι → ℝ × W)) p s

lemma continuous_jet (χ φ : κ → ι → ℝ) (u : κ → W) (z : ℝ) (p : κ → ℝ × ℝ) :
    Continuous fun t => jet χ φ u z t p := by
  unfold jet; fun_prop

/-- the derivative of the jet at `t = 0` -/
lemma hasDerivAt_jet (χ φ : κ → ι → ℝ) (u : κ → W) (z : ℝ) (p : κ → ℝ × ℝ) :
    HasDerivAt (fun t => jet χ φ u z t p)
      (fun i => (z * ∑ k, χ k i * ((p k).2 * φ k i),
        ∑ k, (χ k i * (-(p k).1 * φ k i)) • u k)) 0 := by
  refine hasDerivAt_pi.2 fun i => ?_
  have hc : ∀ k, HasDerivAt (fun t => cos (t * φ k i)) 0 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (φ k i)).cos
  have hs : ∀ k, HasDerivAt (fun t => sin (t * φ k i)) (φ k i) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (φ k i)).sin
  refine HasDerivAt.prodMk (HasDerivAt.const_mul z (HasDerivAt.fun_sum fun k _ => ?_))
    (HasDerivAt.fun_sum fun k _ => ?_)
  · refine ((((hc k).const_mul (p k).1).add ((hs k).const_mul (p k).2)).const_mul (χ k i)).congr_deriv ?_
    ring
  · refine (((((hs k).const_mul (-(p k).1)).add ((hc k).const_mul (p k).2)).const_mul
      (χ k i)).smul_const (u k)).congr_deriv ?_
    rw [mul_zero, add_zero]

/-- solving `∑ c_β G_β(t) = -r(t)` with `c(t) = o(t)`, for `G` invertible at `0` and `r = o(t)` -/
lemma exists_correction {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    (G : β → ℝ → J) (r : ℝ → J) (hG : ∀ b, Continuous (G b))
    (hGT : ∀ t b, G b t ∈ Submodule.span ℝ (range fun b => G b 0))
    (hrT : ∀ t, r t ∈ Submodule.span ℝ (range fun b => G b 0))
    (hr : HasDerivAt r 0 0) (hr0 : r 0 = 0) :
    ∃ c : ℝ → β → ℝ, (∀ᶠ t in 𝓝[>] (0 : ℝ), ∑ b, c t b • G b t = -r t) ∧
      ∀ b, Tendsto (fun t => t⁻¹ * c t b) (𝓝[>] 0) (𝓝 0) := by
  classical
  set T := Submodule.span ℝ (range fun b => G b 0) with hT
  have hTc : CompleteSpace T := FiniteDimensional.complete ℝ T
  set GT : β → ℝ → T := fun b t => ⟨G b t, hGT t b⟩ with hGTdef
  set rT : ℝ → T := fun t => ⟨r t, hrT t⟩ with hrTdef
  -- a right inverse at `t = 0`
  set M0 : (β → ℝ) →ₗ[ℝ] T := Fintype.linearCombination ℝ fun b => GT b 0 with hM0
  have hsurj : LinearMap.range M0 = ⊤ := by
    rw [hM0, Fintype.range_linearCombination]
    have : (range fun b => GT b 0) = ((↑) : T → J) ⁻¹' (range fun b => G b 0) := by
      ext x
      simp only [mem_range, mem_preimage, hGTdef, Subtype.ext_iff]
    rw [this]
    exact Submodule.span_span_coe_preimage
  obtain ⟨N, hN⟩ := M0.exists_rightInverse_of_surjective hsurj
  set coord : β → T →L[ℝ] ℝ := fun b => (LinearMap.proj b ∘ₗ N).toContinuousLinearMap with hcoord
  set A : ℝ → T →L[ℝ] T := fun t => ∑ b, (coord b).smulRight (GT b t) with hA
  have hAapply : ∀ t x, A t x = ∑ b, coord b x • GT b t := fun t x => by
    simp [hA]
  have hA0 : A 0 = 1 := by
    ext1 x
    rw [hAapply]
    have h := LinearMap.congr_fun hN x
    rw [LinearMap.comp_apply, LinearMap.id_apply, hM0, Fintype.linearCombination_apply] at h
    simpa [hcoord] using h
  have hAc : Continuous A := by
    refine continuous_clm_apply.2 fun x => ?_
    simp_rw [hAapply]
    exact continuous_finsetSum _ fun b _ => ((hG b).subtype_mk _).const_smul (coord b x)
  have hunit : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (A t) := by
    have h := Units.isOpen (R := T →L[ℝ] T)
    exact hAc.continuousAt.preimage_mem_nhds (h.mem_nhds (by rw [hA0]; exact isUnit_one))
  have hinv : Tendsto (fun t => Ring.inverse (A t)) (𝓝 0) (𝓝 1) := by
    have h := NormedRing.inverse_continuousAt (R := T →L[ℝ] T) 1
    rw [Units.val_one] at h
    have h' := h.tendsto.comp (hA0 ▸ hAc.tendsto 0)
    rwa [Ring.inverse_one] at h'
  refine ⟨fun t b => coord b (Ring.inverse (A t) (-rT t)), ?_, fun b => ?_⟩
  · refine nhdsWithin_le_nhds (hunit.mono fun t ht => ?_)
    have h1 : A t (Ring.inverse (A t) (-rT t)) = -rT t := by
      show (A t * Ring.inverse (A t)) (-rT t) = -rT t
      rw [Ring.mul_inverse_cancel _ ht]
      rfl
    rw [hAapply] at h1
    simpa [hGTdef, hrTdef] using congrArg Subtype.val h1
  · have hq : Tendsto (fun t => t⁻¹ • rT t) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_subtype_rng.2 ?_
      have h := hr.tendsto_slope_zero_right
      simp only [zero_add, hr0, sub_zero] at h
      simpa [hrTdef] using h
    have h1 : Tendsto (fun t => Ring.inverse (A t) (-(t⁻¹ • rT t))) (𝓝[>] 0)
        (𝓝 ((1 : T →L[ℝ] T) (-0))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto ((1 : T →L[ℝ] T), -0)).comp
        ((hinv.mono_left nhdsWithin_le_nhds).prodMk_nhds hq.neg)
    rw [neg_zero, map_zero] at h1
    have h2 := ((coord b).continuous.tendsto 0).comp h1
    rw [map_zero] at h2
    refine h2.congr fun t => ?_
    simp only [Function.comp_apply, ← smul_neg, map_smul, smul_eq_mul]

/-- the perturbation step: exact interpolation with negative Hessians at the displaced nodes -/
theorem exists_interpolants (𝓛 : Submodule ℤ V) (n₀ : ℝ) (Z : Prop)
    (l : κ → V) (hl : ∀ k, l k ∈ frequencies 𝓛 ∧ ‖l k‖ ^ 2 ≤ n₀)
    (w τ : ι → V) (χ : κ → ι → ℝ)
    (hcos : ∀ k i, cos ⟪l k, w i⟫ = χ k i) (hsin : ∀ k i, sin ⟪l k, w i⟫ = 0)
    (u : κ → W) (L : V →ₗ[ℝ] W) (hL : Function.Injective L) (hu : ∀ k, u k = L (l k))
    (p0 p1 : κ → ℝ × ℝ) (R : β → κ → ℝ × ℝ) (z : ℝ) (hz : Z → z = 1)
    (h0 : jet χ (fun k i => ⟪l k, τ i⟫) u z 0 p0 = 0)
    (h1 : jet χ (fun k i => ⟪l k, τ i⟫) u z 0 p1 = 0)
    (hess0 : ∀ i (v : V), ∑ k, χ k i * (p0 k).1 * ⟪l k, v⟫ ^ 2 = 0)
    (hneg : ∃ c > 0, ∀ i (v : V),
      c * ‖v‖ ^ 2 ≤ ∑ k, χ k i * ((p0 k).2 * ⟪l k, τ i⟫ + (p1 k).1) * ⟪l k, v⟫ ^ 2)
    (hspanp : ∀ t : ℝ, jet χ (fun k i => ⟪l k, τ i⟫) u z t (p0 + t • p1)
      ∈ Submodule.span ℝ (range fun b => jet χ (fun k i => ⟪l k, τ i⟫) u z 0 (R b)))
    (hspanR : ∀ (t : ℝ) b, jet χ (fun k i => ⟪l k, τ i⟫) u z t (R b)
      ∈ Submodule.span ℝ (range fun b => jet χ (fun k i => ⟪l k, τ i⟫) u z 0 (R b))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ (w' : ι → V) (P : V → ℝ), IsTrigPoly 𝓛 n₀ (C * t⁻¹ ^ 1) P ∧
        ∀ i, ‖w' i - w i‖ ≤ C * t ∧ (Z → P (w' i) = 0) ∧ gradient P (w' i) = 0 ∧
          ∀ v, iteratedFDeriv ℝ 2 P (w' i) ![v, v] ≤ -c * ‖v‖ ^ 2 := by
  set φ : κ → ι → ℝ := fun k i => ⟪l k, τ i⟫ with hφ
  obtain ⟨c0, hc0, hneg⟩ := hneg
  set r : ℝ → ι → ℝ × W := fun t => jet χ φ u z t (p0 + t • p1) with hr
  -- the derivative of `jet p0` vanishes
  have hgrad0 : ∀ i, ∑ k, (χ k i * (p0 k).2) • l k = 0 := by
    intro i
    apply hL
    have h := congrArg Prod.snd (congrFun h0 i)
    simp only [jet, zero_mul, sin_zero, cos_zero, mul_zero, zero_add, mul_one, Pi.zero_apply,
      Prod.snd_zero] at h
    rw [map_sum, map_zero, ← h]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hu]
  have hbil : ∀ i (v v' : V), ∑ k, χ k i * (p0 k).1 * ⟪l k, v⟫ * ⟪l k, v'⟫ = 0 := by
    intro i v v'
    have h1 := hess0 i (v + v')
    have h2 := hess0 i v
    have h3 := hess0 i v'
    have e : ∑ k, χ k i * (p0 k).1 * ⟪l k, v + v'⟫ ^ 2
        = ∑ k, χ k i * (p0 k).1 * ⟪l k, v⟫ ^ 2 + ∑ k, χ k i * (p0 k).1 * ⟪l k, v'⟫ ^ 2
          + 2 * ∑ k, χ k i * (p0 k).1 * ⟪l k, v⟫ * ⟪l k, v'⟫ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [inner_add_right]; ring
    rw [e, h2, h3] at h1
    linarith
  have hhess : ∀ i, ∑ k, (χ k i * (p0 k).1 * φ k i) • l k = 0 := by
    intro i
    refine ext_inner_right ℝ fun v => ?_
    rw [sum_inner, inner_zero_left, ← hbil i (τ i) v]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_left]
  have hd0 : (fun i => (z * ∑ k, χ k i * ((p0 k).2 * φ k i),
      ∑ k, (χ k i * (-(p0 k).1 * φ k i)) • u k)) = (0 : ι → ℝ × W) := by
    funext i
    refine Prod.ext ?_ ?_
    · have h := congrArg (fun x => ⟪x, τ i⟫) (hgrad0 i)
      simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h
      simp only [Pi.zero_apply, Prod.fst_zero]
      rw [show ∑ k, χ k i * ((p0 k).2 * φ k i) = 0 by
        rw [← h]; exact Finset.sum_congr rfl fun k _ => by rw [hφ]; ring, mul_zero]
    · have h := congrArg (fun x => -L x) (hhess i)
      simp only [map_sum, map_smul, map_zero, neg_zero, ← hu] at h
      simp only [Pi.zero_apply, Prod.snd_zero]
      rw [← h, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [← neg_smul]; congr 1; ring
  have hrd : HasDerivAt r 0 0 := by
    have e : r = fun t => jet χ φ u z t p0 + t • jet χ φ u z t p1 := by
      funext t; rw [hr]; simp only [jet_add, jet_smul]
    rw [e]
    have a := hasDerivAt_jet χ φ u z p0
    rw [hd0] at a
    have b := (hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_jet χ φ u z p1)
    refine (a.add b).congr_deriv ?_
    simp only [id_eq, zero_smul, zero_add, one_smul, h1]
  have hr0 : r 0 = 0 := by
    simp only [hr, zero_smul, add_zero, h0]
  obtain ⟨cf, hcf, hcf0⟩ := exists_correction (fun b t => jet χ φ u z t (R b)) r
    (fun b => continuous_jet χ φ u z (R b)) (fun t b => hspanR t b) (fun t => hspanp t) hrd hr0
  -- coefficients of the interpolant
  set p : ℝ → κ → ℝ × ℝ := fun t => t⁻¹ • (p0 + t • p1 + ∑ b, cf t b • R b) with hp
  have hjet : ∀ᶠ t in 𝓝[>] (0 : ℝ), jet χ φ u z t (p t) = 0 := by
    filter_upwards [hcf] with t ht
    rw [hp]
    simp only [jet_smul, jet_add _ _ _ _ _ (p0 + t • p1), jet_sum]
    rw [ht]
    simp only [hr, add_neg_cancel, smul_zero]
  -- the Hessian coefficients
  set g : ℝ → κ → ι → ℝ := fun t k i => χ k i *
    (((p0 k).1 * (t⁻¹ * (cos (t * φ k i) - 1)) + (p0 k).2 * (t⁻¹ * sin (t * φ k i)))
      + ((p1 k).1 * cos (t * φ k i) + (p1 k).2 * sin (t * φ k i))
      + ∑ b, (t⁻¹ * cf t b) * ((R b k).1 * cos (t * φ k i) + (R b k).2 * sin (t * φ k i))) with hg
  set g0 : κ → ι → ℝ := fun k i => χ k i * ((p0 k).2 * φ k i + (p1 k).1) with hg0
  have hgt : ∀ k i, Tendsto (fun t => g t k i) (𝓝[>] 0) (𝓝 (g0 k i)) := by
    intro k i
    have hc : Tendsto (fun t => cos (t * φ k i)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have : Continuous fun t : ℝ => cos (t * φ k i) := by fun_prop
      have h := this.tendsto 0
      rw [zero_mul, cos_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hs : Tendsto (fun t => sin (t * φ k i)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Continuous fun t : ℝ => sin (t * φ k i) := by fun_prop
      have h := this.tendsto 0
      rw [zero_mul, sin_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hdc : Tendsto (fun t => t⁻¹ * (cos (t * φ k i) - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : HasDerivAt (fun t => cos (t * φ k i)) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (φ k i)).cos
      simpa using h.tendsto_slope_zero_right
    have hds : Tendsto (fun t => t⁻¹ * sin (t * φ k i)) (𝓝[>] (0 : ℝ)) (𝓝 (φ k i)) := by
      have h : HasDerivAt (fun t => sin (t * φ k i)) (φ k i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (φ k i)).sin
      simpa using h.tendsto_slope_zero_right
    have hsum : Tendsto (fun t => ∑ b, (t⁻¹ * cf t b)
        * ((R b k).1 * cos (t * φ k i) + (R b k).2 * sin (t * φ k i))) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ b : β, (0 : ℝ) * ((R b k).1 * 1 + (R b k).2 * 0))) :=
      tendsto_finsetSum _ fun b _ =>
        (hcf0 b).mul ((tendsto_const_nhds.mul hc).add (tendsto_const_nhds.mul hs))
    have h := ((((tendsto_const_nhds (x := (p0 k).1)).mul hdc).add
      ((tendsto_const_nhds (x := (p0 k).2)).mul hds)).add
      (((tendsto_const_nhds (x := (p1 k).1)).mul hc).add
        ((tendsto_const_nhds (x := (p1 k).2)).mul hs))).add hsum
    have h' := (tendsto_const_nhds (x := χ k i)).mul h
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, mul_one] at h'
    exact h'
  have herr : Tendsto (fun t => ∑ i, ∑ k, |g t k i - g0 k i| * ‖l k‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t => ∑ i, ∑ k, |g t k i - g0 k i| * ‖l k‖ ^ 2) (𝓝[>] 0)
        (𝓝 (∑ i : ι, ∑ k : κ, |g0 k i - g0 k i| * ‖l k‖ ^ 2)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
        ((hgt k i).sub_const _).abs.mul_const _
    simpa using h
  -- constants
  set S0 : ℝ := ∑ k, (|(p0 k).1| + |(p0 k).2|) with hS0
  set S1 : ℝ := ∑ k, (|(p1 k).1| + |(p1 k).2|) with hS1
  set SR : ℝ := ∑ b, ∑ k, (|(R b k).1| + |(R b k).2|) with hSR
  set Tτ : ℝ := ∑ i, ‖τ i‖ with hTτ
  have hS00 : 0 ≤ S0 := Finset.sum_nonneg fun k _ => by positivity
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun k _ => by positivity
  have hSR0 : 0 ≤ SR := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun k _ => by positivity
  have hTτ0 : 0 ≤ Tτ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨c0 / 2, S0 + S1 + SR + Tτ + 1, by positivity, by positivity, ?_⟩
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  have hcf1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b, |t⁻¹ * cf t b| < 1 := by
    refine eventually_all.2 fun b => ?_
    have h := (hcf0 b).abs
    rw [abs_zero] at h
    exact h.eventually_lt_const zero_lt_one
  filter_upwards [hjet, hsmall, hcf1, self_mem_nhdsWithin,
    herr.eventually_lt_const (half_pos hc0)] with t hj ht1 htc ht0 hterr
  rw [mem_Ioi] at ht0
  have hcoscos : ∀ k i, cos ⟪l k, w i + t • τ i⟫ = χ k i * cos (t * φ k i) := fun k i => by
    rw [inner_add_right, real_inner_smul_right, cos_add, hcos, hsin, hφ]; ring
  have hsinsin : ∀ k i, sin ⟪l k, w i + t • τ i⟫ = χ k i * sin (t * φ k i) := fun k i => by
    rw [inner_add_right, real_inner_smul_right, sin_add, hcos, hsin, hφ]; ring
  refine ⟨fun i => w i + t • τ i, tpoly l (p t), ?_, fun i => ⟨?_, ?_, ?_, fun v => ?_⟩⟩
  · refine isTrigPoly_tpoly 𝓛 n₀ _ l (p t) hl ?_
    have hbound : ∀ k, |(p t k).1| + |(p t k).2| ≤ t⁻¹ *
        ((|(p0 k).1| + |(p0 k).2|) + (|(p1 k).1| + |(p1 k).2|)
          + ∑ b, (|(R b k).1| + |(R b k).2|)) := by
      intro k
      have hpart : ∀ (a0 a1 : ℝ) (a : β → ℝ),
          |t⁻¹ * (a0 + t * a1 + ∑ b, cf t b * a b)| ≤ t⁻¹ * (|a0| + |a1| + ∑ b, |a b|) := by
        intro a0 a1 a
        rw [abs_mul, abs_of_pos (inv_pos.2 ht0)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 ht0).le
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
        · rw [abs_mul, abs_of_pos ht0]
          exact mul_le_of_le_one_left (abs_nonneg _) ht1.le
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          have hb : |cf t b| ≤ 1 := by
            have h := htc b
            rw [abs_mul, abs_of_pos (inv_pos.2 ht0), inv_mul_lt_iff₀ ht0, mul_one] at h
            linarith
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) hb
      have e1 : (p t k).1 = t⁻¹ * ((p0 k).1 + t * (p1 k).1 + ∑ b, cf t b * (R b k).1) := by
        simp [hp, Prod.fst_sum]; ring
      have e2 : (p t k).2 = t⁻¹ * ((p0 k).2 + t * (p1 k).2 + ∑ b, cf t b * (R b k).2) := by
        simp [hp, Prod.snd_sum]; ring
      rw [e1, e2]
      refine (add_le_add (hpart _ _ _) (hpart _ _ _)).trans_eq ?_
      rw [← mul_add, Finset.sum_add_distrib]
      ring
    refine (Finset.sum_le_sum fun k _ => hbound k).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm,
      ← hS0, ← hS1, ← hSR, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_pos.2 ht0).le
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ ht0.le
    have : ‖τ i‖ ≤ Tτ := Finset.single_le_sum (fun i _ => norm_nonneg (τ i)) (Finset.mem_univ i)
    linarith
  · intro hZ
    have h := congrArg Prod.fst (congrFun hj i)
    simp only [jet, hz hZ, one_mul, Pi.zero_apply, Prod.fst_zero] at h
    rw [tpoly, ← h]
    exact Finset.sum_congr rfl fun k _ => by rw [hcoscos, hsinsin]; ring
  · refine gradient_tpoly l (p t) _ (hL ?_)
    have h := congrArg Prod.snd (congrFun hj i)
    simp only [jet, Pi.zero_apply, Prod.snd_zero] at h
    rw [map_sum, map_zero, ← h]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, ← hu, hcoscos, hsinsin]; congr 1; ring
  · rw [iteratedFDeriv_two_tpoly, neg_mul, neg_le_neg_iff]
    have hsum : ∑ k, ((p t k).1 * cos ⟪l k, w i + t • τ i⟫ + (p t k).2 * sin ⟪l k, w i + t • τ i⟫)
        * ⟪l k, v⟫ ^ 2 = ∑ k, g t k i * ⟪l k, v⟫ ^ 2 := by
      have hz0 : ∑ k, t⁻¹ * (χ k i * (p0 k).1 * ⟪l k, v⟫ ^ 2) = 0 := by
        rw [← Finset.mul_sum, hess0, mul_zero]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hz0]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e1 : (p t k).1 = t⁻¹ * ((p0 k).1 + t * (p1 k).1 + ∑ b, cf t b * (R b k).1) := by
        simp [hp, Prod.fst_sum]; ring
      have e2 : (p t k).2 = t⁻¹ * ((p0 k).2 + t * (p1 k).2 + ∑ b, cf t b * (R b k).2) := by
        simp [hp, Prod.snd_sum]; ring
      have e3 : ∑ b, (t⁻¹ * cf t b) * ((R b k).1 * cos (t * φ k i) + (R b k).2 * sin (t * φ k i))
          = t⁻¹ * ((∑ b, cf t b * (R b k).1) * cos (t * φ k i)
            + (∑ b, cf t b * (R b k).2) * sin (t * φ k i)) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      have htt : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0.ne'
      simp only [hg]
      rw [e1, e2, e3, hcoscos, hsinsin]
      linear_combination
        (χ k i * ((p1 k).1 * cos (t * φ k i) + (p1 k).2 * sin (t * φ k i)) * ⟪l k, v⟫ ^ 2) * htt
    rw [hsum]
    have hdiff : |∑ k, g t k i * ⟪l k, v⟫ ^ 2 - ∑ k, g0 k i * ⟪l k, v⟫ ^ 2| ≤ c0 / 2 * ‖v‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ k, |g t k i * ⟪l k, v⟫ ^ 2 - g0 k i * ⟪l k, v⟫ ^ 2|
          ≤ |g t k i - g0 k i| * ‖l k‖ ^ 2 * ‖v‖ ^ 2 := by
        intro k
        rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ⟪l k, v⟫), mul_assoc, ← mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hterr.le) (sq_nonneg _)
      exact Finset.single_le_sum (f := fun i => ∑ k, |g t k i - g0 k i| * ‖l k‖ ^ 2)
        (fun i _ => Finset.sum_nonneg fun k _ => by positivity) (Finset.mem_univ i)
    have hmain := hneg i v
    have e : ∑ k, χ k i * ((p0 k).2 * ⟪l k, τ i⟫ + (p1 k).1) * ⟪l k, v⟫ ^ 2
        = ∑ k, g0 k i * ⟪l k, v⟫ ^ 2 := rfl
    rw [e] at hmain
    have := abs_le.1 hdiff
    linarith [this.1]

end SGF.Trig
