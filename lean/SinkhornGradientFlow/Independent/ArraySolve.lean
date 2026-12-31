module

public import SinkhornGradientFlow.Independent.ArrayAppell
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Lemma `ng:lem:code-array` (line 15969), step 7: the affine system

Jets at the representative sites (one value equation omitted), and the smooth solution `w(t)` of
`T_t w = b_t⁰ + θ₀ b_t¹` through a right inverse of `T_0`. -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι] {n : ℕ} {τ : ℝ}

/-- symmetric matrices -/
def symM (ι : Type) : Submodule ℝ (ι → ι → ℝ) where
  carrier := {M | ∀ k l, M k l = M l k}
  add_mem' h h' k l := by simp [h k l, h' k l]
  zero_mem' _ _ := rfl
  smul_mem' c M h k l := by simp [h k l]

/-- the symmetric part -/
def symP (ι : Type) : (ι → ι → ℝ) →ₗ[ℝ] symM ι where
  toFun M := ⟨fun k l => (M k l + M l k) / 2, fun k l => show (M k l + M l k) / 2 = (M l k + M k l) / 2 by
    rw [add_comm]⟩
  map_add' M N := by
    apply Subtype.ext; funext k l
    show (M k l + N k l + (M l k + N l k)) / 2 = (M k l + M l k) / 2 + (N k l + N l k) / 2
    ring
  map_smul' c M := by
    apply Subtype.ext; funext k l
    show (c * M k l + c * M l k) / 2 = c * ((M k l + M l k) / 2)
    ring

lemma symP_of_symm {M : ι → ι → ℝ} (h : ∀ k l, M k l = M l k) : (symP ι M : ι → ι → ℝ) = M := by
  funext k l
  show (M k l + M l k) / 2 = M k l
  rw [h l k]; ring

/-- value equations at `I₀`, gradient and Hessian equations at `I` -/
abbrev Jets (ι : Type) (I I₀ : Finset (Fin n)) := (I₀ → ℝ) × (I → ι → ℝ) × (I → symM ι)

/-- the coordinate vector -/
def eι [DecidableEq ι] (k : ι) : EuclideanSpace ℝ ι := EuclideanSpace.single k 1

variable (x : Fin n → EuclideanSpace ℝ ι) (I I₀ : Finset (Fin n))

/-- the partial derivative in `z` of a function of `(t,z)` -/
def dz {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (E : ℝ × EuclideanSpace ℝ ι → F)
    (p : ℝ × EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] F := fderiv ℝ (fun z => E (p.1, z)) p.2

/-- the jets of `E(t,·)` at the sites -/
def jet [DecidableEq ι] (E : ℝ × EuclideanSpace ℝ ι → ℝ) (t : ℝ) : Jets ι I I₀ :=
  (fun i => E (t, x i), fun i k => dz E (t, x i) (eι k),
    fun i => symP ι fun k l => dz (dz E) (t, x i) (eι k) (eι l))

lemma dz_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : ℝ × EuclideanSpace ℝ ι → F}
    (hE : ContDiffOn ℝ ∞ E (dom τ)) {p : ℝ × EuclideanSpace ℝ ι} (hp : p ∈ dom (ι := ι) τ) :
    dz E p = (fderiv ℝ E p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι)) := by
  have d : HasFDerivAt E (fderiv ℝ E p) (p.1, p.2) :=
    ((hE.contDiffAt ((isOpen_dom τ).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  exact (d.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

lemma contDiffOn_dz {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : ℝ × EuclideanSpace ℝ ι → F}
    (hE : ContDiffOn ℝ ∞ E (dom τ)) : ContDiffOn ℝ ∞ (dz E) (dom τ) := by
  refine ((hE.fderiv_of_isOpen (isOpen_dom τ) (m := ∞) (by norm_num)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι)))).congr fun p hp => ?_
  exact dz_eq hE hp

lemma contDiffOn_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : ℝ × EuclideanSpace ℝ ι → F} (hE : ContDiffOn ℝ ∞ E (dom τ)) (z : EuclideanSpace ℝ ι) :
    ContDiffOn ℝ ∞ (fun t => E (t, z)) (Ioo (-τ) τ) :=
  hE.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ ht => ⟨ht, mem_univ _⟩

lemma contDiffOn_jet [DecidableEq ι] {E : ℝ × EuclideanSpace ℝ ι → ℝ} (hE : ContDiffOn ℝ ∞ E (dom τ)) :
    ContDiffOn ℝ ∞ (jet x I I₀ E) (Ioo (-τ) τ) := by
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)
  · exact contDiffOn_pi.2 fun i => contDiffOn_slice hE (x i)
  · exact contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun k =>
      (contDiffOn_slice (contDiffOn_dz hE) (x i)).clm_apply contDiffOn_const
  · refine contDiffOn_pi.2 fun i => ?_
    refine (LinearMap.toContinuousLinearMap (symP ι)).contDiff.comp_contDiffOn ?_
    exact contDiffOn_pi.2 fun k => contDiffOn_pi.2 fun l =>
      ((contDiffOn_slice (contDiffOn_dz (contDiffOn_dz hE)) (x i)).clm_apply contDiffOn_const).clm_apply
        contDiffOn_const

variable {κ : Type} [Fintype κ]

/-- `T_t w = Σ_β w_β jet(E_β)` -/
def Tm [DecidableEq ι] (E : κ → ℝ × EuclideanSpace ℝ ι → ℝ) (t : ℝ) : (κ → ℝ) →L[ℝ] Jets ι I I₀ :=
  ∑ β, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) β).smulRight (jet x I I₀ (E β) t)

lemma Tm_apply [DecidableEq ι] (E : κ → ℝ × EuclideanSpace ℝ ι → ℝ) (t : ℝ) (w : κ → ℝ) :
    Tm x I I₀ E t w = ∑ β, w β • jet x I I₀ (E β) t := by
  simp [Tm]

/-- **the smooth solution of the affine system** -/
theorem exists_solution [DecidableEq ι] (τ0 : 0 < τ) {E : κ → ℝ × EuclideanSpace ℝ ι → ℝ}
    (hE : ∀ β, ContDiffOn ℝ ∞ (E β) (dom τ)) {b0 b1 : ℝ → Jets ι I I₀}
    (h0 : ContDiffOn ℝ ∞ b0 (Ioo (-τ) τ)) (h1 : ContDiffOn ℝ ∞ b1 (Ioo (-τ) τ)) (b00 : b0 0 = 0)
    (surj : Function.Surjective (Tm x I I₀ E 0)) {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ θ₁ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₁ → ∃ t₁ > 0, t₁ < τ ∧ ∃ w : ℝ → κ → ℝ,
      ContDiffOn ℝ ∞ w (Ioo (-t₁) t₁) ∧ ∀ t ∈ Ioo (-t₁) t₁,
        Tm x I I₀ E t (w t) = b0 t + θ • b1 t ∧ ‖w t‖ ≤ ρ := by
  have : CompleteSpace (symM ι) := FiniteDimensional.complete ℝ _
  have : CompleteSpace (Jets ι I I₀) := inferInstance
  obtain ⟨R0, hR0⟩ := (Tm x I I₀ E 0 : (κ → ℝ) →ₗ[ℝ] Jets ι I I₀).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 surj)
  set R : Jets ι I I₀ →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap R0 with hR
  set L : ℝ → (Jets ι I I₀ →L[ℝ] Jets ι I I₀) := fun t => (Tm x I I₀ E t).comp R with hL
  have o : IsOpen (Ioo (-τ) τ) := isOpen_Ioo
  have m0 : (0 : ℝ) ∈ Ioo (-τ) τ := ⟨neg_neg_of_pos τ0, τ0⟩
  have Ts : ContDiffOn ℝ ∞ (Tm x I I₀ E) (Ioo (-τ) τ) := by
    refine contDiffOn_clm_apply.2 fun w => ?_
    have : (fun t => Tm x I I₀ E t w) = fun t => ∑ β, w β • jet x I I₀ (E β) t :=
      funext fun t => Tm_apply x I I₀ E t w
    rw [this]
    exact ContDiffOn.sum fun β _ => (contDiffOn_jet x I I₀ (hE β)).const_smul (w β)
  have Ls : ContDiffOn ℝ ∞ L (Ioo (-τ) τ) := Ts.clm_comp contDiffOn_const
  have L0 : L 0 = 1 := by
    refine ContinuousLinearMap.ext fun y => ?_
    have := congrArg (fun f => f y) hR0
    simpa [hL, hR] using this
  have unit : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-τ) τ ∧ (L t).IsInvertible := by
    have c : ContinuousAt L 0 := Ls.continuousOn.continuousAt (o.mem_nhds m0)
    have u0 : L 0 ∈ range ((↑) : (Jets ι I I₀ ≃L[ℝ] Jets ι I I₀) → Jets ι I I₀ →L[ℝ] Jets ι I I₀) :=
      ⟨ContinuousLinearEquiv.refl ℝ _, by rw [L0]; rfl⟩
    have : ∀ᶠ t in 𝓝 (0 : ℝ),
        L t ∈ range ((↑) : (Jets ι I I₀ ≃L[ℝ] Jets ι I I₀) → Jets ι I I₀ →L[ℝ] Jets ι I I₀) :=
      c (ContinuousLinearEquiv.isOpen.mem_nhds u0)
    exact (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-τ) τ from o.mem_nhds m0).and this
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.1 unit
  have sub : ∀ t ∈ Ioo (-r) r, t ∈ Ioo (-τ) τ ∧ (L t).IsInvertible := fun t ht =>
    hr t (by rw [Real.ball_eq_Ioo]; simpa using ht)
  have inv : ContDiffOn ℝ ∞ (fun t => (L t).inverse) (Ioo (-r) r) := by
    intro t ht
    obtain ⟨u, hu⟩ := (sub t ht).2
    have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) u
    rw [hu] at h
    exact (h.comp t (Ls.contDiffAt (o.mem_nhds (sub t ht).1))).contDiffWithinAt
  set w0 : ℝ → κ → ℝ := fun t => R ((L t).inverse (b0 t)) with hw0
  set w1 : ℝ → κ → ℝ := fun t => R ((L t).inverse (b1 t)) with hw1
  have sm : ∀ b : ℝ → Jets ι I I₀, ContDiffOn ℝ ∞ b (Ioo (-τ) τ) →
      ContDiffOn ℝ ∞ (fun t => R ((L t).inverse (b t))) (Ioo (-r) r) := fun b hb =>
    R.contDiff.comp_contDiffOn (inv.clm_apply (hb.mono fun t ht => (sub t ht).1))
  have m0r : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos r0, r0⟩
  have c0 : ContinuousAt w0 0 := (sm b0 h0).continuousOn.continuousAt (isOpen_Ioo.mem_nhds m0r)
  have c1 : ContinuousAt w1 0 := (sm b1 h1).continuousOn.continuousAt (isOpen_Ioo.mem_nhds m0r)
  have z0 : w0 0 = 0 := by simp [hw0, b00]
  set M := ‖w1 0‖ + 1 with hM
  have M0 : 0 < M := by positivity
  refine ⟨ρ / (2 * M), by positivity, fun θ θ0 θ1 => ?_⟩
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖w0 t‖ < ρ / 2 := by
    have : Tendsto (fun t => ‖w0 t‖) (𝓝 0) (𝓝 0) := by
      have := c0.norm.tendsto
      rwa [z0, norm_zero] at this
    exact this.eventually_lt_const (by positivity)
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖w1 t‖ < M := c1.norm.tendsto.eventually_lt_const (by rw [hM]; linarith)
  have e3 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-r) r := isOpen_Ioo.mem_nhds m0r
  obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and e3))
  set t₁ := min d (τ / 2) with ht₁
  have t10 : 0 < t₁ := lt_min d0 (by positivity)
  have inball : ∀ t ∈ Ioo (-t₁) t₁, t ∈ Metric.ball (0 : ℝ) d := fun t ht => by
    rw [Real.ball_eq_Ioo]
    have : t₁ ≤ d := min_le_left _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨t₁, t10, lt_of_le_of_lt (min_le_right _ _) (by linarith), fun t => w0 t + θ • w1 t, ?_,
    fun t ht => ?_⟩
  · have ss : Ioo (-t₁) t₁ ⊆ Ioo (-r) r := fun t ht => (hd t (inball t ht)).2.2
    exact ((sm b0 h0).mono ss).add (((sm b1 h1).mono ss).const_smul θ)
  · obtain ⟨n0, n1, tr⟩ := hd t (inball t ht)
    refine ⟨?_, ?_⟩
    · have key : ∀ y, Tm x I I₀ E t (R ((L t).inverse y)) = y := fun y => by
        obtain ⟨u, hu⟩ := (sub t tr).2
        change L t ((L t).inverse y) = y
        rw [← hu, ContinuousLinearMap.inverse_equiv]
        exact u.apply_symm_apply y
      simp only [hw0, hw1, map_add, map_smul, key]
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg θ0.le]
      have : θ * ‖w1 t‖ ≤ ρ / 2 := by
        refine (mul_le_mul θ1.le n1.le (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        field_simp
      linarith

end SGF.CodeArr
