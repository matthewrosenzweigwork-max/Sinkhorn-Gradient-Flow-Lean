module

public import SinkhornGradientFlow.Independent.ArraySystem

/-! # Lemma `ng:lem:code-array` (line 15969), step 7: the equations at every site

From the equations at one site of each pair, with one value equation omitted, parity and the identity
`Σ_i s_i K_t(x_i,·) = 1` give `A = 0`, `∇A = 0`, `D²A = -θ G I` at all sites. -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory MvPolynomial Finset
open scoped ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι] {n : ℕ} [DecidableEq ι]
variable {x : Fin n → EuclideanSpace ℝ ι} {a : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
variable {s : ℝ → Fin n → ℝ} {τs t : ℝ}

lemma expLe_one_add_hden (m : Idx ι → ℝ) : ExpLe fun y : EuclideanSpace ℝ ι => 1 + hden m y := by
  obtain ⟨hm, H, d, hb⟩ := expLe_hden (ι := ι) m
  obtain ⟨C, -, hC⟩ := bounded_deriv_gm (ι := ι) 0
  refine .of_bounded (measurable_const.add hm) (H := 1 + C * ‖(gram ι)⁻¹.mulVec m‖) fun y => ?_
  refine (abs_add_le _ _).trans (add_le_add (by simp) ?_)
  have := hC ((gram ι)⁻¹.mulVec m) y
  rwa [norm_iteratedFDeriv_zero] at this

/-- `∫ (1 + h) dγ = 1` when the zeroth moment of `h` is zero -/
lemma integral_one_add_hden {m : Idx ι → ℝ} (h0 : m idx0 = 0) :
    ∫ y, (1 + hden m y) ∂(stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
  have mass : mom (0 : ι →₀ ℕ) (hden m) = 0 := by
    have h := mom_hden m (idx0 : Idx ι)
    rw [show (idx0 : Idx ι).1 = 0 from rfl] at h
    rw [h, h0]
  have : ∫ y, hden m y ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
    rw [← mass, mom]
    exact integral_congr_ae (.of_forall fun y => by simp [monomialAt])
  rw [integral_add (integrable_const _) (expLe_hden _).integrable, this]
  simp

lemma tauv_idx0 (hs : ∑ i, a i = 1) (t : ℝ) (w : Idx ι → ℝ) : tauv (tauRef x a) t w idx0 = 0 := by
  rw [tauv, if_pos rfl, add_zero, tauRef_idx0 hs]

/-- `Σ_i s_i K_t(x_i,y) = 1` -/
lemma sum_s_ker (S : Scal s τs) (ht : t ∈ Ioo (-τs) τs) (y : EuclideanSpace ℝ ι) :
    ∑ j, s t j * ker s x (t, x j) y = 1 := by
  have G0 := (S.Gs_pos ht y (x := x)).ne'
  have : ∑ j, s t j * ker s x (t, x j) y = Gs s x t y * (Gs s x t y)⁻¹ := by
    conv_rhs => arg 1; rw [Gs]
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by
      rw [ker, mul_assoc]
      simp only [real_inner_comm y]
  rw [this, mul_inv_cancel₀ G0]

lemma sum_s_Fh (S : Scal s τs) (ht : t ∈ Ioo (-τs) τs) {h : EuclideanSpace ℝ ι → ℝ} (hh : ExpLe h) :
    ∑ j, s t j * Fh s x h (t, x j) = ∫ y, h y ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  have ij : ∀ j, Integrable (fun y => s t j * (ker s x (t, x j) y * h y))
      (stdGaussian (EuclideanSpace ℝ ι)) := fun j =>
    (((expLe_ker (x := x) S (p := (t, x j)) ⟨ht, mem_univ _⟩).mul hh).integrable).const_mul _
  simp only [Fh, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => ij j]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change ∑ j, s t j * (ker s x (t, x j) y * h y) = h y
  rw [sum_congr rfl fun j _ => (mul_assoc (s t j) (ker s x (t, x j) y) _).symm, ← sum_mul,
    sum_s_ker S ht, one_mul]

/-- parity and the first two derivatives -/
lemma even_derivs {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ ∞ f) (ev : ∀ z, f (-z) = f z)
    (z : EuclideanSpace ℝ ι) : fderiv ℝ f (-z) = -fderiv ℝ f z ∧
      fderiv ℝ (fderiv ℝ f) (-z) = fderiv ℝ (fderiv ℝ f) z := by
  have dA : ∀ z, DifferentiableAt ℝ f z := fun z => (hf.differentiable (by simp)) z
  have d1neg : ∀ z, fderiv ℝ f (-z) = -fderiv ℝ f z := by
    intro z
    have h : HasFDerivAt (f ∘ Neg.neg) ((fderiv ℝ f (-z)).comp (-ContinuousLinearMap.id ℝ _)) z :=
      (dA (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
    have e : (f ∘ Neg.neg) = f := funext ev
    rw [e] at h
    have u := h.unique (dA z).hasFDerivAt
    rw [← u]
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  refine ⟨d1neg z, ?_⟩
  have dd : ∀ z, DifferentiableAt ℝ (fderiv ℝ f) z := fun z =>
    ((hf.fderiv_right (m := ∞) (by norm_num)).differentiable (by simp)) z
  have h : HasFDerivAt (fderiv ℝ f ∘ Neg.neg)
      ((fderiv ℝ (fderiv ℝ f) (-z)).comp (-ContinuousLinearMap.id ℝ _)) z :=
    (dd (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
  have e : (fderiv ℝ f ∘ Neg.neg) = -fderiv ℝ f := funext d1neg
  rw [e] at h
  have u := h.unique (dd z).hasFDerivAt.neg
  refine ContinuousLinearMap.ext fun v => ?_
  have := congrArg (fun L => L v) u
  have l : ((fderiv ℝ (fderiv ℝ f) (-z)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))) v
      = -(fderiv ℝ (fderiv ℝ f) (-z) v) := by
    change fderiv ℝ (fderiv ℝ f) (-z) (-v) = _
    rw [map_neg]
  change ((fderiv ℝ (fderiv ℝ f) (-z)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))) v
    = -(fderiv ℝ (fderiv ℝ f) z v) at this
  rw [l, neg_inj] at this
  exact this

/-- first and second derivatives of `Σ_k c_k f_k + t g` -/
lemma fderiv_comb {F κ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ] (c : κ → ℝ)
    (f : κ → F → ℝ) (g : F → ℝ) (t : ℝ) (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hg : ContDiff ℝ ∞ g)
    (A : F → ℝ) (hA : A = fun z => (∑ k, c k * f k z) + t * g z) :
    (∀ z, fderiv ℝ A z = (∑ k, c k • fderiv ℝ (f k) z) + t • fderiv ℝ g z) ∧
      ∀ z, fderiv ℝ (fderiv ℝ A) z
        = (∑ k, c k • fderiv ℝ (fderiv ℝ (f k)) z) + t • fderiv ℝ (fderiv ℝ g) z := by
  have d1 : ∀ z, fderiv ℝ A z = (∑ k, c k • fderiv ℝ (f k) z) + t • fderiv ℝ g z := by
    intro z
    rw [hA]
    exact ((HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (((hf k).differentiable (by simp)) z).hasFDerivAt.const_mul (c k)).fun_add
        (((hg.differentiable (by simp)) z).hasFDerivAt.const_mul t)).fderiv
  refine ⟨d1, fun z => ?_⟩
  have hf' : ∀ k, ContDiff ℝ ∞ (fderiv ℝ (f k)) := fun k => (hf k).fderiv_right (by norm_num)
  have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  rw [funext d1]
  exact ((HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((((hf' k).differentiable (by simp)) z).hasFDerivAt.fun_const_smul (c k))).fun_add
      (((hg'.differentiable (by simp)) z).hasFDerivAt.fun_const_smul t)).fderiv

/-- **from the representatives to every site** -/
theorem all_sites (D : ArrayData x a σ) (S : Scal s τs) (eq : ∀ i, s t i * Gs s x t (x i) = a i)
    (even_s : ∀ i, s t (σ i) = s t i) (ht : t ∈ Ioo (-τs) τs) (t0 : t ≠ 0) {w : Idx ι → ℝ} {θ : ℝ}
    {A : EuclideanSpace ℝ ι → ℝ} (As : ContDiff ℝ ∞ A)
    (expansion : ∀ z, Fh s x (fun y => 1 + hden (tauv (tauRef x a) t w) y) (t, z) - Gs s x t z
      = t ^ 32 * A z)
    {i0 : Fin n} (hi0 : i0 ∈ reps σ) (val0 : ∀ i ∈ (reps σ).erase i0, A (x i) = 0)
    (grad : ∀ i ∈ reps σ, ∀ k, fderiv ℝ A (x i) (eι k) = 0)
    (hess : ∀ i ∈ reps σ, ∀ k l, fderiv ℝ (fderiv ℝ A) (x i) (eι k) (eι l)
      = -(θ * Gs s x t (x i)) * (if k = l then 1 else 0)) :
    ∀ i, A (x i) = 0 ∧ fderiv ℝ A (x i) = 0 ∧
      ∀ u v, fderiv ℝ (fderiv ℝ A) (x i) u v = -(θ * Gs s x t (x i)) * ⟪u, v⟫ := by
  set I := reps σ with hI
  have hx : ∀ i, x (σ i) = -x i := fun i => (D.opp i).2.1
  have Aeven : ∀ z, A (-z) = A z := by
    intro z
    have h1 := expansion z
    have h2 := expansion (-z)
    rw [Fh_neg hx even_s (fun y => by simp only [hden_neg]), Gs_neg hx even_s, h1] at h2
    exact (mul_left_cancel₀ (pow_ne_zero 32 t0) h2).symm
  have be : ∀ k, (EuclideanSpace.basisFun ι ℝ).toBasis k = eι k := fun k => by
    simp [eι, EuclideanSpace.basisFun_apply]
  have grad' : ∀ i ∈ I, fderiv ℝ A (x i) = 0 := by
    intro i hi
    refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun ι ℝ).toBasis.ext fun k => ?_)
    rw [be]; exact grad i hi k
  have hess' : ∀ i ∈ I, ∀ u v, fderiv ℝ (fderiv ℝ A) (x i) u v = -(θ * Gs s x t (x i)) * ⟪u, v⟫ := by
    intro i hi u v
    have key : fderiv ℝ (fderiv ℝ A) (x i)
        = -(θ * Gs s x t (x i)) • (innerSL ℝ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := by
      set b := (EuclideanSpace.basisFun ι ℝ).toBasis with hb
      refine ContinuousLinearMap.coe_injective (b.ext fun k => ?_)
      refine ContinuousLinearMap.coe_injective (b.ext fun l => ?_)
      have ip : ⟪(eι k : EuclideanSpace ℝ ι), eι l⟫ = if k = l then 1 else 0 := by
        simp [eι, EuclideanSpace.inner_single_left, Pi.single_apply]
      change fderiv ℝ (fderiv ℝ A) (x i) (b k) (b l) = -(θ * Gs s x t (x i)) * ⟪b k, b l⟫
      rw [be, be, hess i hi, ip]
    rw [key]
    rfl
  have val : ∀ i ∈ I, A (x i) = 0 := by
    intro i hi
    rcases eq_or_ne i i0 with rfl | h
    swap
    · exact val0 i (mem_erase.2 ⟨h, hi⟩)
    have total : ∑ j, s t j * A (x j) = 0 := by
      have h1 : ∑ j, s t j * (t ^ 32 * A (x j)) = 0 := by
        simp_rw [← expansion, mul_sub]
        rw [sum_sub_distrib]
        have G1 : ∑ j, s t j * Gs s x t (x j) = 1 := by
          rw [sum_congr rfl fun j _ => eq j, D.sum_one]
        rw [G1, sum_s_Fh S ht (expLe_one_add_hden _), integral_one_add_hden (tauv_idx0 D.sum_one _ _),
          sub_self]
      have : t ^ 32 * ∑ j, s t j * A (x j) = 0 := by
        rw [mul_sum, ← h1]; exact sum_congr rfl fun j _ => by ring
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 32 t0)
    rw [D.sum_even _ fun j => by rw [even_s, hx, Aeven], ← hI, ← sum_erase_add I _ hi,
      sum_eq_zero (fun j hj => by rw [val0 j hj, mul_zero]), zero_add] at total
    have : s t i * A (x i) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (S.pos t ht i).ne'
  intro i
  by_cases hi : i ∈ I
  · exact ⟨val i hi, grad' i hi, hess' i hi⟩
  · have hj : σ i ∈ I := not_not.1 (mt (D.mem_reps i).2 hi)
    have xi : x i = -x (σ i) := by rw [hx, neg_neg]
    have Gi : Gs s x t (x i) = Gs s x t (x (σ i)) := by rw [xi, Gs_neg hx even_s]
    obtain ⟨d1, d2⟩ := even_derivs As Aeven (x (σ i))
    refine ⟨?_, ?_, fun u v => ?_⟩
    · rw [xi, Aeven]; exact val _ hj
    · rw [xi, d1, grad' _ hj, neg_zero]
    · rw [Gi, xi, d2]; exact hess' _ hj u v

/-- **the solved system** -/
theorem array_system (D : ArrayData x a σ) :
    ∃ τs > 0, ∃ s : ℝ → Fin n → ℝ, Scal s τs ∧
      (∀ t ∈ Ioo (-τs) τs, (∀ i, s t i * Gs s x t (x i) = a i) ∧ ∀ i, s t (σ i) = s t i) ∧
      ∀ ρ > (0 : ℝ), ∃ θ₁ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₁ → ∃ t₁ > 0, t₁ < τs ∧ t₁ ≤ 1 ∧
        ∃ w : ℝ → Idx ι → ℝ, ContDiffOn ℝ ∞ w (Ioo (-t₁) t₁) ∧ (∀ t ∈ Ioo (-t₁) t₁, ‖w t‖ ≤ ρ) ∧
          ∃ A : ℝ × EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ A (dom t₁) ∧
            (∀ t ∈ Ioo (-t₁) t₁, ∀ z, Fh s x (fun y => 1 + hden (tauv (tauRef x a) t (w t)) y) (t, z)
              - Gs s x t z = t ^ 32 * A (t, z)) ∧
            ∀ t ∈ Ioo 0 t₁, ∀ i, A (t, x i) = 0 ∧ fderiv ℝ (fun z => A (t, z)) (x i) = 0 ∧
              ∀ u v, fderiv ℝ (fderiv ℝ fun z => A (t, z)) (x i) u v = -(θ * Gs s x t (x i)) * ⟪u, v⟫ := by
  have ne := D.ne
  obtain ⟨τs, τ0, s, sm, s0, hs⟩ := exists_scaling x a D.pos D.sum_one
  have S : Scal s τs := ⟨τ0, sm, fun t ht => (hs t ht).1, ne⟩
  have seven : ∀ t ∈ Ioo (-τs) τs, ∀ i, s t (σ i) = s t i := fun t ht i =>
    scaling_even x a σ (fun i => (D.opp i).2.1) (fun i => (D.opp i).2.2) (hs t ht).1 (hs t ht).2 i
  refine ⟨τs, τ0, s, S, fun t ht => ⟨(hs t ht).2, seven t ht⟩, fun ρ ρ0 => ?_⟩
  obtain ⟨E, E0, Es, E0s, E00, expn⟩ := exists_expansion D S (fun t ht => (hs t ht).2) s0
  set I := reps σ with hI
  obtain ⟨i0, hi0⟩ : I.Nonempty := by
    obtain ⟨i⟩ := ne
    by_cases h : i ∈ I
    · exact ⟨i, h⟩
    · exact ⟨σ i, not_not.1 (mt (D.mem_reps i).2 h)⟩
  set I0 := I.erase i0 with hI0
  set δm : symM ι := ⟨fun k l => if k = l then 1 else 0, fun k l => by simp [eq_comm]⟩ with hδm
  set b0 : ℝ → Jets ι I I0 := fun t => -(t • jet x I I0 E0 t) with hb0
  set b1 : ℝ → Jets ι I I0 := fun t => (0, 0, fun i => -(Gs s x t (x i)) • δm) with hb1
  have b0s : ContDiffOn ℝ ∞ b0 (Ioo (-τs) τs) := (contDiffOn_id.smul (contDiffOn_jet x I I0 E0s)).neg
  have b1s : ContDiffOn ℝ ∞ b1 (Ioo (-τs) τs) := by
    have G : ∀ i, ContDiffOn ℝ ∞ (fun t => Gs s x t (x i)) (Ioo (-τs) τs) := fun i =>
      ContDiffOn.sum fun j _ => ((contDiffOn_pi.1 sm) j).mul
        (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)).contDiffOn
    refine contDiffOn_const.prodMk (contDiffOn_const.prodMk (contDiffOn_pi.2 fun i => ?_))
    exact (G i).neg.smul (contDiffOn_const (c := δm))
  have surj : Function.Surjective (Tm x I I0 E 0) := surj_Tm D s0 τ0 Es E00 hi0
  obtain ⟨θ₁, θ0, hsol⟩ := exists_solution x I I0 τ0 Es b0s b1s (by simp [hb0]) surj ρ0
  refine ⟨θ₁, θ0, fun θ θp θlt => ?_⟩
  obtain ⟨t₂, t20, t2τ, w, ws, hw⟩ := hsol θ θp θlt
  set t₁ := min t₂ 1 with ht₁
  have t10 : 0 < t₁ := lt_min t20 one_pos
  have sub : ∀ t ∈ Ioo (-t₁) t₁, t ∈ Ioo (-t₂) t₂ := fun t ht => by
    have : t₁ ≤ t₂ := min_le_left _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have subs : ∀ t ∈ Ioo (-t₁) t₁, t ∈ Ioo (-τs) τs := fun t ht => by
    have := sub t ht
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ × EuclideanSpace ℝ ι → ℝ, ∀ p, A p = (∑ β, w p.1 β * E β p) + p.1 * E0 p :=
    ⟨_, fun _ => rfl⟩
  have As : ContDiffOn ℝ ∞ A (dom t₁) := by
    rw [show A = fun p => (∑ β, w p.1 β * E β p) + p.1 * E0 p from funext hA]
    have dsub : dom (ι := ι) t₁ ⊆ dom τs := fun p hp => ⟨subs _ hp.1, mem_univ _⟩
    refine ContDiffOn.add (ContDiffOn.sum fun β _ => ?_) (contDiffOn_fst.mul (E0s.mono dsub))
    have wm : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ ι => w p.1 β) (dom t₁) :=
      ((contDiffOn_pi.1 ws) β).comp (contDiffOn_fst (s := dom (ι := ι) t₁))
        fun p (hp : p ∈ dom t₁) => sub _ hp.1
    exact wm.mul ((Es β).mono dsub)
  have expansion : ∀ t ∈ Ioo (-t₁) t₁, ∀ z,
      Fh s x (fun y => 1 + hden (tauv (tauRef x a) t (w t)) y) (t, z) - Gs s x t z = t ^ 32 * A (t, z) :=
    fun t ht z => by rw [hA]; exact expn t (subs t ht) (w t) z
  refine ⟨t₁, t10, lt_of_le_of_lt (min_le_left _ _) t2τ, min_le_right _ _, w,
    ws.mono fun t ht => sub t ht, fun t ht => (hw t (sub t ht)).2, A, As, expansion, ?_⟩
  intro t ht
  have tI : t ∈ Ioo (-t₁) t₁ := ⟨by linarith [ht.1], ht.2⟩
  have tτ := subs t tI
  have sys := (hw t (sub t tI)).1
  rw [Tm_apply] at sys
  have pD : ∀ z : EuclideanSpace ℝ ι, (t, z) ∈ dom (ι := ι) τs := fun z => ⟨tτ, mem_univ _⟩
  have Esm : ∀ β, ContDiff ℝ ∞ fun z => E β (t, z) := by
    intro β; rw [← contDiffOn_univ]
    exact (Es β).comp (contDiffOn_const.prodMk contDiffOn_id) fun z _ => pD z
  have E0m : ContDiff ℝ ∞ fun z => E0 (t, z) := by
    rw [← contDiffOn_univ]
    exact E0s.comp (contDiffOn_const.prodMk contDiffOn_id) fun z _ => pD z
  have Asm : ContDiff ℝ ∞ fun z => A (t, z) := by
    rw [← contDiffOn_univ]
    exact As.comp (contDiffOn_const.prodMk contDiffOn_id) fun z _ => ⟨tI, mem_univ _⟩
  have Aval : ∀ z, A (t, z) = (∑ β, w t β * E β (t, z)) + t * E0 (t, z) := fun z => hA (t, z)
  obtain ⟨d1, d2⟩ := fderiv_comb (w t) (fun β z => E β (t, z)) (fun z => E0 (t, z)) t Esm E0m
    (fun z => A (t, z)) (funext Aval)
  have v0 : ∀ i ∈ (reps σ).erase i0, A (t, x i) = 0 := by
    intro i hi
    have h := congrArg (fun y : Jets ι I I0 => y.1 ⟨i, hi⟩) sys
    simp [jet, hb0, hb1, Prod.fst_sum, Finset.sum_apply] at h
    exact (Aval _).trans ((congrArg (· + t * E0 (t, x i)) h).trans (neg_add_cancel _))
  have v1 : ∀ i ∈ reps σ, ∀ k, fderiv ℝ (fun z => A (t, z)) (x i) (eι k) = 0 := by
    intro i hi k
    have h := congrArg (fun y : Jets ι I I0 => y.2.1 ⟨i, hi⟩ k) sys
    simp [jet, dz, hb0, hb1, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] at h
    rw [d1]
    simp [sum_apply, h]
  have v2 : ∀ i ∈ reps σ, ∀ k l, fderiv ℝ (fderiv ℝ fun z => A (t, z)) (x i) (eι k) (eι l)
      = -(θ * Gs s x t (x i)) * (if k = l then 1 else 0) := by
    intro i hi k l
    have h := congrArg (fun y : Jets ι I I0 => y.2.2 ⟨i, hi⟩) sys
    have e : (∑ β, w t β • jet x I I0 (E β) t).2.2 ⟨i, hi⟩
        = symP ι (∑ β, w t β • fun k l => fderiv ℝ (fderiv ℝ fun z => E β (t, z)) (x i) (eι k) (eι l)) := by
      rw [map_sum]
      simp only [map_smul, Prod.snd_sum, Finset.sum_apply]
      rfl
    have e0 : (b0 t + θ • b1 t).2.2 ⟨i, hi⟩
        = -(t • symP ι fun k l => fderiv ℝ (fderiv ℝ fun z => E0 (t, z)) (x i) (eι k) (eι l))
          + θ • -(Gs s x t (x i)) • δm := rfl
    rw [e, e0, eq_neg_add_iff_add_eq, ← map_smul, ← map_add] at h
    have hsum : symP ι (fun k l => fderiv ℝ (fderiv ℝ fun z => A (t, z)) (x i) (eι k) (eι l))
        = θ • -(Gs s x t (x i)) • δm := by
      rw [← h]
      refine congrArg (symP ι) (funext fun k => funext fun l => ?_)
      rw [d2]
      simp [sum_apply, add_comm]
    have sym : ∀ k l, fderiv ℝ (fderiv ℝ fun z => A (t, z)) (x i) (eι k) (eι l)
        = fderiv ℝ (fderiv ℝ fun z => A (t, z)) (x i) (eι l) (eι k) := fun k l =>
      (Asm.contDiffAt.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) _ _
    have := congrArg (fun M : symM ι => (M : ι → ι → ℝ) k l) hsum
    rw [symP_of_symm sym] at this
    refine this.trans ?_
    change θ * (-(Gs s x t (x i)) * (if k = l then 1 else 0)) = _
    ring
  intro i
  exact all_sites (σ := σ) (i0 := i0) (w := w t) (θ := θ) (A := fun z => A (t, z)) D S (hs t tτ).2
    (seven t tτ) tτ ht.1.ne' Asm (expansion t tI) hi0 v0 v1 v2 i

end SGF.CodeArr
