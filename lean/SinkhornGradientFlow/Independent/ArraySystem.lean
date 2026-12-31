module

public import SinkhornGradientFlow.Independent.ArraySolve

/-! # Lemma `ng:lem:code-array` (line 15969), step 7: the limit system and the expansion

The affine system at `t = 0` is solvable by the interpolation property, and
`F_{p_t} - G_t = t^{32} (Σ_β w_β E_β + t E_0)` for the targets with moments `m_q(α) + t^{32-|α|} w_α`. -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory MvPolynomial Finset
open scoped ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- the combinatorial and interpolation properties of the sites used in step 7 -/
structure ArrayData (x : Fin n → EuclideanSpace ℝ ι) (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : Prop where
  pos : ∀ i, 0 < a i
  sum_one : ∑ i, a i = 1
  opp : ∀ i, σ i ≠ i ∧ x (σ i) = -x i ∧ a (σ i) = a i
  injective : Function.Injective x
  interpolation : ∀ I : Finset (Fin n), (∀ i, i ∈ I ↔ σ i ∉ I) →
    ∀ (b : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ ι)
      (M : Fin n → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι), (∀ i, (M i).IsSymmetric) →
      ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ 32 ∧
        (∀ z : EuclideanSpace ℝ ι, MvPolynomial.eval (-z) P = MvPolynomial.eval z P) ∧ ∀ i ∈ I,
          let f : EuclideanSpace ℝ ι → ℝ := fun z => MvPolynomial.eval z P
          f (x i) = b i ∧ gradient f (x i) = w i ∧
            ∀ y z, iteratedFDeriv ℝ 2 f (x i) ![y, z] = ⟪M i y, z⟫

variable {x : Fin n → EuclideanSpace ℝ ι} {a : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}

/-- one site of each pair -/
def reps (σ : Equiv.Perm (Fin n)) : Finset (Fin n) := Finset.univ.filter fun i => i < σ i

lemma ArrayData.invol (D : ArrayData x a σ) (i : Fin n) : σ (σ i) = i :=
  D.injective (by rw [(D.opp _).2.1, (D.opp _).2.1, neg_neg])

lemma ArrayData.mem_reps (D : ArrayData x a σ) (i : Fin n) : i ∈ reps σ ↔ σ i ∉ reps σ := by
  simp only [reps, mem_filter, Finset.mem_univ, true_and, D.invol, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (D.opp i).1.symm⟩

lemma ArrayData.ne (D : ArrayData x a σ) : Nonempty (Fin n) := by
  by_contra h
  have := D.sum_one
  rw [not_nonempty_iff] at h
  simp at this

/-- a sum of an even quantity is twice the sum over the representatives -/
lemma ArrayData.sum_even (D : ArrayData x a σ) (f : Fin n → ℝ) (hf : ∀ i, f (σ i) = f i) :
    ∑ i, f i = 2 * ∑ i ∈ reps σ, f i := by
  have h : ∑ i ∈ Finset.univ.filter (fun i => i ∉ reps σ), f i = ∑ i ∈ reps σ, f i := by
    refine sum_nbij' σ σ (fun i hi => ?_) (fun i hi => ?_) (fun i _ => D.invol i) (fun i _ => D.invol i)
      (fun i _ => (hf i).symm)
    · simp only [mem_filter, Finset.mem_univ, true_and] at hi
      exact not_not.1 (mt (D.mem_reps i).2 hi)
    · simp only [mem_filter, Finset.mem_univ, true_and]
      exact (D.mem_reps i).1 hi
  rw [two_mul]
  nth_rewrite 2 [← h]
  rw [← sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ reps σ), filter_univ_mem]

lemma Gs_neg {s : ℝ → Fin n → ℝ} {t : ℝ} (hx : ∀ i, x (σ i) = -x i) (hs : ∀ i, s t (σ i) = s t i)
    (y : EuclideanSpace ℝ ι) : Gs s x t (-y) = Gs s x t y := by
  rw [Gs, Gs, ← Equiv.sum_comp σ fun j => s t j * Real.exp (t * ⟪y, x j⟫)]
  exact sum_congr rfl fun j _ => by rw [hs, hx, inner_neg_left, inner_neg_right]

/-- `F_h` is even for even `h` -/
lemma Fh_neg {s : ℝ → Fin n → ℝ} {t : ℝ} (hx : ∀ i, x (σ i) = -x i) (hs : ∀ i, s t (σ i) = s t i)
    {h : EuclideanSpace ℝ ι → ℝ} (ev : ∀ y, h (-y) = h y) (z : EuclideanSpace ℝ ι) :
    Fh s x h (t, -z) = Fh s x h (t, z) := by
  have inv : (stdGaussian (EuclideanSpace ℝ ι)).map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ ι))
      = stdGaussian (EuclideanSpace ℝ ι) := stdGaussian_map _
  set e := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ ι)).toHomeomorph.toMeasurableEquiv with he
  have h1 := integral_map_equiv e (μ := stdGaussian (EuclideanSpace ℝ ι))
    (fun y => ker s x (t, z) y * h y)
  have h2 : (stdGaussian (EuclideanSpace ℝ ι)).map e = stdGaussian (EuclideanSpace ℝ ι) := inv
  rw [h2] at h1
  rw [Fh, Fh, h1]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have ey : e y = -y := rfl
  simp only [ey, ker, inner_neg_left, inner_neg_right, ev, Gs_neg hx hs]

/-- the target moments relative to `γ` -/
def tauv (τr : Idx ι → ℝ) (t : ℝ) (w : Idx ι → ℝ) : Idx ι → ℝ := by
  classical exact fun β => τr β + if β = idx0 then 0 else t ^ (32 - β.1.degree) * w β

/-- the moments of the array minus those of `γ` -/
def tauRef (x : Fin n → EuclideanSpace ℝ ι) (a : Fin n → ℝ) : Idx ι → ℝ :=
  fun β => (∑ i, a i * monomialAt β.1 (x i)) - mom β.1 (fun _ : EuclideanSpace ℝ ι => 1)

lemma mom_zero_one : mom (0 : ι →₀ ℕ) (fun _ : EuclideanSpace ℝ ι => (1 : ℝ)) = 1 := by
  simp [mom, monomialAt]

lemma tauRef_idx0 (hs : ∑ i, a i = 1) : tauRef x a idx0 = 0 := by
  rw [tauRef, show (idx0 : Idx ι).1 = 0 from rfl, mom_zero_one]
  simp [monomialAt, hs]

variable [DecidableEq ι]

lemma hden_neg (m : Idx ι → ℝ) (y : EuclideanSpace ℝ ι) : hden m (-y) = hden m y := gm_neg _ _

lemma hden_tauv (τr : Idx ι → ℝ) (t : ℝ) (w : Idx ι → ℝ) (y : EuclideanSpace ℝ ι) :
    hden (tauv τr t w) y = hden τr y
      + ∑ β : Idx ι, (if β = idx0 then 0 else t ^ (32 - β.1.degree) * w β) * hden (Pi.single β 1) y := by
  set c : Idx ι → ℝ := fun β => if β = idx0 then 0 else t ^ (32 - β.1.degree) * w β with hc
  have e : tauv τr t w = τr + ∑ β, c β • (Pi.single β 1 : Idx ι → ℝ) := by
    funext γ
    rw [Pi.add_apply, Finset.sum_apply, sum_eq_single γ]
    · simp [tauv, hc]
    · exact fun β _ h => by simp [Pi.single_eq_of_ne (Ne.symm h)]
    · exact fun h => absurd (Finset.mem_univ _) h
  have lin : ∀ v v' : Idx ι → ℝ, gm (v + v') y = gm v y + gm v' y := fun v v' => by
    simp only [gm, Pi.add_apply, add_mul, sum_add_distrib]
  have sc : ∀ (r : ℝ) (v : Idx ι → ℝ), gm (r • v) y = r * gm v y := fun r v => by
    simp only [gm, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  have su : ∀ (S : Finset (Idx ι)) (f : Idx ι → Idx ι → ℝ), gm (∑ β ∈ S, f β) y = ∑ β ∈ S, gm (f β) y := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [gm]
    | insert b S hb ih => rw [sum_insert hb, sum_insert hb, lin, ih]
  rw [hden, e, Matrix.mulVec_add, lin, Matrix.mulVec_sum, su]
  congr 1
  exact sum_congr rfl fun β _ => by rw [Matrix.mulVec_smul, sc]; rfl

lemma expLe_hden (m : Idx ι → ℝ) : ExpLe (hden m : EuclideanSpace ℝ ι → ℝ) := expLe_gm _

/-- **the limit system is solvable**, by the interpolation property of the array -/
theorem surj_Tm (D : ArrayData x a σ) {s : ℝ → Fin n → ℝ} (s0 : s 0 = a) {τs : ℝ} (τ0 : 0 < τs)
    {E : Idx ι → ℝ × EuclideanSpace ℝ ι → ℝ} (Es : ∀ β, ContDiffOn ℝ ∞ (E β) (dom τs))
    (E00 : ∀ β z, E β (0, z) = if β = idx0 then 0 else cof s x β.1 (0, z))
    {i0 : Fin n} (hi0 : i0 ∈ reps σ) : Function.Surjective (Tm x (reps σ) ((reps σ).erase i0) E 0) := by
  set I := reps σ with hI
  set I0 := I.erase i0 with hI0
  have m0 : (0 : ℝ) ∈ Ioo (-τs) τs := ⟨neg_neg_of_pos τ0, τ0⟩
  have z0 : ∀ z : EuclideanSpace ℝ ι, ((0 : ℝ), z) ∈ dom (ι := ι) τs := fun z => ⟨m0, mem_univ _⟩
  rintro ⟨yb, yg, yH⟩
  set b' : Fin n → ℝ := fun i => if h : i ∈ I0 then yb ⟨i, h⟩ else 0 with hb'
  set b : Fin n → ℝ := fun i => if i = i0 then -(∑ j ∈ I0, a j * b' j) / a i0 else b' i with hb
  set g : Fin n → EuclideanSpace ℝ ι := fun i =>
    if h : i ∈ I then WithLp.toLp 2 (yg ⟨i, h⟩) else 0 with hg
  set H : Fin n → Matrix ι ι ℝ := fun i =>
    if h : i ∈ I then Matrix.of ((yH ⟨i, h⟩ : symM ι) : ι → ι → ℝ) else 0 with hH
  have Hs : ∀ i, (H i).IsHermitian := by
    intro i
    refine Matrix.IsHermitian.ext fun k l => ?_
    by_cases h : i ∈ I
    · simp only [hH, dif_pos h, Matrix.of_apply, star_trivial]
      exact (yH ⟨i, h⟩).2 l k
    · simp [hH, dif_neg h]
  obtain ⟨P, deg, ev_even, hP⟩ := D.interpolation I D.mem_reps b g (fun i => Matrix.toEuclideanLin (H i))
    (fun i => Matrix.isSymmetric_toEuclideanLin_iff.2 (Hs i))
  have even' : ∀ z : EuclideanSpace ℝ ι, ev P (-z) = ev P z := fun z => ev_even z
  have mean : ∑ i, a i * ev P (x i) = 0 := by
    rw [D.sum_even _ fun i => by rw [(D.opp i).2.2, (D.opp i).2.1, even'], ← hI]
    have : ∑ i ∈ I, a i * ev P (x i) = ∑ i ∈ I, a i * b i :=
      sum_congr rfl fun i hi => congrArg _ (hP i hi).1
    rw [this, ← sum_erase_add I _ hi0, ← hI0]
    have : ∑ i ∈ I0, a i * b i = ∑ i ∈ I0, a i * b' i :=
      sum_congr rfl fun i hi => by rw [hb]; simp [(mem_erase.1 hi).1]
    rw [this]
    have : b i0 = -(∑ j ∈ I0, a j * b' j) / a i0 := by simp [hb]
    rw [this, mul_div_cancel₀ _ (D.pos i0).ne']
    ring
  obtain ⟨w, w0, rep⟩ := exists_cof_expansion (x := x) s0 D.sum_one σ (fun i => (D.opp i).2.1)
    (fun i => (D.opp i).2.2) P deg even' mean
  refine ⟨w, ?_⟩
  set f : EuclideanSpace ℝ ι → ℝ := fun z => ev P z with hf
  have fsum : f = fun z => ∑ β, w β * E β (0, z) := by
    funext z
    refine (rep z).trans (sum_congr rfl fun β _ => ?_)
    rw [E00]
    by_cases h : β = idx0
    · rw [if_pos h, h, w0, zero_mul, zero_mul]
    · rw [if_neg h]
  have Esm : ∀ β, ContDiff ℝ ∞ fun z => E β (0, z) := by
    intro β
    rw [← contDiffOn_univ]
    exact (Es β).comp (contDiffOn_const.prodMk contDiffOn_id) fun z _ => z0 z
  have d1 : ∀ z, fderiv ℝ f z = ∑ β, w β • fderiv ℝ (fun z => E β (0, z)) z := by
    intro z
    rw [fsum, fderiv_fun_sum fun β _ => ?_]
    · exact sum_congr rfl fun β _ => fderiv_const_mul (((Esm β).differentiable (by simp)) z) _
    · exact ((((Esm β).differentiable (by simp)) z).const_mul _)
  have Esm' : ∀ β, ContDiff ℝ ∞ (fderiv ℝ fun z => E β (0, z)) := fun β =>
    (Esm β).fderiv_right (by norm_num)
  have d2 : ∀ z, fderiv ℝ (fderiv ℝ f) z = ∑ β, w β • fderiv ℝ (fderiv ℝ fun z => E β (0, z)) z := by
    intro z
    have : fderiv ℝ f = fun z => ∑ β, w β • fderiv ℝ (fun z => E β (0, z)) z := funext d1
    rw [this, fderiv_fun_sum fun β _ => ?_]
    · exact sum_congr rfl fun β _ => fderiv_fun_const_smul (((Esm' β).differentiable (by simp)) z) _
    · exact ((((Esm' β).differentiable (by simp)) z).fun_const_smul (w β))
  rw [Tm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    have iI : (i : Fin n) ∈ I := mem_of_mem_erase i.2
    have : f (x i) = yb i := by
      rw [hf]
      refine (hP i iI).1.trans ?_
      have ne : (i : Fin n) ≠ i0 := (mem_erase.1 i.2).1
      simp [hb, hb', ne]
    change _ = yb i
    rw [← this, congrFun fsum (x i)]
    simp [jet, Prod.fst_sum]
  · funext i k
    have key : fderiv ℝ f (x i) (eι k) = yg i k := by
      have gr := (hP i i.2).2.1
      have : fderiv ℝ f (x i) (eι k) = ⟪gradient f (x i), eι k⟫ := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [this, show gradient f (x i) = g i from gr]
      simp [hg, eι, EuclideanSpace.inner_single_right]
    change _ = yg i k
    rw [← key, d1]
    simp [jet, dz, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, sum_apply]
  · funext i
    have key : ∀ k l, fderiv ℝ (fderiv ℝ f) (x i) (eι k) (eι l) = (yH i : ι → ι → ℝ) k l := by
      intro k l
      have h2 := (hP i i.2).2.2 (eι k) (eι l)
      rw [show (fun z : EuclideanSpace ℝ ι => MvPolynomial.eval z P) = f from rfl,
        iteratedFDeriv_two_apply] at h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
      rw [h2]
      have : (yH i : ι → ι → ℝ) k l = (yH i : ι → ι → ℝ) l k := (yH i).2 k l
      rw [this]
      simp [hH, eι, EuclideanSpace.inner_single_right, Matrix.toLpLin_apply]
    have e : (∑ β, w β • jet x I I0 (E β) 0).2.2 i
        = symP ι (∑ β, w β • fun k l => fderiv ℝ (fderiv ℝ fun z => E β (0, z)) (x i) (eι k) (eι l)) := by
      rw [map_sum]
      simp only [map_smul, Prod.snd_sum, Finset.sum_apply]
      rfl
    rw [e]
    have e2 : (∑ β, w β • fun k l => fderiv ℝ (fderiv ℝ fun z => E β (0, z)) (x i) (eι k) (eι l))
        = (yH i : ι → ι → ℝ) := by
      funext k l
      rw [← key, d2]
      simp [Finset.sum_apply, sum_apply]
    rw [e2]
    exact Subtype.ext (symP_of_symm (yH i).2)

/-- **the expansion of `F_{p_t} - G_t`** -/
theorem exists_expansion (D : ArrayData x a σ) {s : ℝ → Fin n → ℝ} {τs : ℝ} (S : Scal s τs)
    (eq : ∀ t ∈ Ioo (-τs) τs, ∀ i, s t i * Gs s x t (x i) = a i) (s0 : s 0 = a) :
    ∃ (E : Idx ι → ℝ × EuclideanSpace ℝ ι → ℝ) (E0 : ℝ × EuclideanSpace ℝ ι → ℝ),
      (∀ β, ContDiffOn ℝ ∞ (E β) (dom τs)) ∧ ContDiffOn ℝ ∞ E0 (dom τs) ∧
      (∀ β z, E β (0, z) = if β = idx0 then 0 else cof s x β.1 (0, z)) ∧
      ∀ t ∈ Ioo (-τs) τs, ∀ (w : Idx ι → ℝ) (z : EuclideanSpace ℝ ι),
        Fh s x (fun y => 1 + hden (tauv (tauRef x a) t w) y) (t, z) - Gs s x t z
          = t ^ 32 * ((∑ β, w β * E β (t, z)) + t * E0 (t, z)) := by
  set τr := tauRef x a with hτr
  have e1 : ExpLe fun y : EuclideanSpace ℝ ι => 1 + hden τr y := by
    obtain ⟨m, H, d, hb⟩ := expLe_hden (ι := ι) τr
    obtain ⟨C, -, hC⟩ := bounded_deriv_gm (ι := ι) 0
    refine .of_bounded (measurable_const.add m) (H := 1 + C * ‖(gram ι)⁻¹.mulVec τr‖) fun y => ?_
    refine (abs_add_le _ _).trans (add_le_add (by simp) ?_)
    have := hC ((gram ι)⁻¹.mulVec τr) y
    rwa [norm_iteratedFDeriv_zero] at this
  obtain ⟨Qr, Qrs, hQr⟩ := expand_Fh (x := x) S e1
  obtain ⟨Qq, Qqs, hQq⟩ := expand_finite (x := x) S a x
  choose Q Qs hQ using fun β : Idx ι => expand_Fh (x := x) S (expLe_hden (ι := ι) (Pi.single β 1))
  set E : Idx ι → ℝ × EuclideanSpace ℝ ι → ℝ := fun β p =>
    if β = idx0 then 0 else cof s x β.1 p + p.1 ^ (33 - β.1.degree) * Q β p with hE
  have Es : ∀ β, ContDiffOn ℝ ∞ (E β) (dom τs) := by
    intro β
    by_cases h : β = idx0
    · have : E β = fun _ => 0 := funext fun p => if_pos h
      rw [this]; exact contDiffOn_const
    · have : E β = fun p => cof s x β.1 p + p.1 ^ (33 - β.1.degree) * Q β p := funext fun p => if_neg h
      rw [this]
      exact (contDiffOn_cof S _).add ((contDiff_fst.pow _).contDiffOn.mul (Qs β))
  refine ⟨E, fun p => Qr p - Qq p, Es, Qrs.sub Qqs, fun β z => ?_, fun t tτ w z => ?_⟩
  · by_cases h : β = idx0
    · simp [hE, h]
    · have h33 : 33 - β.1.degree ≠ 0 := by have := (mem_evenSet.1 β.2).1; omega
      simp [hE, h, zero_pow h33]
  have pD : (t, z) ∈ dom (ι := ι) τs := ⟨tτ, mem_univ _⟩
  set c : Idx ι → ℝ := fun β => if β = idx0 then 0 else t ^ (32 - β.1.degree) * w β with hc
  have kl := expLe_ker (x := x) S pD
  have split : Fh s x (fun y => 1 + hden (tauv τr t w) y) (t, z)
      = Fh s x (fun y => 1 + hden τr y) (t, z) + ∑ β, c β * Fh s x (hden (Pi.single β 1)) (t, z) := by
    simp only [Fh]
    have e : (fun y => ker s x (t, z) y * (1 + hden (tauv τr t w) y))
        = fun y => ker s x (t, z) y * (1 + hden τr y)
          + ∑ β, c β * (ker s x (t, z) y * hden (Pi.single β 1) y) := by
      funext y
      rw [hden_tauv, ← add_assoc, mul_add, mul_sum]
      congr 1
      exact sum_congr rfl fun β _ => by rw [hc]; ring
    have i1 : ∀ β : Idx ι, Integrable (fun y => c β * (ker s x (t, z) y * hden (Pi.single β 1) y))
        (stdGaussian (EuclideanSpace ℝ ι)) := fun β => ((kl.mul (expLe_hden _)).integrable).const_mul _
    rw [e, integral_add (kl.mul e1).integrable (integrable_finsetSum _ fun β _ => i1 β),
      integral_finsetSum _ fun β _ => i1 β]
    exact congrArg _ (sum_congr rfl fun β _ => integral_const_mul _ _)
  have G : Gs s x t z = ∑ j, a j * ker s x (t, z) (x j) := by
    rw [Gs]
    refine sum_congr rfl fun j _ => ?_
    have h := eq t tτ j
    have G0 := (S.Gs_pos tτ (x j) (x := x)).ne'
    rw [ker, ← h]
    field_simp
  have m1 : polyF s x (fun α => mom α fun y => 1 + hden τr y) (t, z)
      = polyF s x (fun α => ∑ j, a j * monomialAt α (x j)) (t, z) := by
    refine sum_congr rfl fun k hk => congrArg _ (sum_congr rfl fun α hα => congrArg _ ?_)
    have dα : α.degree = k := mem_degs.1 hα
    have k32 : α.degree ≤ 32 := by have := Finset.mem_range.1 hk; omega
    have madd : mom α (fun y => 1 + hden τr y)
        = mom α (fun _ : EuclideanSpace ℝ ι => 1) + mom α (hden τr) := by
      simp only [mom, mul_add]
      exact integral_add ((expLe_monomial α).mul (expLe_const 1)).integrable
        ((expLe_monomial α).mul (expLe_hden _)).integrable
    refine madd.trans ?_
    rcases Nat.even_or_odd α.degree with h | h
    · have m : α ∈ evenSet ι := mem_evenSet.2 ⟨k32, h⟩
      have := mom_hden τr ⟨α, m⟩
      rw [this, hτr, tauRef]; ring
    · rw [mom_odd (fun _ => rfl) h, mom_odd (hden_neg τr) h, zero_add]
      have neg : ∑ j, a j * monomialAt α (x j) = -∑ j, a j * monomialAt α (x j) := by
        conv_lhs => rw [← Equiv.sum_comp σ]
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [(D.opp j).2.2, (D.opp j).2.1, monomialAt_neg, h.neg_one_pow]; ring
      linarith
  have m2 : ∀ β : Idx ι, polyF s x (fun α => mom α (hden (Pi.single β 1))) (t, z)
      = t ^ β.1.degree * cof s x β.1 (t, z) := by
    intro β
    have h32 := (mem_evenSet.1 β.2).1
    have val : ∀ α : ι →₀ ℕ, α.degree ≤ 32 → mom α (hden (Pi.single β 1)) = if α = β.1 then 1 else 0 := by
      intro α hα
      rcases Nat.even_or_odd α.degree with h | h
      · have m : α ∈ evenSet ι := mem_evenSet.2 ⟨hα, h⟩
        have := mom_hden (Pi.single β 1) ⟨α, m⟩
        rw [this]
        by_cases e : α = β.1
        · have : (⟨α, m⟩ : Idx ι) = β := Subtype.ext e
          rw [if_pos e, this, Pi.single_eq_same]
        · rw [if_neg e, Pi.single_eq_of_ne fun h => e (congrArg Subtype.val h)]
      · rw [mom_odd (hden_neg _) h, if_neg]
        rintro rfl
        exact (Nat.not_even_iff_odd.2 h) (mem_evenSet.1 β.2).2
    rw [polyF, sum_eq_single β.1.degree]
    · rw [sum_eq_single β.1]
      · rw [val β.1 h32, if_pos rfl, mul_one]
      · intro α hα h
        rw [val α (by rw [mem_degs.1 hα]; exact h32), if_neg h, mul_zero]
      · exact fun h => absurd (mem_degs.2 rfl) h
    · intro k hk h
      have : ∑ α ∈ degs ι k, cof s x α (t, z) * mom α (hden (Pi.single β 1)) = 0 := by
        refine sum_eq_zero fun α hα => ?_
        have dα : α.degree = k := mem_degs.1 hα
        have k32 : α.degree ≤ 32 := by have := Finset.mem_range.1 hk; omega
        rw [val α k32, if_neg (fun e => h (by rw [← dα, e])), mul_zero]
      rw [this, mul_zero]
    · exact fun h => absurd (Finset.mem_range.2 (by omega)) h
  have m3 : ∑ β, c β * Fh s x (hden (Pi.single β 1)) (t, z) = ∑ β, t ^ 32 * (w β * E β (t, z)) := by
    refine sum_congr rfl fun β _ => ?_
    by_cases h : β = idx0
    · simp [hc, hE, h]
    · have h32 := (mem_evenSet.1 β.2).1
      rw [hQ β _ pD, m2 β]
      have c1 : c β = t ^ (32 - β.1.degree) * w β := if_neg h
      have c2 : E β (t, z) = cof s x β.1 (t, z) + t ^ (33 - β.1.degree) * Q β (t, z) := if_neg h
      rw [c1, c2]
      have p1 : t ^ (32 - β.1.degree) * t ^ β.1.degree = t ^ 32 := by
        rw [← pow_add, Nat.sub_add_cancel h32]
      have p2 : t ^ (32 - β.1.degree) * t ^ 33 = t ^ 32 * t ^ (33 - β.1.degree) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination (w β * cof s x β.1 (t, z)) * p1 + (w β * Q β (t, z)) * p2
  rw [split, G, hQr _ pD, hQq _ pD, m1, m3, ← mul_sum]
  ring

end SGF.CodeArr
