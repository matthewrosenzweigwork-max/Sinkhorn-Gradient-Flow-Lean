module
public import SinkhornGradientFlow.Independent.QuadratureMoments
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Field.ZMod

/-!
# Lemma C.4, `ng:lem:code-quadrature` (line 15878)

Exact quadrature nodes (from `exists_quadrature`) are perturbed on the level set of the first `r`
moments until the frequency determinants do not vanish.  The level set is moved through the open
mapping property of the map (selected coordinates, moments).
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Function Matrix
open scoped NNReal
namespace SGF.Quad

/-- the frequency matrix: two polynomials of degree at most `52` evaluated at `106` nodes -/
noncomputable def freqMat {R : Type*} [CommRing R] (ω x : Fin 53 ⊕ Fin 53 → R) :
    Matrix (Fin 53 ⊕ Fin 53) (Fin 53 ⊕ Fin 53) R :=
  Matrix.of fun i => Sum.elim (fun k : Fin 53 => x i ^ (k : ℕ)) fun k : Fin 53 => ω i * x i ^ (k : ℕ)

lemma freqMat_mulVec {R : Type*} [CommRing R] (ω x c : Fin 53 ⊕ Fin 53 → R) (i) :
    (freqMat ω x *ᵥ c) i = (∑ k : Fin 53, x i ^ (k : ℕ) * c (.inl k))
      + ω i * ∑ k : Fin 53, x i ^ (k : ℕ) * c (.inr k) := by
  simp only [mulVec, dotProduct, freqMat, of_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Finset.mul_sum, mul_assoc]

lemma freqMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (ω x : Fin 53 ⊕ Fin 53 → R) :
    f.mapMatrix (freqMat ω x) = freqMat (f ∘ ω) (f ∘ x) := by
  ext i (k | k) <;> simp [freqMat]

/-- at paired nodes with different phases the determinant does not vanish -/
lemma det_freqMat_ne_zero (ω : Fin 53 ⊕ Fin 53 → ℂ) (hω : ∀ j, ω (.inl j) ≠ ω (.inr j)) :
    (freqMat ω (fun i => ((Sum.elim id id i : Fin 53) : ℂ))).det ≠ 0 := by
  intro h
  obtain ⟨c, hc0, hc⟩ := exists_mulVec_eq_zero_iff.2 h
  set t : Fin 53 → ℂ := fun j => (j : ℂ) with ht
  have htinj : Injective t := fun a b h => Fin.ext (Nat.cast_injective h)
  have hV : ∀ b : Fin 53 → ℂ, (∀ j, ∑ k : Fin 53, t j ^ (k : ℕ) * b k = 0) → b = 0 := by
    intro b hb
    refine eq_zero_of_mulVec_eq_zero (M := vandermonde t) (det_vandermonde_ne_zero_iff.2 htinj) ?_
    funext j
    simpa [mulVec, dotProduct, vandermonde_apply] using hb j
  have key : ∀ j, (∑ k : Fin 53, t j ^ (k : ℕ) * c (.inr k) = 0)
      ∧ ∑ k : Fin 53, t j ^ (k : ℕ) * c (.inl k) = 0 := by
    intro j
    have h1 := congrFun hc (.inl j)
    have h2 := congrFun hc (.inr j)
    rw [freqMat_mulVec, Pi.zero_apply] at h1 h2
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at h1 h2
    have h3 : (ω (.inl j) - ω (.inr j)) * ∑ k : Fin 53, t j ^ (k : ℕ) * c (.inr k) = 0 := by
      simp only [ht]; linear_combination h1 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (hω j))
    refine ⟨h4, ?_⟩
    simp only [ht] at h4 ⊢
    rw [h4, mul_zero, add_zero] at h1
    exact h1
  have hr := hV (fun k => c (.inr k)) fun j => (key j).1
  have hl := hV (fun k => c (.inl k)) fun j => (key j).2
  refine hc0 (funext fun i => ?_)
  rcases i with k | k
  · exact congrFun hl k
  · exact congrFun hr k

/-- a nonzero complex polynomial does not vanish on a real neighbourhood -/
lemma exists_real_eval_ne_zero {ι : Type*} [Finite ι] (F : MvPolynomial ι ℂ) (hF : F ≠ 0)
    (x0 : ι → ℝ) (N : Set (ι → ℝ)) (hN : N ∈ 𝓝 x0) :
    ∃ x ∈ N, MvPolynomial.eval (fun i => (x i : ℂ)) F ≠ 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN
  by_contra hcon
  push Not at hcon
  refine hF (MvPolynomial.funext_set (fun i => (fun t : ℝ => (t : ℂ)) '' Metric.ball (x0 i) ε)
    (fun i => ?_) fun z hz => ?_)
  · refine Set.Infinite.image Complex.ofReal_injective.injOn ?_
    rw [Real.ball_eq_Ioo]
    exact Ioo_infinite (by linarith)
  · rw [map_zero]
    choose x hx hxz using fun i => hz i (mem_univ i)
    have hxN : x ∈ N := by
      refine hb ?_
      rw [ball_pi x0 hε]
      exact fun i _ => hx i
    have := hcon x hxN
    rwa [show (fun i => (x i : ℂ)) = z from funext hxz] at this

/-- the selected coordinates and the moments are locally independent -/
lemma map_nhds_moments {Z : Type*} [Fintype Z] {ι : Type*} [Fintype ι] (r : ℕ) (e : ι ⊕ Fin r → Z)
    (he : Injective e) (h0 : Z → ℝ) (hinj : Injective h0) :
    map (fun h : Z → ℝ => ((fun i => h (e (.inl i))), fun k : Fin r => ∑ s, h s ^ ((k : ℕ) + 1)))
      (𝓝 h0) = 𝓝 ((fun i => h0 (e (.inl i))), fun k : Fin r => ∑ s, h0 s ^ ((k : ℕ) + 1)) := by
  classical
  set L1 : (Z → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e (.inl i)) with hL1
  set L2 : (Z → ℝ) →L[ℝ] (Fin r → ℝ) := ContinuousLinearMap.pi fun k =>
    ∑ s, ((((k : ℕ) + 1 : ℕ) : ℝ) * h0 s ^ (k : ℕ)) • ContinuousLinearMap.proj s with hL2
  have hd : HasStrictFDerivAt (fun h : Z → ℝ =>
      ((fun i => h (e (.inl i))), fun k : Fin r => ∑ s, h s ^ ((k : ℕ) + 1))) (L1.prod L2) h0 := by
    refine HasStrictFDerivAt.prodMk ?_ ?_
    · exact L1.hasStrictFDerivAt
    · refine hasStrictFDerivAt_pi.2 fun k => ?_
      refine HasStrictFDerivAt.fun_sum fun s _ => ?_
      have := (hasStrictFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Z => ℝ) s h0).pow ((k : ℕ) + 1)
      simpa using this
  refine hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun ⟨a, b⟩ => ?_)
  -- solve for the `r` dependent coordinates
  set t : Fin r → ℝ := fun j => h0 (e (.inr j)) with ht
  have htinj : Injective t := fun x y h => by
    exact Sum.inr_injective (he (hinj h))
  set M : Matrix (Fin r) (Fin r) ℝ :=
    diagonal (fun k : Fin r => (((k : ℕ) + 1 : ℕ) : ℝ)) * (vandermonde t)ᵀ with hM
  have hMdet : M.det ≠ 0 := by
    rw [hM, det_mul, det_diagonal, det_transpose]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => ?_) (det_vandermonde_ne_zero_iff.2 htinj)
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (Ne.isUnit hMdet))
    (fun k => b k - ∑ i, (((k : ℕ) + 1 : ℕ) : ℝ) * h0 (e (.inl i)) ^ (k : ℕ) * a i)
  set d : Z → ℝ := extend e (Sum.elim a c) 0 with hd'
  have hde : ∀ x, d (e x) = Sum.elim a c x := fun x => he.extend_apply _ _ x
  refine ⟨d, Prod.ext ?_ ?_⟩
  · funext i
    exact hde (.inl i)
  · funext k
    have h1 : L2 d k = ∑ s, (((k : ℕ) + 1 : ℕ) : ℝ) * h0 s ^ (k : ℕ) * d s := by
      simp [hL2]
    change L2 d k = b k
    rw [h1, ← Fintype.sum_of_injective e he (fun x => (((k : ℕ) + 1 : ℕ) : ℝ)
        * h0 (e x) ^ (k : ℕ) * Sum.elim a c x) (fun s => (((k : ℕ) + 1 : ℕ) : ℝ)
        * h0 s ^ (k : ℕ) * d s) (fun s hs => by
          rw [hd', extend_apply' _ _ _ (by simpa using hs), Pi.zero_apply, mul_zero])
        (fun x => by rw [hde]), Fintype.sum_sum_type]
    have h2 := congrFun hc k
    have h3 : (M *ᵥ c) k = ∑ j, (((k : ℕ) + 1 : ℕ) : ℝ) * h0 (e (.inr j)) ^ (k : ℕ) * c j := by
      rw [hM, ← mulVec_mulVec, mulVec_diagonal]
      simp only [mulVec, dotProduct, transpose_apply, vandermonde_apply, Finset.mul_sum, ht,
        mul_assoc]
    rw [h3] at h2
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h2]
    ring

theorem code_quadrature_aux (B : ℝ) (hB : 0 < B) (r : ℕ) (hr : 120 ≤ r) : ∃ J₀ : ℕ, ∀ J : ℕ, J.Prime → J₀ ≤ J →
    ∀ [NeZero J], ∃ h : ZMod J → ℝ, Function.Injective h ∧
      (∀ k ≤ r, (J : ℝ)⁻¹ * ∑ s, h s ^ k = ∫ x, x ^ k ∂(gaussianReal 0 ⟨B ^ 2, sq_nonneg B⟩)) ∧
      ∀ n : ZMod J, n ≠ 0 → ∀ P Q : Polynomial ℂ, P.natDegree ≤ 52 → Q.natDegree ≤ 52 →
        (∀ s : ZMod J, P.eval (h s : ℂ) +
          Complex.exp (2 * Real.pi * Complex.I * (n * s : ZMod J).val / J) * Q.eval (h s : ℂ) = 0) →
        P = 0 ∧ Q = 0 := by
  obtain ⟨J₁, hJ₁⟩ := exists_quadrature B r hB
  refine ⟨max J₁ (106 + r), fun J hJp hJ _ => ?_⟩
  have : Fact J.Prime := ⟨hJp⟩
  obtain ⟨g, hg, hgm⟩ := hJ₁ J ((le_max_left _ _).trans hJ)
  set q : Fin J ≃ ZMod J := (ZMod.finEquiv J).toEquiv with hq
  set h0 : ZMod J → ℝ := g ∘ q.symm with hh0
  have h0inj : Injective h0 := hg.comp q.symm.injective
  have h0m : ∀ k : Fin r, ∑ s, h0 s ^ ((k : ℕ) + 1) = J * ∫ x, x ^ ((k : ℕ) + 1) ∂(gam B) := by
    intro k
    rw [← hgm k]
    exact Equiv.sum_comp q.symm fun s => g s ^ ((k : ℕ) + 1)
  obtain ⟨e⟩ : Nonempty ((Fin 53 ⊕ Fin 53) ⊕ Fin r ↪ ZMod J) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [ZMod.card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact (le_max_right _ _).trans hJ
  -- the frequency polynomials
  set ω : ZMod J → ZMod J → ℂ := fun n s =>
    Complex.exp (2 * Real.pi * Complex.I * (n * s : ZMod J).val / J) with hω
  have hωne : ∀ n : ZMod J, n ≠ 0 → Injective (ω n) := by
    intro n hn s t hst
    have hζ := Complex.isPrimitiveRoot_exp J (NeZero.ne J)
    have e1 : ∀ a : ZMod J, Complex.exp (2 * Real.pi * Complex.I * a.val / J)
        = Complex.exp (2 * Real.pi * Complex.I / J) ^ a.val := fun a => by
      rw [← Complex.exp_natCast_mul]; congr 1; ring
    simp only [hω, e1] at hst
    have h2 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hst
    exact mul_left_cancel₀ hn (ZMod.val_injective J h2)
  set F : ZMod J → MvPolynomial (Fin 53 ⊕ Fin 53) ℂ := fun n =>
    (freqMat (fun i => MvPolynomial.C (ω n (e (.inl i)))) MvPolynomial.X).det with hF
  have hFe : ∀ (n : ZMod J) (z : Fin 53 ⊕ Fin 53 → ℂ), MvPolynomial.eval z (F n)
      = (freqMat (fun i => ω n (e (.inl i))) z).det := by
    intro n z
    simp only [hF]
    rw [RingHom.map_det, freqMat_map]
    congr 2
    · funext i; simp
    · funext i; simp
  have hF0 : ∏ n ∈ Finset.univ.erase (0 : ZMod J), F n ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun n hn h => ?_
    have h1 := det_freqMat_ne_zero (fun i => ω n (e (.inl i))) fun j h =>
      absurd (e.injective (hωne n (Finset.mem_erase.1 hn).1 h |> fun x => x))
        (by simp)
    refine h1 ?_
    rw [← hFe, h, map_zero]
  -- perturb on the level set of the moments
  have hU : {h : ZMod J → ℝ | Injective h} ∈ 𝓝 h0 := by
    have : ∀ᶠ h : ZMod J → ℝ in 𝓝 h0, ∀ s t : ZMod J, s ≠ t → h s ≠ h t := by
      rw [eventually_all]
      intro s
      rw [eventually_all]
      intro t
      rcases eq_or_ne s t with hst | hst
      · exact Eventually.of_forall fun _ h => absurd hst h
      have hc : Continuous fun h : ZMod J → ℝ => h s - h t :=
        (continuous_apply s).sub (continuous_apply t)
      filter_upwards [hc.continuousAt.eventually_ne (sub_ne_zero.2 (h0inj.ne hst))] with h hh _
      exact sub_ne_zero.1 hh
    filter_upwards [this] with h hh s t hst
    exact by_contra fun hne => hh s t hne hst
  have himg := (Filter.image_mem_map (m := fun h : ZMod J → ℝ =>
    ((fun i => h (e (.inl i))), fun k : Fin r => ∑ s, h s ^ ((k : ℕ) + 1))) hU)
  rw [map_nhds_moments r e e.injective h0 h0inj] at himg
  have hN : (fun x : Fin 53 ⊕ Fin 53 → ℝ => (x, fun k : Fin r => ∑ s, h0 s ^ ((k : ℕ) + 1))) ⁻¹'
      ((fun h : ZMod J → ℝ => ((fun i => h (e (.inl i))),
        fun k : Fin r => ∑ s, h s ^ ((k : ℕ) + 1))) '' {h | Injective h})
      ∈ 𝓝 (fun i => h0 (e (.inl i))) :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds himg
  obtain ⟨x, ⟨h, hinj, hh⟩, hx⟩ := exists_real_eval_ne_zero _ hF0 _ _ hN
  have hx1 : ∀ i, h (e (.inl i)) = x i := fun i => congrFun (congrArg Prod.fst hh) i
  have hx2 : ∀ k : Fin r, ∑ s, h s ^ ((k : ℕ) + 1) = ∑ s, h0 s ^ ((k : ℕ) + 1) := fun k =>
    congrFun (congrArg Prod.snd hh) k
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  refine ⟨h, hinj, fun k hk => ?_, fun n hn P Q hP hQ hPQ => ?_⟩
  · have hgam : gam B = gaussianReal 0 ⟨B ^ 2, sq_nonneg B⟩ := by
      unfold gam; rw [Real.toNNReal_of_nonneg (sq_nonneg B)]; rfl
    rw [← hgam]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      simp [hJ0]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h1 := hx2 ⟨j, by omega⟩
      have h2 := h0m ⟨j, by omega⟩
      simp only at h1 h2
      rw [h1, h2]
      field_simp
  · have hdet : (freqMat (fun i => ω n (e (.inl i))) fun i => (x i : ℂ)).det ≠ 0 := by
      rw [← hFe]
      rw [map_prod] at hx
      exact Finset.prod_ne_zero_iff.1 hx n (Finset.mem_erase.2 ⟨hn, Finset.mem_univ _⟩)
    set c : Fin 53 ⊕ Fin 53 → ℂ :=
      Sum.elim (fun k : Fin 53 => P.coeff k) fun k : Fin 53 => Q.coeff k with hc
    have hev : ∀ (R : Polynomial ℂ), R.natDegree ≤ 52 → ∀ z : ℂ,
        ∑ k : Fin 53, z ^ (k : ℕ) * R.coeff k = R.eval z := by
      intro R hR z
      rw [Polynomial.eval_eq_sum_range' (n := 53) (by omega),
        Fin.sum_univ_eq_sum_range fun k => z ^ k * R.coeff k]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hc0 : c = 0 := by
      refine eq_zero_of_mulVec_eq_zero hdet (funext fun i => ?_)
      rw [freqMat_mulVec, Pi.zero_apply]
      simp only [hc, Sum.elim_inl, Sum.elim_inr]
      rw [hev P hP, hev Q hQ, ← hx1 i]
      exact hPQ (e (.inl i))
    have hz : ∀ R : Polynomial ℂ, R.natDegree ≤ 52 → (∀ k : Fin 53, R.coeff k = 0) → R = 0 := by
      intro R hR h
      ext k
      rw [Polynomial.coeff_zero]
      rcases lt_or_ge k 53 with hk | hk
      · exact h ⟨k, hk⟩
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact ⟨hz P hP fun k => congrFun hc0 (.inl k), hz Q hQ fun k => congrFun hc0 (.inr k)⟩

end SGF.Quad
