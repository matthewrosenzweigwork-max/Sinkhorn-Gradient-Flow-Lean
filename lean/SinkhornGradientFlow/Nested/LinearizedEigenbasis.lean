module
public import SinkhornGradientFlow.Linear.TestGradients
public import SinkhornGradientFlow.Linear.Semigroup
public import TauCeti.Analysis.InnerProductSpace.Spectrum

/-! # N125, l. 5257–5269: the eigenbasis of the linearized operator -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Lin

section abstract
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {A : F →L[ℝ] F}

/-- `e^{tA}` acts on an eigenvector by `e^{-tλ}` -/
theorem exp_smul_apply_eigenvector {x : F} {l : ℝ} (hx : A x = -l • x) (t : ℝ) :
    NormedSpace.exp (t • A) x = Real.exp (-t * l) • x := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.exp (s * l) • NormedSpace.exp (s • A) x) 0 s := fun s => by
    have a1 := ((hasDerivAt_id s).mul_const l).exp
    have a2 := a1.smul (hasDerivAt_exp_smul_apply A x s)
    refine a2.congr_deriv ?_
    rw [apply_exp_smul_comm, hx, map_smul, smul_smul, ← add_smul]
    simp only [id]
    rw [show Real.exp (s * l) * -l + Real.exp (s * l) * (1 * l) = 0 by ring, zero_smul]
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
  simp only [zero_mul, Real.exp_zero, zero_smul, NormedSpace.exp_zero, one_smul] at h2
  change _ = x at h2
  nth_rewrite 2 [← h2]
  rw [ smul_smul, ← Real.exp_add]
  simp

omit [CompleteSpace F] in
/-- the eigenvalues of a compact operator at an orthonormal family tend to zero -/
theorem tendsto_cofinite_eigenvalue (hc : IsCompactOperator A) {ι : Type*} {v : ι → F} (hv : Orthonormal ℝ v) {nu : ι → ℝ}
    (hA : ∀ i, A (v i) = nu i • v i) : Tendsto nu cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => eventually_cofinite.2 ?_
  by_contra hinf
  let k := Set.Infinite.natEmbedding _ hinf
  have hK := hc.isCompact_closure_image_closedBall 1
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq (x := fun n => A (v (k n))) fun n =>
    subset_closure (mem_image_of_mem _ (by simp [hv.1]))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hy.cauchySeq δ hδ
  have h1 := hN N le_rfl (N + 1) (by omega)
  have hne : (k (φ N) : ι) ≠ k (φ (N + 1)) := fun h => (hφ (Nat.lt_succ_self N)).ne (k.injective (Subtype.ext h))
  have h2 : δ ≤ |nu (k (φ N))| := by
    have := (k (φ N)).2
    simpa [Real.dist_eq] using this
  have h3 : |nu (k (φ N))| ≤ dist (A (v (k (φ N)))) (A (v (k (φ (N + 1))))) := by
    have h4 : ⟪v (k (φ N)), A (v (k (φ N))) - A (v (k (φ (N + 1))))⟫ = nu (k (φ N)) := by
      rw [hA, hA, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hv.2 hne, real_inner_self_eq_norm_sq, hv.1]; ring
    rw [← h4, dist_eq_norm]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hv.1, one_mul])
  exact absurd (h2.trans h3) (not_le.2 h1)

/-- l. 5257–5269: a compact, symmetric, nonpositive, injective operator on an infinite-dimensional Hilbert space has an orthonormal
basis of eigenvectors `A e_j = -λ_j e_j` with `λ_j > 0` and `λ_j → 0`; `‖e^{tA}‖ = sup_j e^{-tλ_j} = 1` and
`‖e^{tA}H‖² = ∑_j e^{-2tλ_j} ⟨H,e_j⟩²` for `t ≥ 0` -/
theorem exists_decay_eigenbasis (hc : IsCompactOperator A) (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hA : ∀ x, ⟪A x, x⟫ ≤ 0)
    (hi : ∀ x, A x = 0 → x = 0) (hF : ¬ FiniteDimensional ℝ F) :
    ∃ (e : HilbertBasis ℕ ℝ F) (l : ℕ → ℝ), (∀ j, 0 < l j) ∧ (∀ j, A (e j) = -l j • e j) ∧ Tendsto l atTop (𝓝 0) ∧
      ∀ t : ℝ, 0 ≤ t → IsLUB (range fun j => Real.exp (-t * l j)) ‖NormedSpace.exp (t • A)‖ ∧ ‖NormedSpace.exp (t • A)‖ = 1 ∧
        ∀ x : F, HasSum (fun j => Real.exp (-(2 * t * l j)) * ⟪x, e j⟫ ^ 2) (‖NormedSpace.exp (t • A) x‖ ^ 2) := by
  classical
  obtain ⟨s, b, nu, hb, h0, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero (T := A) hc
    (fun x y => hs x y) (LinearMap.ker_eq_bot'.2 fun x hx => hi x hx)
  have hAb : ∀ i, A (b i) = nu i • b i := fun i => by rw [hb]; exact Module.End.mem_eigenspace_iff.1 (hev i).1
  have hneg : ∀ i, nu i < 0 := fun i => by
    have h1 := hA (b i)
    rw [hAb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h1
    exact lt_of_le_of_ne (by linarith) (h0 i)
  have hlim : Tendsto nu cofinite (𝓝 0) := tendsto_cofinite_eigenvalue hc b.orthonormal hAb
  have hinf : Infinite s := by
    by_contra hfin
    have := not_infinite_iff_finite.1 hfin
    have := Fintype.ofFinite s
    exact hF (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  have hcount : Countable s := by
    have h1 : (univ : Set s) = ⋃ n : ℕ, {i | ¬ (-(1 / ((n : ℝ) + 1)) < nu i)} := by
      refine (eq_univ_of_forall fun i => mem_iUnion.2 ?_).symm
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 (hneg i))
      exact ⟨n, by change ¬ _; linarith⟩
    refine countable_univ_iff.1 (h1 ▸ countable_iUnion fun n => Set.Finite.countable ?_)
    exact hlim.eventually (lt_mem_nhds (neg_lt_zero.2 (Nat.one_div_pos_of_nat (α := ℝ) (n := n))))
  obtain ⟨φ⟩ : Nonempty (s ≃ ℕ) := by
    have := Encodable.ofCountable s
    have := Denumerable.ofEncodableOfInfinite s
    exact ⟨Denumerable.eqv s⟩
  have hle : Tendsto (fun j => -nu (φ.symm j)) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop, ← neg_zero]
    exact (hlim.comp φ.symm.injective.tendsto_cofinite).neg
  have hAe : ∀ j, A (b.reindex φ j) = - -nu (φ.symm j) • b.reindex φ j := fun j => by rw [HilbertBasis.reindex_apply, hAb, neg_neg]
  refine ⟨b.reindex φ, fun j => -nu (φ.symm j), fun j => neg_pos.2 (hneg _), hAe, hle, fun t ht => ?_⟩
  have h1 := norm_exp_smul_eq_one hA hc hF ht
  refine ⟨h1 ▸ ⟨?_, fun M hM => ?_⟩, h1, fun x => ?_⟩
  · rintro _ ⟨j, rfl⟩
    refine Real.exp_le_one_iff.2 ?_
    have := hneg (φ.symm j)
    nlinarith
  · have h2 : Tendsto (fun j => Real.exp (-t * -nu (φ.symm j))) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto _).comp (hle.const_mul (-t))
      rwa [mul_zero, Real.exp_zero] at this
    exact le_of_tendsto' h2 fun j => hM (mem_range_self j)
  · have h2 := (b.reindex φ).hasSum_norm_inner_sq (NormedSpace.exp (t • A) x)
    refine h2.congr_fun fun j => ?_
    have hsym : ⟪b.reindex φ j, NormedSpace.exp (t • A) x⟫ = ⟪NormedSpace.exp (t • A) (b.reindex φ j), x⟫ := by
      have h3 : IsSelfAdjoint (t • A) := by
        refine (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric (A := t • A)).2 fun y z => ?_
        change ⟪t • A y, z⟫ = ⟪y, t • A z⟫
        rw [real_inner_smul_left, real_inner_smul_right, hs]
      exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric (A := NormedSpace.exp (t • A))).1 h3.exp (b.reindex φ j) x).symm
    rw [hsym, exp_smul_apply_eigenvector (hAe j), real_inner_smul_left, Real.norm_eq_abs, sq_abs, mul_pow, real_inner_comm, sq (Real.exp _),
      ← Real.exp_add]
    congr 2
    ring
end abstract

/-- **N125, l. 5257–5269**: the eigenbasis of the linearized operator. `A` is any operator with the four properties of Theorem 2.5 -/
theorem linearized_eigenbasis {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] {m : ℝ} {p : PTwo V} (hm : 0 < m) (hp : IsStronglyLogConcave m p) {A : GradientFields p →L[ℝ] GradientFields p}
    (hc : IsCompactOperator A) (hs : ∀ H K, ⟪A H, K⟫ = ⟪H, A K⟫) (hA : ∀ H, ⟪A H, H⟫ ≤ 0) (hi : ∀ H, A H = 0 → H = 0) :
    ∃ (e : HilbertBasis ℕ ℝ (GradientFields p)) (l : ℕ → ℝ), (∀ j, 0 < l j) ∧ (∀ j, A (e j) = -l j • e j) ∧ Tendsto l atTop (𝓝 0) ∧
      ∀ t : ℝ, 0 ≤ t → IsLUB (range fun j => Real.exp (-t * l j)) ‖NormedSpace.exp (t • A)‖ ∧ ‖NormedSpace.exp (t • A)‖ = 1 ∧
        ∀ H : GradientFields p, HasSum (fun j => Real.exp (-(2 * t * l j)) * ⟪H, e j⟫ ^ 2) (‖NormedSpace.exp (t • A) H‖ ^ 2) :=
  exists_decay_eigenbasis hc hs hA hi (not_finiteDimensional hm hp)
end SGF.Lin
