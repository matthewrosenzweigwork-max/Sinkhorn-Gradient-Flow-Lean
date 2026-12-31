module
public import SinkhornGradientFlow.Independent.PerturbedInterpolation

/-!
# Lattices, sign nodes and reindexing for Lemmas 5.6–5.8 (manuscript lines 6715–7058)

A lattice is described by vectors `f j` with prescribed Gram matrix: the periods are the `x` with
`⟨f j, x⟩ ∈ 2πℤ`, the frequencies are the integer combinations of the `f j`, and the nodes are the
sign lists `ε ∈ (ℤ/2)^d`.
-/

@[expose] public section
open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace MatrixOrder
noncomputable section
namespace SGF.Trig

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- uniform weights on a finite family of nodes -/
lemma isCubature_of_fintype {ι : Type*} [Fintype ι] [Nonempty ι] (𝓛 : Submodule ℤ V) (M : ℝ)
    (w : ι → V) (hd : ∀ i j, i ≠ j → w i - w j ∉ 𝓛)
    (hc : ∀ l ∈ frequencies 𝓛, l ≠ 0 → ‖l‖ ^ 2 < M →
      ∑ i, Complex.exp (Complex.I * (⟪l, w i⟫ : ℝ)) = 0) :
    IsCubature 𝓛 M (w ∘ (Fintype.equivFin ι).symm) (fun _ => (Fintype.card ι : ℝ)⁻¹) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun _ => by positivity, ?_, fun i j hij => hd _ _ fun h => hij ?_, fun l hl hl0 hlM => ?_⟩
  · simp [hcard]
  · exact (Fintype.equivFin ι).symm.injective h
  · rw [← Finset.mul_sum]
    have := (Fintype.equivFin ι).symm.sum_comp fun i => Complex.exp (Complex.I * (⟪l, w i⟫ : ℝ))
    simp only [Function.comp_apply]
    rw [this, hc l hl hl0 hlM, mul_zero]

/-- cubature and interpolants indexed by a finite type give `HasInterpolatedCubature` -/
lemma hasInterpolatedCubature_of_fintype {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝓛 : Submodule ℤ V) (M n₀ : ℝ) (J : ℕ) (Z : Prop)
    (w : ι → V) (hd : ∀ i j, i ≠ j → w i - w j ∉ 𝓛)
    (hc : ∀ l ∈ frequencies 𝓛, l ≠ 0 → ‖l‖ ^ 2 < M →
      ∑ i, Complex.exp (Complex.I * (⟪l, w i⟫ : ℝ)) = 0)
    (h : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ (w' : ι → V) (P : V → ℝ), IsTrigPoly 𝓛 n₀ (C * t⁻¹ ^ J) P ∧
        ∀ i, ‖w' i - w i‖ ≤ C * t ∧ (Z → P (w' i) = 0) ∧ gradient P (w' i) = 0 ∧
          ∀ v, iteratedFDeriv ℝ 2 P (w' i) ![v, v] ≤ -c * ‖v‖ ^ 2) :
    HasInterpolatedCubature 𝓛 M n₀ J Z := by
  obtain ⟨c, C, hc0, hC0, h⟩ := h
  refine ⟨_, _, _, isCubature_of_fintype 𝓛 M w hd hc, c, C, hc0, hC0, h.mono ?_⟩
  rintro t ⟨w', P, hP, hi⟩
  exact ⟨w' ∘ (Fintype.equivFin ι).symm, P, hP, fun i => hi _⟩

/-- vectors with a given positive definite Gram matrix -/
lemma exists_gram {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    ∃ f : Fin d → E d, (∀ i j, ⟪f i, f j⟫ = G i j) ∧ LinearIndependent ℝ f := by
  have hG0 : 0 ≤ G := Matrix.nonneg_iff_posSemidef.2 hG.posSemidef
  set S := CFC.sqrt G with hS
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self G hG0
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg G)).isHermitian
  set f : Fin d → E d := fun j => WithLp.toLp 2 fun k => S k j with hf
  have hgram : ∀ i j, ⟪f i, f j⟫ = G i j := by
    intro i j
    rw [← hSS, Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : S i k = S k i := by
      have := hSh.apply k i
      simpa using this
    simp only [hf, RCLike.inner_apply, conj_trivial]
    rw [h, mul_comm]
  refine ⟨f, hgram, Fintype.linearIndependent_iff.2 fun c hc i => ?_⟩
  have h : G.mulVec c = 0 := by
    funext a
    have := congrArg (fun x => ⟪f a, x⟫) hc
    simp only [inner_sum, real_inner_smul_right, inner_zero_right, hgram] at this
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  have hc0 : c = 0 := by
    by_contra hne
    have := hG.dotProduct_mulVec_pos hne
    rw [h, dotProduct_zero] at this
    exact lt_irrefl _ this
  rw [hc0]; rfl

section lattice

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d))

/-- the coordinates `⟨b j, x⟩` -/
def coords : E d ≃ₗ[ℝ] (Fin d → ℝ) :=
  LinearEquiv.ofInjectiveOfFinrankEq (LinearMap.pi fun j => (innerₛₗ ℝ (b j)))
    (by
      refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx => ?_)
      have h : innerₛₗ ℝ x = 0 := b.ext fun j => by
        rw [LinearMap.zero_apply, innerₛₗ_apply_apply, real_inner_comm]
        exact congrFun hx j
      exact inner_self_eq_zero.1 (LinearMap.congr_fun h x))
    (by simp)

lemma coords_apply (x : E d) (j : Fin d) : coords b x j = ⟪b j, x⟫ := rfl

/-- periods: `⟨b j, x⟩ ∈ 2πℤ` -/
def periodBasis : Module.Basis (Fin d) ℝ (E d) :=
  (Pi.basisFun ℝ (Fin d)).map
    ((LinearEquiv.smulOfUnit (Units.mk0 (2 * π) (by positivity))).trans (coords b).symm)

def periods : Submodule ℤ (E d) := Submodule.span ℤ (range (periodBasis b))

lemma coords_periodBasis (i j : Fin d) :
    ⟪b j, periodBasis b i⟫ = 2 * π * (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by
  rw [← coords_apply]
  simp [periodBasis, LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply, Units.smul_def]

instance discreteTopology_periods : DiscreteTopology (periods b) := by
  unfold periods; infer_instance

lemma span_periods : Submodule.span ℝ (periods b : Set (E d)) = ⊤ := by
  refine top_unique ?_
  rw [← (periodBasis b).span_eq]
  exact Submodule.span_mono Submodule.subset_span

/-- the frequency with integer coefficients `m` -/
def freq (m : Fin d → ℤ) : E d := ∑ j, (m j : ℝ) • b j

lemma inner_freq (m : Fin d → ℤ) (x : E d) : ⟪freq b m, x⟫ = ∑ j, (m j : ℝ) * coords b x j := by
  simp only [freq, sum_inner, real_inner_smul_left, coords_apply]

lemma inner_freq_periodBasis (m : Fin d → ℤ) (i : Fin d) :
    ⟪freq b m, periodBasis b i⟫ = 2 * π * m i := by
  rw [inner_freq]
  simp only [coords_apply, coords_periodBasis, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma exists_freq_eq {l : E d} (hl : l ∈ frequencies (periods b)) : ∃ m, l = freq b m := by
  have h : ∀ i, ∃ k : ℤ, ⟪l, periodBasis b i⟫ = 2 * π * k := fun i =>
    hl _ (Submodule.subset_span (mem_range_self i))
  choose m hm using h
  refine ⟨m, ?_⟩
  have h : innerₛₗ ℝ (l - freq b m) = 0 := (periodBasis b).ext fun i => by
    rw [LinearMap.zero_apply, innerₛₗ_apply_apply, inner_sub_left, hm, inner_freq_periodBasis,
      sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (LinearMap.congr_fun h _))

lemma freq_mem (m : Fin d → ℤ) : freq b m ∈ frequencies (periods b) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨m i, inner_freq_periodBasis b m i⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by rw [inner_add_right, hp, hq]; push_cast; ring⟩
  | smul a x _ hx =>
    obtain ⟨p, hp⟩ := hx
    exact ⟨a * p, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hp]; push_cast; ring⟩

/-- the node with residues `a` modulo `q` -/
def node (q : ℕ) (a : Fin d → ℕ) : E d := ∑ i, ((a i : ℝ) / q) • periodBasis b i

lemma inner_freq_node (q : ℕ) (a : Fin d → ℕ) (m : Fin d → ℤ) :
    ⟪freq b m, node b q a⟫ = 2 * π * (∑ i, (m i : ℝ) * a i) / q := by
  simp only [node, inner_sum, real_inner_smul_right, inner_freq_periodBasis, Finset.mul_sum,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma node_sub_mem_periods (q : ℕ) (a a' : Fin d → ℕ) (h : node b q a - node b q a' ∈ periods b)
    (i : Fin d) : ∃ n : ℤ, (a i : ℝ) / q - (a' i : ℝ) / q = n := by
  obtain ⟨k, hk⟩ := freq_mem b (Pi.single i 1) _ h
  rw [inner_sub_right, inner_freq_node, inner_freq_node] at hk
  have e : ∀ c : Fin d → ℕ, ∑ j, ((Pi.single i 1 : Fin d → ℤ) j : ℝ) * c j = c i := by
    intro c
    simp [Pi.single_apply]
  rw [e, e] at hk
  refine ⟨k, mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) ?_⟩
  rw [← hk]; ring

/-- the sign `(-1)^{m · ε}` -/
def sgn (m : Fin d → ℤ) (ε : Fin d → Fin 2) : ℝ := ∏ i, (-1 : ℝ) ^ (m i * ((ε i : ℕ) : ℤ))

lemma inner_freq_node_two (m : Fin d → ℤ) (ε : Fin d → Fin 2) :
    ⟪freq b m, node b 2 fun i => (ε i : ℕ)⟫ = ((∑ i, m i * ((ε i : ℕ) : ℤ) : ℤ) : ℝ) * π := by
  rw [inner_freq_node]
  push_cast; ring

lemma sgn_eq (m : Fin d → ℤ) (ε : Fin d → Fin 2) :
    sgn m ε = (-1 : ℝ) ^ (∑ i, m i * ((ε i : ℕ) : ℤ)) := by
  unfold sgn
  induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]

lemma cos_freq_node (m : Fin d → ℤ) (ε : Fin d → Fin 2) :
    cos ⟪freq b m, node b 2 fun i => (ε i : ℕ)⟫ = sgn m ε := by
  rw [inner_freq_node_two, cos_int_mul_pi, sgn_eq]

lemma sin_freq_node (m : Fin d → ℤ) (ε : Fin d → Fin 2) :
    sin ⟪freq b m, node b 2 fun i => (ε i : ℕ)⟫ = 0 := by
  rw [inner_freq_node_two, sin_int_mul_pi]

lemma node_two_distinct (ε ε' : Fin d → Fin 2) (h : ε ≠ ε') :
    (node b 2 fun i => (ε i : ℕ)) - (node b 2 fun i => (ε' i : ℕ)) ∉ periods b := by
  intro hm
  refine h (funext fun i => ?_)
  obtain ⟨n, hn⟩ := node_sub_mem_periods b 2 _ _ hm i
  have h1 : ((ε i : ℕ) : ℤ) - ((ε' i : ℕ) : ℤ) = 2 * n := by
    have : ((ε i : ℕ) : ℝ) - ((ε' i : ℕ) : ℝ) = 2 * n := by
      rw [← hn]; push_cast; ring
    exact_mod_cast this
  have h2 := (ε i).isLt
  have h3 := (ε' i).isLt
  exact Fin.ext (by omega)

/-- the uniform sum over sign nodes vanishes unless all coefficients are even -/
lemma sum_exp_node_two (m : Fin d → ℤ) (hm : ∃ i, ¬ (2 : ℤ) ∣ m i) :
    ∑ ε : Fin d → Fin 2, Complex.exp (Complex.I *
      (⟪freq b m, node b 2 fun i => (ε i : ℕ)⟫ : ℝ)) = 0 := by
  have e : ∀ ε : Fin d → Fin 2, Complex.exp (Complex.I *
      (⟪freq b m, node b 2 fun i => (ε i : ℕ)⟫ : ℝ)) = ∏ i, (-1 : ℂ) ^ (m i * ((ε i : ℕ) : ℤ)) := by
    intro ε
    have h : Complex.exp (Complex.I * (⟪freq b m, node b 2 fun i => (ε i : ℕ)⟫ : ℝ))
        = (sgn m ε : ℂ) := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_freq_node,
        sin_freq_node]
      simp
    rw [h, sgn]
    push_cast
    rfl
  simp_rw [e]
  have h := Fintype.prod_sum fun (i : Fin d) (e : Fin 2) => (-1 : ℂ) ^ (m i * ((e : ℕ) : ℤ))
  rw [← h]
  obtain ⟨i, hi⟩ := hm
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hodd : Odd (m i) := Int.not_even_iff_odd.1 fun h => hi (even_iff_two_dvd.1 h)
  simp [Fin.sum_univ_two, hodd.neg_one_zpow]

end lattice

/-- the common assembly for Lemmas 5.6 and 5.7, in integer coordinates -/
theorem latticeCubature_of_data {d : ℕ} {κ β : Type*} [Fintype κ] [Fintype β]
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (M n₀ : ℝ) (m : κ → Fin d → ℤ)
    (hn : ∀ k, ∑ i, ∑ j, (m k i : ℝ) * G i j * m k j ≤ n₀)
    (hgap : ∀ z : Fin d → ℤ, z ≠ 0 → M ≤ ∑ i, ∑ j, (2 * (z i : ℝ)) * G i j * (2 * z j))
    (t : (Fin d → Fin 2) → Fin d → ℝ) (p0 p1 : κ → ℝ × ℝ) (R : β → κ → ℝ × ℝ)
    (h0 : jet (fun k ε => sgn (m k) ε) (fun k ε => ∑ i, (m k i : ℝ) * t ε i)
      (fun k i => (m k i : ℝ)) 0 0 p0 = 0)
    (h1 : jet (fun k ε => sgn (m k) ε) (fun k ε => ∑ i, (m k i : ℝ) * t ε i)
      (fun k i => (m k i : ℝ)) 0 0 p1 = 0)
    (hess0 : ∀ ε (y : Fin d → ℝ), ∑ k, sgn (m k) ε * (p0 k).1 * (∑ i, (m k i : ℝ) * y i) ^ 2 = 0)
    (hneg : ∃ c > 0, ∀ ε (y : Fin d → ℝ), c * ∑ i, y i ^ 2
      ≤ ∑ k, sgn (m k) ε * ((p0 k).2 * (∑ i, (m k i : ℝ) * t ε i) + (p1 k).1)
          * (∑ i, (m k i : ℝ) * y i) ^ 2)
    (hspanp : ∀ s : ℝ, jet (fun k ε => sgn (m k) ε) (fun k ε => ∑ i, (m k i : ℝ) * t ε i)
      (fun k i => (m k i : ℝ)) 0 s (p0 + s • p1)
      ∈ Submodule.span ℝ (range fun b => jet (fun k ε => sgn (m k) ε)
          (fun k ε => ∑ i, (m k i : ℝ) * t ε i) (fun k i => (m k i : ℝ)) 0 0 (R b)))
    (hspanR : ∀ (s : ℝ) b, jet (fun k ε => sgn (m k) ε) (fun k ε => ∑ i, (m k i : ℝ) * t ε i)
      (fun k i => (m k i : ℝ)) 0 s (R b)
      ∈ Submodule.span ℝ (range fun b => jet (fun k ε => sgn (m k) ε)
          (fun k ε => ∑ i, (m k i : ℝ) * t ε i) (fun k i => (m k i : ℝ)) 0 0 (R b))) :
    LatticeCubature d M n₀ False := by
  obtain ⟨f, hf, hli⟩ := exists_gram hG
  obtain ⟨b, rfl⟩ : ∃ b : Module.Basis (Fin d) ℝ (E d), ⇑b = f := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      exact ⟨Module.Basis.empty _, Subsingleton.elim _ _⟩
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp),
        coe_basisOfLinearIndependentOfCardEqFinrank _ _⟩
  have hnorm : ∀ c : Fin d → ℤ, ‖freq b c‖ ^ 2 = ∑ i, ∑ j, (c i : ℝ) * G i j * c j := by
    intro c
    rw [← real_inner_self_eq_norm_sq, freq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [real_inner_smul_left, real_inner_smul_right, hf]; ring
  refine ⟨periods b, inferInstance, span_periods b, ?_⟩
  refine hasInterpolatedCubature_of_fintype _ M n₀ 1 False
    (fun ε : Fin d → Fin 2 => node b 2 fun i => (ε i : ℕ)) (node_two_distinct b) ?_ ?_
  · intro l hl hl0 hlM
    obtain ⟨c, rfl⟩ := exists_freq_eq b hl
    refine sum_exp_node_two b c ?_
    by_contra h
    push Not at h
    choose z hz using h
    have hz0 : z ≠ 0 := by
      intro h0
      apply hl0
      have : c = 0 := funext fun i => by rw [hz, h0]; simp
      simp [freq, this]
    refine absurd hlM (not_lt.2 ((hgap z hz0).trans_eq ?_))
    rw [hnorm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hz i, hz j]; push_cast; ring
  · set τ : (Fin d → Fin 2) → E d := fun ε => (coords b).symm (t ε) with hτ
    have hφ : (fun k ε => ⟪freq b (m k), τ ε⟫) = fun k ε => ∑ i, (m k i : ℝ) * t ε i := by
      funext k ε
      rw [inner_freq, hτ]
      simp only [LinearEquiv.apply_symm_apply]
    have hL : ∀ k, (fun i => (m k i : ℝ)) = b.equivFun (freq b (m k)) := by
      intro k
      rw [freq, ← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
    obtain ⟨c0, hc0, hneg⟩ := hneg
    -- equivalence of the norm with the coordinates
    set T : E d →L[ℝ] (Fin d → ℝ) := (coords b).toLinearMap.toContinuousLinearMap with hT
    set T' : (Fin d → ℝ) →L[ℝ] E d := (coords b).symm.toLinearMap.toContinuousLinearMap with hT'
    have hbound : ∀ v : E d, ‖v‖ ^ 2 ≤ (‖T'‖ ^ 2 + 1) * ∑ i, coords b v i ^ 2 := by
      intro v
      have h1 : ‖v‖ ≤ ‖T'‖ * ‖coords b v‖ := by
        have := T'.le_opNorm (coords b v)
        simpa [hT'] using this
      have h2 : ‖coords b v‖ ^ 2 ≤ ∑ i, coords b v i ^ 2 := by
        have hs : ‖coords b v‖ ≤ √(∑ i, coords b v i ^ 2) := by
          refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun i => ?_
          rw [Real.norm_eq_abs]
          refine abs_le_sqrt ?_
          exact Finset.single_le_sum (f := fun i => coords b v i ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ i)
        calc ‖coords b v‖ ^ 2 ≤ √(∑ i, coords b v i ^ 2) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hs 2
          _ = _ := sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h3 : 0 ≤ ∑ i, coords b v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ‖v‖ ^ 2 ≤ (‖T'‖ * ‖coords b v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖T'‖ ^ 2 * ‖coords b v‖ ^ 2 := by ring
        _ ≤ (‖T'‖ ^ 2 + 1) * ∑ i, coords b v i ^ 2 :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) h2 (sq_nonneg _) (by positivity)
    have key := exists_interpolants (periods b) n₀ False (fun k => freq b (m k))
      (fun k => ⟨freq_mem b _, (hnorm _).trans_le (hn k)⟩)
      (fun ε : Fin d → Fin 2 => node b 2 fun i => (ε i : ℕ)) τ (fun k ε => sgn (m k) ε)
      (fun k ε => cos_freq_node b _ ε) (fun k ε => sin_freq_node b _ ε)
      (fun k i => (m k i : ℝ)) b.equivFun.toLinearMap b.equivFun.injective hL p0 p1 R 0
      (fun h => h.elim)
    rw [hφ] at key
    refine key h0 h1 (fun ε v => ?_) ⟨c0 / (‖T'‖ ^ 2 + 1), by positivity, fun ε v => ?_⟩
      hspanp hspanR
    · simp only [inner_freq]
      exact hess0 ε _
    · have h := hneg ε (coords b v)
      have e : ∀ k, ⟪freq b (m k), τ ε⟫ = ∑ i, (m k i : ℝ) * t ε i := fun k =>
        congrFun (congrFun hφ k) ε
      simp only [e, inner_freq b (m _) v]
      refine le_trans ?_ h
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc c0 * ‖v‖ ^ 2 ≤ c0 * ((‖T'‖ ^ 2 + 1) * ∑ i, coords b v i ^ 2) :=
            mul_le_mul_of_nonneg_left (hbound v) hc0.le
        _ = c0 * (∑ i, coords b v i ^ 2) * (‖T'‖ ^ 2 + 1) := by ring

end SGF.Trig
