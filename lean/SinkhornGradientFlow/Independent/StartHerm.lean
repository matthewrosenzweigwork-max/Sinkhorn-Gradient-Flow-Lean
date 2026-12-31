module

public import SinkhornGradientFlow.Independent.StartDense
public import SinkhornGradientFlow.Independent.StartGauss
public import SinkhornGradientFlow.Independent.StartTextDefs
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis

/-! # Hermite polynomials in `L^q(γ)`: parity, orthogonality and density (lines 17154 to 17187) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

/-- the Hermite polynomial as a real function -/
@[expose] def He (j : ℕ) (u : ℝ) : ℝ := (aeval u (hermite j) : ℝ)

lemma He_eq_eval (j : ℕ) (u : ℝ) : He j u = ((hermite j).map (algebraMap ℤ ℝ)).eval u := by
  rw [He, eval_map, aeval_def]

lemma continuous_He (j : ℕ) : Continuous (He j) := by
  simp only [funext (He_eq_eval j)]
  exact Polynomial.continuous _

lemma He_zero (u : ℝ) : He 0 u = 1 := by
  rw [He, hermite_zero]
  simp

lemma He_neg (j : ℕ) (u : ℝ) : He j (-u) = (-1) ^ j * He j u := by
  have d : (hermite j).natDegree < j + 1 := by
    rw [natDegree_hermite]
    exact j.lt_succ_self
  have e : ∀ x : ℝ, He j x = ∑ k ∈ Finset.range (j + 1), ((hermite j).coeff k : ℝ) * x ^ k := fun x => by
    rw [He, aeval_eq_sum_range' d]
    exact Finset.sum_congr rfl fun k _ => by rw [zsmul_eq_mul]
  rw [e, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.even_or_odd (j + k) with h | h
  · have s : ((-1 : ℝ)) ^ k = (-1) ^ j := by
      rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
      rw [Nat.even_add] at h
      simp only [h]
    rw [neg_pow u, s]
    ring
  · rw [coeff_hermite_of_odd_add h]
    simp

lemma He_neg_even (j : ℕ) (u : ℝ) : He (2 * j) (-u) = He (2 * j) u := by
  rw [He_neg, pow_mul, neg_one_sq, one_pow, one_mul]

lemma integrable_He (j : ℕ) : Integrable (He j) (gaussianReal 0 1) := by
  have h := integrable_poly ((hermite j).map (algebraMap ℤ ℝ)) 0 1 0 1
  refine h.congr (.of_forall fun x => ?_)
  dsimp only
  rw [He_eq_eval, zero_add, one_mul]

lemma integral_He {j : ℕ} (hj : j ≠ 0) : ∫ x, He j x ∂gaussianReal 0 1 = 0 := by
  have h := mean_hermite (ρ := 0) (σ := 1) (by norm_num) j 0
  simp only [zero_mul, zero_add, one_mul, zero_pow hj] at h
  exact h

lemma memLp_He (j : ℕ) (q : ℝ≥0∞) (qt : q ≠ ⊤) : MemLp (He j) q (gaussianReal 0 1) := by
  have m : AEStronglyMeasurable (He j) (gaussianReal 0 1) := (continuous_He j).aestronglyMeasurable
  obtain ⟨C, n, C0, h⟩ := poly_bound ((hermite j).map (algebraMap ℤ ℝ))
  have l : MemLp (fun x : ℝ => (1 + ‖x‖) ^ n) q (gaussianReal 0 1) := by
    rcases eq_or_ne n 0 with rfl | n0
    · simp only [pow_zero]
      exact memLp_const _
    have a : MemLp (fun x : ℝ => 1 + ‖x‖) (q * n) (gaussianReal 0 1) := by
      refine (memLp_const _).add (MemLp.norm ?_)
      exact memLp_id_gaussianReal' _ (ENNReal.mul_ne_top qt (ENNReal.natCast_ne_top n))
    have b := a.norm_rpow_div (q := (n : ℝ≥0∞)) (.inr (by exact_mod_cast n0)) (ENNReal.natCast_ne_top n)
    rw [ENNReal.mul_div_cancel_right (by exact_mod_cast n0) (ENNReal.natCast_ne_top n)] at b
    refine b.ae_eq (.of_forall fun x => ?_)
    change ‖1 + ‖x‖‖ ^ (n : ℝ≥0∞).toReal = (1 + ‖x‖) ^ n
    rw [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_of_nonneg (by positivity)]
  refine (l.const_mul C).mono' m (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, He_eq_eval, Real.norm_eq_abs]
  exact h x

/-- orthogonality of the Hermite polynomials -/
lemma integral_He_mul (m n : ℕ) :
    ∫ x, He m x * He n x ∂gaussianReal 0 1 = if m = n then (n ! : ℝ) else 0 := by
  have o := orthonormal_iff_ite.1 (TauCeti.gaussianHermiteHilbertBasis ℝ).orthonormal m n
  rw [MeasureTheory.L2.inner_def] at o
  have e : ∫ a, ⟪(TauCeti.gaussianHermiteHilbertBasis ℝ) m a, (TauCeti.gaussianHermiteHilbertBasis ℝ) n a⟫
        ∂gaussianReal 0 1
      = (√(m ! : ℝ) * √(n ! : ℝ))⁻¹ * ∫ x, He m x * He n x ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ m, TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ n]
      with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, He]
    ring
  rw [e] at o
  have s : ∀ k : ℕ, √(k ! : ℝ) ≠ 0 := fun k =>
    (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos k)).ne'
  have o' := (inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (s m) (s n))).1 o
  rw [o']
  split_ifs with h
  · rw [h, mul_one, Real.mul_self_sqrt (by positivity)]
  · rw [mul_zero]

/-- every polynomial is a combination of Hermite polynomials -/
lemma exists_hermite_expansion (n : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ n) :
    ∃ c : ℕ → ℝ, ∀ u, P.eval u = ∑ k ∈ Finset.range (n + 1), c k * He k u := by
  induction n generalizing P with
  | zero =>
    refine ⟨fun _ => P.coeff 0, fun u => ?_⟩
    rw [Finset.sum_range_one, He_zero, mul_one]
    conv_lhs => rw [eq_C_of_natDegree_le_zero hP]
    rw [eval_C]
  | succ n ih =>
    set H : ℝ[X] := (hermite (n + 1)).map (algebraMap ℤ ℝ) with hH
    have Hm : H.Monic := (hermite_monic _).map _
    have Hd : H.natDegree = n + 1 := by
      rw [hH, (hermite_monic _).natDegree_map, natDegree_hermite]
    set Q : ℝ[X] := P - C (P.coeff (n + 1)) * H with hQ
    have Qd : Q.natDegree ≤ n := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
      rw [hQ, coeff_sub, coeff_C_mul]
      rcases (Nat.succ_le_of_lt hk).eq_or_lt with h | h
      · have l : H.coeff (n + 1) = 1 := by
          rw [← Hd]
          exact Hm
        rw [← h, Nat.succ_eq_add_one, l, mul_one, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP h),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt Hd.le h), mul_zero, sub_self]
    obtain ⟨c, hc⟩ := ih Q Qd
    refine ⟨Function.update c (n + 1) (P.coeff (n + 1)), fun u => ?_⟩
    rw [Finset.sum_range_succ _ (n + 1), Function.update_self]
    have e : ∑ k ∈ Finset.range (n + 1), Function.update c (n + 1) (P.coeff (n + 1)) k * He k u = Q.eval u := by
      rw [hc]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.mem_range.1 hk).ne]
    rw [e, hQ, eval_sub, eval_mul, eval_C, He_eq_eval, ← hH, sub_add_cancel]

variable {ι : Type} [Fintype ι]

lemma measurePreserving_neg_gauss : MeasurePreserving (fun u : ℝ => -u) (gaussianReal 0 1) (gaussianReal 0 1) :=
  ⟨measurable_neg, by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rwa [neg_zero] at h⟩

/-- **l. 17179–17187**: polynomials are dense in `L²(γ)` and `L^40(γ)`, and even centred ones in the even centred functions -/
theorem polynomial_dense (g : ℝ → EuclideanSpace ℝ ι) {q : ℝ≥0∞} (hq : q = 2 ∨ q = 40) (hg : MemLp g q (gaussianReal 0 1))
    {δ : ℝ} (hδ : 0 < δ) :
    (∃ (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι),
      eLpNorm (fun u => g u - ∑ j ∈ Finset.range N, u ^ j • a j) q (gaussianReal 0 1) ≤ ENNReal.ofReal δ) ∧
    ((∀ u, g (-u) = g u) → ∫ u, g u ∂gaussianReal 0 1 = 0 → ∃ (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι),
      eLpNorm (fun u => g u - hermSum N a u) q (gaussianReal 0 1) ≤ ENNReal.ofReal δ) := by
  have q1 : 1 ≤ q := by
    rcases hq with h | h <;> rw [h] <;> norm_num
  have q0 : q ≠ 0 := (zero_lt_one.trans_le q1).ne'
  have qt : q ≠ ⊤ := by
    rcases hq with h | h <;> rw [h] <;> simp
  -- approximation of the coordinates
  have coord : ∀ η : ℝ, 0 < η → ∃ P : ι → ℝ[X],
      eLpNorm (fun u => g u - WithLp.toLp 2 (fun i => (P i).eval u)) q (gaussianReal 0 1) ≤ ENNReal.ofReal η := by
    intro η η0
    set n : ℝ := (Fintype.card ι : ℝ) + 1 with hn
    have n0 : 0 < n := by positivity
    have gi : ∀ i, MemLp (fun u => g u i) q (gaussianReal 0 1) := fun i =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).comp_memLp' hg
    have h : ∀ i, ∃ P : ℝ[X], eLpNorm (fun u => g u i - P.eval u) q (gaussianReal 0 1) ≤ ENNReal.ofReal (η / n) :=
      fun i => polyAppr_memLp q0 q1 qt (gi i) (η / n) (by positivity)
    choose P hP using h
    refine ⟨P, ?_⟩
    set D : ℝ → EuclideanSpace ℝ ι := fun u => g u - WithLp.toLp 2 (fun i => (P i).eval u) with hD
    have mS : Continuous fun u : ℝ => (WithLp.toLp 2 (fun i => (P i).eval u) : EuclideanSpace ℝ ι) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (P i).continuous)
    have mD : AEStronglyMeasurable D (gaussianReal 0 1) := hg.aestronglyMeasurable.sub mS.aestronglyMeasurable
    have mc : ∀ i, AEStronglyMeasurable (fun u => ‖g u i - (P i).eval u‖) (gaussianReal 0 1) := fun i =>
      ((gi i).aestronglyMeasurable.sub (aesm_eval (P i))).norm
    have pt : ∀ u, ‖D u‖ ≤ ‖∑ i, ‖g u i - (P i).eval u‖‖ := fun u => by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      have r : D u = ∑ i, D u i • EuclideanSpace.basisFun ι ℝ i := by
        conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (D u)]
        simp only [EuclideanSpace.basisFun_repr]
      conv_lhs => rw [r]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i, mul_one]
      exact le_rfl
    refine (eLpNorm_mono mD pt).trans ?_
    have e : (fun u => ∑ i, ‖g u i - (P i).eval u‖) = ∑ i, fun u => ‖g u i - (P i).eval u‖ :=
      funext fun u => by rw [Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le q1).trans ?_
    have le : ∀ i ∈ Finset.univ, eLpNorm (fun u => ‖g u i - (P i).eval u‖) q (gaussianReal 0 1)
        ≤ ENNReal.ofReal (η / n) := fun i _ => by
      rw [eLpNorm_norm (fun u => g u i - (P i).eval u) ((gi i).aestronglyMeasurable.sub (aesm_eval (P i)))]
      exact hP i
    refine (Finset.sum_le_sum le).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ n0, hn, mul_comm η]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) η0.le
  constructor
  · obtain ⟨P, hP⟩ := coord δ hδ
    set N : ℕ := (Finset.univ.sup fun i => (P i).natDegree) + 1 with hN
    refine ⟨N, fun j => WithLp.toLp 2 fun i => (P i).coeff j, ?_⟩
    have e : ∀ u : ℝ, ∑ j ∈ Finset.range N, u ^ j • (WithLp.toLp 2 fun i => (P i).coeff j : EuclideanSpace ℝ ι)
        = WithLp.toLp 2 fun i => (P i).eval u := fun u => by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have d : (P i).natDegree < N := Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (P i).natDegree)
        (Finset.mem_univ i))
      change _ = (P i).eval u
      rw [eval_eq_sum_range' d]
      exact Finset.sum_congr rfl fun j _ => by
        rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
    simp only [e]
    exact hP
  · intro even cen
    obtain ⟨P, hP⟩ := coord (δ / 2) (by positivity)
    set N : ℕ := Finset.univ.sup fun i => (P i).natDegree with hN
    have h : ∀ i, ∃ c : ℕ → ℝ, ∀ u, (P i).eval u = ∑ k ∈ Finset.range (2 * N + 1), c k * He k u := fun i =>
      exists_hermite_expansion (2 * N) (P i)
        ((Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i)).trans (Nat.le_mul_of_pos_left _ two_pos))
    choose c hc using h
    set a : ℕ → EuclideanSpace ℝ ι := fun j => WithLp.toLp 2 fun i => c i (2 * j) with ha
    refine ⟨N, a, ?_⟩
    set S : ℝ → EuclideanSpace ℝ ι := fun u => WithLp.toLp 2 (fun i => (P i).eval u) with hS
    have cS : Continuous S := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (P i).continuous)
    set E : ℝ → EuclideanSpace ℝ ι := fun u => (2 : ℝ)⁻¹ • (S u + S (-u)) with hE
    have cE : Continuous E := by
      rw [hE]
      fun_prop
    -- the even part is the constant term plus the even Hermite sum
    have Sx : ∀ u, S u = ∑ k ∈ Finset.range (2 * N + 1), He k u • (WithLp.toLp 2 fun i => c i k) := fun u => by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      change (P i).eval u = _
      rw [hc]
      exact Finset.sum_congr rfl fun k _ => by
        rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
    have split : ∀ F : ℕ → EuclideanSpace ℝ ι, ∑ k ∈ Finset.range (2 * N + 1), ((2 : ℝ)⁻¹ * (1 + (-1) ^ k)) • F k
        = F 0 + ∑ j ∈ Finset.Icc 1 N, F (2 * j) := by
      intro F
      have key : ∀ M : ℕ, ∑ k ∈ Finset.range (2 * M + 1), ((2 : ℝ)⁻¹ * (1 + (-1) ^ k)) • F k
          = F 0 + ∑ j ∈ Finset.Icc 1 M, F (2 * j) := by
        intro M
        induction M with
        | zero =>
          have h : (2 : ℝ)⁻¹ * (1 + (-1) ^ 0) = 1 := by norm_num
          rw [mul_zero, zero_add, Finset.sum_range_one, h, one_smul, Finset.Icc_eq_empty (by norm_num),
            Finset.sum_empty, add_zero]
        | succ M ih =>
          have o : (2 : ℝ)⁻¹ * (1 + (-1) ^ (2 * M + 1)) = 0 := by
            rw [pow_succ, pow_mul, neg_one_sq, one_pow]
            norm_num
          have ev : (2 : ℝ)⁻¹ * (1 + (-1) ^ (2 * M + 1 + 1)) = 1 := by
            rw [show 2 * M + 1 + 1 = 2 * (M + 1) by ring, pow_mul, neg_one_sq, one_pow]
            norm_num
          rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
            o, ev, zero_smul, add_zero, one_smul, Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1),
            show 2 * M + 1 + 1 = 2 * (M + 1) by ring, add_assoc]
      exact key N
    have Ex : ∀ u, E u = (WithLp.toLp 2 fun i => c i 0) + hermSum N a u := fun u => by
      have e1 : E u = ∑ k ∈ Finset.range (2 * N + 1),
          ((2 : ℝ)⁻¹ * (1 + (-1) ^ k)) • (He k u • (WithLp.toLp 2 fun i => c i k)) := by
        rw [hE]
        dsimp only
        rw [Sx, Sx, ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [He_neg, smul_smul, ← add_smul, smul_smul]
        congr 1
        ring
      rw [e1, split fun k => He k u • (WithLp.toLp 2 fun i => c i k), He_zero, one_smul]
      rfl
    -- the mean of the even part
    have iH : ∀ u, hermSum N a u = E u - WithLp.toLp 2 fun i => c i 0 := fun u => by
      rw [Ex, add_sub_cancel_left]
    have intH : ∫ u, hermSum N a u ∂gaussianReal 0 1 = 0 := by
      unfold hermSum
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun j hj => ?_
        rw [integral_smul_const]
        have z : ∫ x, He (2 * j) x ∂gaussianReal 0 1 = 0 :=
          integral_He (by have := (Finset.mem_Icc.1 hj).1; omega)
        change (∫ x, He (2 * j) x ∂gaussianReal 0 1) • a j = 0
        rw [z, zero_smul]
      · exact fun j _ => (integrable_He (2 * j)).smul_const _
    have mg := hg.aestronglyMeasurable
    have mgn : AEStronglyMeasurable (fun u => g u - S u) (gaussianReal 0 1) := mg.sub cS.aestronglyMeasurable
    have gE : eLpNorm (fun u => g u - E u) q (gaussianReal 0 1) ≤ ENNReal.ofReal (δ / 2) := by
      have e : (fun u => g u - E u) = (2 : ℝ)⁻¹ • ((fun u => g u - S u) + (fun u => g u - S u) ∘ fun u => -u) :=
        funext fun u => by
          have t : g u = (2 : ℝ)⁻¹ • (g u + g u) := by
            rw [← two_smul ℝ (g u), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
          rw [Pi.smul_apply, Pi.add_apply, Function.comp_apply, even, hE]
          dsimp only
          conv_lhs => rw [t]
          rw [← smul_sub]
          congr 1
          abel
      rw [e, eLpNorm_const_smul]
      have refl : eLpNorm ((fun u => g u - S u) ∘ fun u => -u) q (gaussianReal 0 1)
          = eLpNorm (fun u => g u - S u) q (gaussianReal 0 1) :=
        eLpNorm_comp_measurePreserving mgn measurePreserving_neg_gauss
      refine (mul_le_mul_right ((eLpNorm_add_le q1).trans (add_le_add hP (refl.le.trans hP))) _).trans (le_of_eq ?_)
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      congr 1
      ring
    have ig : Integrable g (gaussianReal 0 1) := hg.integrable q1
    have iE : Integrable E (gaussianReal 0 1) := by
      have e : E = fun u => (WithLp.toLp 2 fun i => c i 0) + hermSum N a u := funext Ex
      rw [e]
      exact (integrable_const _).add (integrable_finsetSum _ fun j _ => (integrable_He (2 * j)).smul_const _)
    have mean : ∫ u, E u ∂gaussianReal 0 1 = WithLp.toLp 2 fun i => c i 0 := by
      have iS : Integrable (fun u => hermSum N a u) (gaussianReal 0 1) :=
        integrable_finsetSum _ fun j _ => (integrable_He (2 * j)).smul_const _
      simp only [Ex]
      rw [integral_add (integrable_const _) iS, integral_const, probReal_univ, one_smul, intH, add_zero]
    have c0 : ‖(WithLp.toLp 2 fun i => c i 0 : EuclideanSpace ℝ ι)‖ₑ ≤ ENNReal.ofReal (δ / 2) := by
      have e : (WithLp.toLp 2 fun i => c i 0 : EuclideanSpace ℝ ι) = ∫ u, (E u - g u) ∂gaussianReal 0 1 := by
        rw [integral_sub iE ig, cen, sub_zero, mean]
      rw [e]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      have m : AEStronglyMeasurable (fun u => E u - g u) (gaussianReal 0 1) := cE.aestronglyMeasurable.sub mg
      rw [← eLpNorm_one_eq_lintegral_enorm m]
      refine (eLpNorm_le_eLpNorm_of_exponent_le q1).trans (le_trans (le_of_eq ?_) gE)
      exact eLpNorm_sub_comm _ _ _ _
    have e : (fun u => g u - hermSum N a u)
        = (fun u => g u - E u) + fun _ => (WithLp.toLp 2 fun i => c i 0 : EuclideanSpace ℝ ι) := funext fun u => by
      rw [Pi.add_apply, iH]
      abel
    rw [e]
    have cc : eLpNorm (fun _ : ℝ => (WithLp.toLp 2 fun i => c i 0 : EuclideanSpace ℝ ι)) q (gaussianReal 0 1)
        ≤ ENNReal.ofReal (δ / 2) := by
      rw [eLpNorm_const _ q0 (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow, mul_one]
      exact c0
    refine (eLpNorm_add_le q1).trans ((add_le_add gE cc).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end SGF.StartText
