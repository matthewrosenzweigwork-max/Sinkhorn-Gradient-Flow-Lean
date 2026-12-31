module
public import SinkhornGradientFlow.Independent.QuadratureSample

/-!
# Equal-weight quadrature: the moment map (Lemma C.4, `ng:lem:code-quadrature`, line 15878)
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal
namespace SGF.Quad

variable (B : ℝ) (r : ℕ)

local notation "γ" => gam B

/-! ### the moment map of a corrected sample -/

/-- column `l` of the derivative of the moment map -/
noncomputable def col (u : ℕ → ℝ) (J : ℕ) (v : Fin r → ℝ) (l : Fin r) : Fin r → ℝ := fun k =>
  (∑ s ∈ Finset.range J, ((k : ℝ) + 1) * Tv r v (u s) ^ (k : ℕ) * bl r l (u s)) / J

/-- a linear map given by its columns -/
noncomputable def ofCols (c : Fin r → Fin r → ℝ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ∑ l, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) l).smulRight (c l)

lemma ofCols_apply (c : Fin r → Fin r → ℝ) (w : Fin r → ℝ) (k : Fin r) :
    ofCols r c w k = ∑ l, w l * c l k := by
  simp [ofCols, Finset.sum_apply]

noncomputable def mom (m : Fin r → ℝ) (u : ℕ → ℝ) (J : ℕ) (v : Fin r → ℝ) : Fin r → ℝ := fun k =>
  (∑ s ∈ Finset.range J, Tv r v (u s) ^ ((k : ℕ) + 1)) / J - m k

lemma Tv_zero (x : ℝ) : Tv r 0 x = x := by simp [Tv]

lemma hasFDerivAt_mom (m : Fin r → ℝ) (u : ℕ → ℝ) (J : ℕ) (v : Fin r → ℝ) :
    HasFDerivAt (mom r m u J) (ofCols r (col r u J v)) v := by
  have hTd : ∀ x : ℝ, HasFDerivAt (fun v => Tv r v x)
      (∑ l, bl r l x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) l) v := by
    intro x
    refine HasFDerivAt.const_add x (HasFDerivAt.fun_sum fun l _ => ?_)
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) l).hasFDerivAt).mul_const _
  refine hasFDerivAt_pi'.2 fun k => ?_
  have h := HasFDerivAt.sub_const (m k) (HasFDerivAt.mul_const (HasFDerivAt.fun_sum
    (u := Finset.range J) fun s _ => (hTd (u s)).pow ((k : ℕ) + 1)) ((J : ℝ)⁻¹))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv ?_
  · simp only [mom, div_eq_mul_inv]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ofCols_apply]
  simp only [col, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring

lemma abs_Tv_sub {S : ℝ} (hS : ∀ (l : Fin r) (x : ℝ), |bl r l x| ≤ S ∧ |deriv (bl r l) x| ≤ S)
    (hS0 : 0 ≤ S) (v : Fin r → ℝ) (x : ℝ) : |Tv r v x - x| ≤ (r : ℝ) * S * ‖v‖ := by
  rw [Tv, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ l : Fin r, |v l * bl r l x| ≤ S * ‖v‖ := by
    intro l
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hS l x).1 (norm_le_pi_norm v l) (abs_nonneg _) hS0
  refine (Finset.sum_le_sum fun l _ => this l).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- the derivative is Lipschitz at `0`, uniformly in the sample -/
lemma lip_col {S : ℝ} (hS : ∀ (l : Fin r) (x : ℝ), |bl r l x| ≤ S ∧ |deriv (bl r l) x| ≤ S)
    (hS0 : 0 ≤ S) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : ℕ → ℝ) (J : ℕ) (v : Fin r → ℝ), ‖v‖ ≤ 1 →
      ‖ofCols r (col r u J v) - ofCols r (col r u J 0)‖ ≤ L * ‖v‖ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 + (r : ℝ) * S := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    have : 0 ≤ (r : ℝ) * S := by positivity
    linarith
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (r : ℝ) * ((r : ℝ) * M ^ r * ((r : ℝ) * S) * S) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    have := pow_nonneg hM0 r
    positivity
  have hterm : ∀ (v : Fin r → ℝ), ‖v‖ ≤ 1 → ∀ (k l : Fin r) (x : ℝ),
      |((k : ℝ) + 1) * (Tv r v x ^ (k : ℕ) - x ^ (k : ℕ)) * bl r l x| ≤ E * ‖v‖ := by
    intro v hv k l x
    rcases le_or_gt 2 |x| with hx | hx
    · rw [bl_supp r l x hx, mul_zero, abs_zero]
      exact mul_nonneg hE0 (norm_nonneg _)
    have hk1 : (k : ℝ) + 1 ≤ r := by exact_mod_cast k.isLt
    have hxM : |x| ≤ M := by
      have : 0 ≤ (r : ℝ) * S := by positivity
      linarith
    have hTM : |Tv r v x| ≤ M := by
      have h1 := abs_Tv_sub r hS hS0 v x
      have h2 : (r : ℝ) * S * ‖v‖ ≤ r * S := mul_le_of_le_one_right (by positivity) hv
      have h3 := abs_sub_abs_le_abs_sub (Tv r v x) x
      linarith
    have hdiff : |Tv r v x ^ (k : ℕ) - x ^ (k : ℕ)| ≤ (r : ℝ) * M ^ r * ((r : ℝ) * S * ‖v‖) := by
      refine (abs_pow_sub_pow_le _ _ _).trans ?_
      have hmax : max |Tv r v x| |x| ≤ M := max_le hTM hxM
      have h1 : max |Tv r v x| |x| ^ ((k : ℕ) - 1) ≤ M ^ r :=
        (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax _).trans
          (pow_le_pow_right₀ hM1 (by omega))
      have h2 : ((k : ℕ) : ℝ) ≤ r := by exact_mod_cast k.isLt.le
      have h3 : |Tv r v x - x| * ((k : ℕ) : ℝ) ≤ ((r : ℝ) * S * ‖v‖) * r :=
        mul_le_mul (abs_Tv_sub r hS hS0 v x) h2 (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS0) (norm_nonneg _))
      refine (mul_le_mul h3 h1 (pow_nonneg (le_max_of_le_left (abs_nonneg _)) _)
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS0) (norm_nonneg _))
          (Nat.cast_nonneg _))).trans_eq ?_
      ring
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]
    have h4 : ((k : ℝ) + 1) * |Tv r v x ^ (k : ℕ) - x ^ (k : ℕ)|
        ≤ (r : ℝ) * ((r : ℝ) * M ^ r * ((r : ℝ) * S * ‖v‖)) :=
      mul_le_mul hk1 hdiff (abs_nonneg _) (Nat.cast_nonneg _)
    refine (mul_le_mul h4 (hS l x).1 (abs_nonneg _)
      (le_trans (mul_nonneg (by positivity) (abs_nonneg _)) h4)).trans_eq ?_
    rw [hE]; ring
  refine ⟨(r : ℝ) * E, mul_nonneg (Nat.cast_nonneg _) hE0, fun u J v hv => ?_⟩
  have hc : ∀ l, ‖col r u J v l - col r u J 0 l‖ ≤ E * ‖v‖ := by
    intro l
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hE0 (norm_nonneg _))).2 fun k => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    simp only [col, Tv_zero]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (mul_nonneg hE0 (norm_nonneg _)) ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => E * ‖v‖) fun s _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])
    have := hterm v hv k l (u s)
    rwa [mul_sub, sub_mul] at this
  have e : ofCols r (col r u J v) - ofCols r (col r u J 0)
      = ∑ l, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) l).smulRight
        (col r u J v l - col r u J 0 l) := by
    unfold ofCols
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => ContinuousLinearMap.ext fun w => by
      simp [smul_sub]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ l : Fin r, ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) l).smulRight
      (col r u J v l - col r u J 0 l)‖ ≤ E * ‖v‖ := by
    intro l
    rw [ContinuousLinearMap.norm_smulRight_apply]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hc l)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    rw [one_mul]
    exact norm_le_pi_norm w l
  refine (Finset.sum_le_sum fun l _ => this l).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- a zero of a map close to an invertible linear map -/
lemma exists_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (G : X → X) (D : X → X →L[ℝ] X) (hG : ∀ v, HasFDerivAt G (D v) v) (A Ai : X →L[ℝ] X)
    (hAiA : ∀ x, Ai (A x) = x) (hAAi : ∀ x, A (Ai x) = x) (Ki a : ℝ) (ha0 : 0 ≤ a)
    (hKi : ‖Ai‖ ≤ Ki) (hD : ∀ v, ‖v‖ ≤ a → Ki * ‖A - D v‖ ≤ 1 / 2) (h0 : Ki * ‖G 0‖ ≤ a / 2) :
    ∃ v, ‖v‖ ≤ a ∧ G v = 0 := by
  have hKi0 : 0 ≤ Ki := (norm_nonneg _).trans hKi
  obtain ⟨T, hT⟩ : ∃ T : X → X, T = fun v => v - Ai (G v) := ⟨_, rfl⟩
  have hTd : ∀ v, HasFDerivAt T (ContinuousLinearMap.id ℝ _ - Ai.comp (D v)) v := fun v => by
    rw [hT]
    exact (hasFDerivAt_id v).sub (Ai.hasFDerivAt.comp v (hG v))
  have hbound : ∀ v ∈ Metric.closedBall (0 : X) a,
      ‖ContinuousLinearMap.id ℝ _ - Ai.comp (D v)‖ ≤ 1 / 2 := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv
    have e : ContinuousLinearMap.id ℝ _ - Ai.comp (D v) = Ai.comp (A - D v) := by
      rw [ContinuousLinearMap.comp_sub]
      congr 1
      exact ContinuousLinearMap.ext fun x => (hAiA x).symm
    rw [e]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right hKi (norm_nonneg _)).trans (hD v hv))
  have hlip : ∀ v ∈ Metric.closedBall (0 : X) a, ∀ w ∈ Metric.closedBall (0 : X) a,
      ‖T w - T v‖ ≤ 1 / 2 * ‖w - v‖ := fun v hv w hw =>
    (convex_closedBall (0 : X) a).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hTd x).hasFDerivWithinAt) hbound hv hw
  have hself : MapsTo T (Metric.closedBall 0 a) (Metric.closedBall 0 a) := by
    intro v hv
    have h00 : (0 : X) ∈ Metric.closedBall (0 : X) a := Metric.mem_closedBall_self ha0
    have h4 := hlip 0 h00 v hv
    rw [sub_zero] at h4
    rw [mem_closedBall_zero_iff] at hv ⊢
    have h5 : ‖T 0‖ ≤ a / 2 := by
      simp only [hT, zero_sub, norm_neg]
      exact (Ai.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hKi (norm_nonneg _)).trans h0)
    have h6 : ‖T v‖ ≤ ‖T v - T 0‖ + ‖T 0‖ := by
      simpa using norm_add_le (T v - T 0) (T 0)
    linarith
  have hc : ContractingWith (1 / 2) (hself.restrict T _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := hlip y y.2 x x.2
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨v, hv, hf, -⟩ := hc.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete)
    hself (Metric.mem_closedBall_self ha0) (edist_ne_top _ _)
  refine ⟨v, mem_closedBall_zero_iff.1 hv, ?_⟩
  have h4 : Ai (G v) = 0 := by
    have h5 : T v = v := hf
    rw [hT] at h5
    exact sub_eq_self.1 h5
  rw [← hAAi (G v), h4, map_zero]

/-- exact quadrature with distinct nodes for all large `J` -/
theorem exists_quadrature (hB : 0 < B) : ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∃ h : Fin J → ℝ, Injective h ∧
    ∀ k : Fin r, ∑ s, h s ^ ((k : ℕ) + 1) = J * ∫ x, x ^ ((k : ℕ) + 1) ∂γ := by
  -- the sample
  have hpow : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) γ := by
    intro n
    have h := (memLp_id_gaussianReal (μ := 0) (v := (B ^ 2).toNNReal) (n : ℝ≥0)).integrable_norm_pow'
    change Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 (B ^ 2).toNNReal)
    refine h.mono' (continuous_id.pow n).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp
  set g : Fin r ⊕ Fin r × Fin r → ℝ → ℝ := Sum.elim (fun k x => x ^ ((k : ℕ) + 1))
    (fun p x => ((p.1 : ℝ) + 1) * x ^ (p.1 : ℕ) * bl r p.2 x) with hg
  have hgm : ∀ i, Measurable (g i) := by
    rintro (k | p)
    · exact (continuous_id.pow _).measurable
    · exact ((continuous_const.mul (continuous_id.pow _)).mul (contDiff_bl r p.2).continuous).measurable
  have hgi : ∀ i, Integrable (g i) γ := by
    rintro (k | p)
    · exact hpow _
    · refine (((continuous_const.mul (continuous_id.pow _)).mul
        (contDiff_bl r p.2).continuous)).integrable_of_hasCompactSupport ?_
      have h1 : HasCompactSupport (bl r p.2) := by
        have : HasCompactSupport (chi : ℝ → ℝ) := chi.hasCompactSupport
        exact this.mul_left
      exact h1.mul_left
  obtain ⟨u, hu, hlln⟩ := exists_sample B hB g hgm hgi
  obtain ⟨S, hS1, hS⟩ := bound_bl r
  have hS0 : 0 < S := lt_of_lt_of_le one_pos hS1
  obtain ⟨m, hm⟩ : ∃ m : Fin r → ℝ, m = fun k : Fin r => ∫ x, x ^ ((k : ℕ) + 1) ∂γ := ⟨_, rfl⟩
  obtain ⟨col0, hcol0⟩ : ∃ col0 : Fin r → Fin r → ℝ,
      col0 = fun l k : Fin r => ∫ x, ((k : ℝ) + 1) * x ^ (k : ℕ) * bl r l x ∂γ := ⟨_, rfl⟩
  have hAinj : Injective (ofCols r col0).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => gram_injective B r hB a fun k => ?_
    have h : ofCols r col0 a k = 0 := congrFun ha k
    rw [ofCols_apply, hcol0] at h
    exact h
  obtain ⟨Ae, hAe⟩ : ∃ Ae : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ), ∀ x, Ae x = ofCols r col0 x :=
    ⟨LinearEquiv.ofInjectiveEndo (ofCols r col0).toLinearMap hAinj, fun _ => rfl⟩
  obtain ⟨Ai, hAi⟩ : ∃ Ai : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ), ∀ x, Ai x = Ae.symm x :=
    ⟨Ae.symm.toLinearMap.toContinuousLinearMap, fun _ => rfl⟩
  have hAiA : ∀ x, Ai (ofCols r col0 x) = x := fun x => by
    rw [hAi, ← hAe, Ae.symm_apply_apply]
  have hAAi : ∀ x, ofCols r col0 (Ai x) = x := fun x => by
    rw [hAi, ← hAe, Ae.apply_symm_apply]
  obtain ⟨L, hL0, hLip⟩ := lip_col r hS hS0.le
  -- limits
  have hD0 : Tendsto (fun J => ofCols r (col r u J 0)) atTop (𝓝 (ofCols r col0)) := by
    unfold ofCols
    refine tendsto_finsetSum _ fun l _ => ?_
    have h : Tendsto (fun J => col r u J 0 l) atTop (𝓝 (col0 l)) := by
      refine tendsto_pi_nhds.2 fun k => ?_
      simp only [col, Tv_zero, hcol0]
      exact hlln (.inr (k, l))
    exact (isBoundedBilinearMap_smulRight.continuous.tendsto
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) l, col0 l)).comp
        (tendsto_const_nhds.prodMk_nhds h)
  have hG0 : Tendsto (fun J => mom r m u J 0) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun k => ?_
    have h : Tendsto (fun n : ℕ => (∑ s ∈ Finset.range n, u s ^ ((k : ℕ) + 1)) / n) atTop (𝓝 (m k)) := by
      rw [hm]
      exact hlln (.inl k)
    have := h.sub_const (m k)
    rw [sub_self] at this
    simpa only [mom, Tv_zero, Pi.zero_apply] using this
  -- choice of the radius
  obtain ⟨Ki, hKi⟩ : ∃ Ki : ℝ, Ki = ‖Ai‖ + 1 := ⟨_, rfl⟩
  have hKi0 : 0 < Ki := by rw [hKi]; positivity
  have hL1 : 0 < L + 1 := by linarith
  have hrS : 0 ≤ (r : ℝ) * S := mul_nonneg (Nat.cast_nonneg _) hS0.le
  obtain ⟨a, ha0, ha1, haL, haS⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ Ki * (L * a) ≤ 1 / 4
      ∧ (r : ℝ) * S * a < 1 := by
    have h1 : 0 < 4 * Ki * (L + 1) := mul_pos (mul_pos (by norm_num) hKi0) hL1
    have h2 : (0 : ℝ) < 2 * ((r : ℝ) * S + 1) := by linarith
    refine ⟨min (min 1 (1 / (4 * Ki * (L + 1)))) (1 / (2 * ((r : ℝ) * S + 1))),
      lt_min (lt_min one_pos (one_div_pos.2 h1)) (one_div_pos.2 h2),
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
    · have h3 := (min_le_left (min 1 (1 / (4 * Ki * (L + 1)))) (1 / (2 * ((r : ℝ) * S + 1)))).trans
        (min_le_right _ _)
      rw [le_div_iff₀ h1] at h3
      have h4 : 0 ≤ min (min 1 (1 / (4 * Ki * (L + 1)))) (1 / (2 * ((r : ℝ) * S + 1))) :=
        (lt_min (lt_min one_pos (one_div_pos.2 h1)) (one_div_pos.2 h2)).le
      nlinarith [mul_nonneg hKi0.le h4]
    · have h3 := min_le_right (min 1 (1 / (4 * Ki * (L + 1)))) (1 / (2 * ((r : ℝ) * S + 1)))
      rw [le_div_iff₀ h2] at h3
      have h4 : 0 ≤ min (min 1 (1 / (4 * Ki * (L + 1)))) (1 / (2 * ((r : ℝ) * S + 1))) :=
        (lt_min (lt_min one_pos (one_div_pos.2 h1)) (one_div_pos.2 h2)).le
      nlinarith [mul_nonneg hrS h4]
  have e1 : ∀ᶠ J in atTop, Ki * ‖ofCols r col0 - ofCols r (col r u J 0)‖ ≤ 1 / 4 := by
    have h : Tendsto (fun J => Ki * ‖ofCols r col0 - ofCols r (col r u J 0)‖) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := ofCols r col0)).sub hD0).norm.const_mul Ki
      rwa [sub_self, norm_zero, mul_zero] at this
    exact h.eventually_le_const (by norm_num)
  have e2 : ∀ᶠ J in atTop, Ki * ‖mom r m u J 0‖ ≤ a / 2 := by
    have h : Tendsto (fun J => Ki * ‖mom r m u J 0‖) atTop (𝓝 0) := by
      have := hG0.norm.const_mul Ki
      rwa [norm_zero, mul_zero] at this
    exact h.eventually_le_const (by positivity)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 (e1.and (e2.and (eventually_ge_atTop 1)))
  refine ⟨J₀, fun J hJ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hJ₀ J hJ
  have hbound : ∀ v : Fin r → ℝ, ‖v‖ ≤ a → Ki * ‖ofCols r col0 - ofCols r (col r u J v)‖ ≤ 1 / 2 := by
    intro v hv
    have h5 := hLip u J v (hv.trans ha1)
    have h6 : ofCols r col0 - ofCols r (col r u J v)
        = (ofCols r col0 - ofCols r (col r u J 0))
          - (ofCols r (col r u J v) - ofCols r (col r u J 0)) := by abel
    have h7 : ‖ofCols r col0 - ofCols r (col r u J v)‖
        ≤ ‖ofCols r col0 - ofCols r (col r u J 0)‖ + L * a := by
      rw [h6]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (h5.trans (mul_le_mul_of_nonneg_left hv hL0)))
    refine (mul_le_mul_of_nonneg_left h7 hKi0.le).trans ?_
    rw [mul_add]
    linarith
  obtain ⟨v, hv, hGv⟩ := exists_zero (mom r m u J) (fun v => ofCols r (col r u J v))
    (hasFDerivAt_mom r m u J) (ofCols r col0) Ai hAiA hAAi Ki a ha0.le (by linarith) hbound h2
  have hmono : StrictMono (Tv r v) := by
    refine strictMono_Tv r hS v (lt_of_le_of_lt ?_ haS)
    exact mul_le_mul_of_nonneg_left hv hrS
  refine ⟨fun s => Tv r v (u s), fun s t h => Fin.ext (hu (hmono.injective h)), fun k => ?_⟩
  have h4 := congrFun hGv k
  simp only [mom, Pi.zero_apply, sub_eq_zero] at h4
  have hJ0 : (J : ℝ) ≠ 0 := by
    have : 0 < J := h3
    exact_mod_cast this.ne'
  have h5 : m k = ∫ x, x ^ ((k : ℕ) + 1) ∂γ := congrFun hm k
  rw [Fin.sum_univ_eq_sum_range (fun s => Tv r v (u s) ^ ((k : ℕ) + 1)), ← h5, ← h4]
  field_simp

end SGF.Quad
