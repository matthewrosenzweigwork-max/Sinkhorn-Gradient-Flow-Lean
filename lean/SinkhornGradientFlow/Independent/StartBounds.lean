module

public import SinkhornGradientFlow.Independent.StartInt

/-! # The bounds of the profile in `L^40` (lines 17281 to 17304) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

local instance : Fact (1 ≤ (40 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- a Hermite sum with bounded multipliers, term by term -/
lemma eLpNorm_hermSum_smul_le (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (m w : ℕ → ℝ) {g : ℝ} (g0 : 0 ≤ g)
    (hm : ∀ j ∈ Finset.Icc 1 N, |m j| ≤ g * w j) {e : ℕ → Lp (EuclideanSpace ℝ ι) 40 (gaussianReal 0 1)}
    (he : ∀ m : ℕ → ℝ, eLpNorm (hermSum N fun j => m j • a j) 40 (gaussianReal 0 1)
      = ENNReal.ofReal ‖∑ j ∈ Finset.Icc 1 N, m j • e j‖) :
    eLpNorm (hermSum N fun j => m j • a j) 40 (gaussianReal 0 1)
      ≤ ENNReal.ofReal (g * ∑ j ∈ Finset.Icc 1 N, w j * ‖e j‖) := by
  rw [he]
  refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm j hj) (norm_nonneg _)

/-- `∫_τ^T e^{-0.99(r-τ)} dr ≤ 2` -/
lemma integral_exp_neg_le_two {τ T : ℝ} : ∫ r in τ..T, Real.exp (-0.99 * (r - τ)) ≤ 2 := by
  have d : ∀ r : ℝ, HasDerivAt (fun s => -(Real.exp (-0.99 * (s - τ))) / 0.99) (Real.exp (-0.99 * (r - τ))) r := fun r => by
    have h := ((((hasDerivAt_id r).sub_const τ).const_mul (-0.99 : ℝ)).exp.neg).div_const (0.99 : ℝ)
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have z : -0.99 * (τ - τ) = 0 := by ring
  rw [z, Real.exp_zero]
  have p := (Real.exp_pos (-0.99 * (T - τ))).le
  have q : -Real.exp (-0.99 * (T - τ)) / 0.99 - -1 / 0.99 = (1 - Real.exp (-0.99 * (T - τ))) / 0.99 := by ring
  rw [q, div_le_iff₀ (by norm_num)]
  norm_num at p ⊢
  linarith

/-- variation of constants for one degree -/
lemma respI_backward {θ₀ B t : ℝ} {w : ℝ → ℝ} (cw : Continuous w) {n : ℕ} {τ T : ℝ} (τT : τ ≤ T)
    (d : ∀ r, HasDerivAt (respI θ₀ B t w n)
      (eigenAt θ₀ B t w n r * respI θ₀ B t w n r + t⁻¹ * corrF (t * w r * B) ^ n) r) :
    respI θ₀ B t w n τ = respI θ₀ B t w n T * Real.exp (-∫ l in τ..T, eigenAt θ₀ B t w n l)
      - t⁻¹ * ∫ r in τ..T, corrF (t * w r * B) ^ n * Real.exp (-∫ l in τ..r, eigenAt θ₀ B t w n l) := by
  set lam := eigenAt θ₀ B t w n with hlam
  have clam : Continuous lam := continuous_eigenAt cw n
  have cco : Continuous fun r => corrF (t * w r * B) :=
    continuous_corrF.comp ((continuous_const.mul cw).mul continuous_const)
  have dE : ∀ r, HasDerivAt (fun s => Real.exp (-∫ l in τ..s, lam l))
      (Real.exp (-∫ l in τ..r, lam l) * -lam r) r := fun r =>
    ((clam.integral_hasStrictDerivAt τ r).hasDerivAt.neg).exp
  have dF : ∀ r, HasDerivAt (fun s => respI θ₀ B t w n s * Real.exp (-∫ l in τ..s, lam l))
      (t⁻¹ * (corrF (t * w r * B) ^ n * Real.exp (-∫ l in τ..r, lam l))) r := fun r => by
    refine ((d r).mul (dE r)).congr_deriv ?_
    ring
  have cE : Continuous fun s => Real.exp (-∫ l in τ..s, lam l) :=
    continuous_iff_continuousAt.2 fun r => (dE r).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := τ) (b := T) (fun r _ => dF r)
    ((continuous_const.mul ((cco.pow n).mul cE)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  have z : ∫ l in τ..τ, lam l = 0 := intervalIntegral.integral_same
  rw [z, neg_zero, Real.exp_zero, mul_one] at h
  rw [h]
  ring

/-- **l. 17281–17304**: the bounds of `v` in `L^40`: the constant `C` depends on `K` but not on `t` or on the polynomial, the
time `τ_*` and the constant `C_*` not on `T` and `α` -/
theorem profile_bounds {B θ₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) (K : ℝ) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ → ∀ w, IsScalar B t w → ∀ (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι),
      eLpNorm (hermSum N a) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal (K + 1) → ∃ τs Cs : ℝ, 0 ≤ τs ∧ ∀ α > 0, ∀ T > 1, ∀ τ ≤ T,
        eLpNorm (profile θ₀ B t w N a α T τ) 40 (gaussianReal 0 1) +
            eLpNorm (profileRate θ₀ B t w N a α T τ) 40 (gaussianReal 0 1) ≤
          ENNReal.ofReal ((if τs ≤ τ then C else Cs) * ell B α T τ) := by
  obtain ⟨C₁, t₁, t10, H1⟩ := propagator_bound ι hB hB2 hθ
  obtain ⟨t₂, t20, H2⟩ := response_integral hB hB1 hB2 hθ
  set K' : ℝ := max (K + 1) 0 with hK'
  have K'0 : 0 ≤ K' := le_max_right _ _
  set D : ℝ := |C₁| * 3 + 1 with hD
  have D0 : 0 < D := by positivity
  refine ⟨3 * K' + 4, min (min t₁ t₂) (1 / D), lt_min (lt_min t10 t20) (one_div_pos.2 D0),
    fun t t0 tt w hw N a ha => ?_⟩
  have tt1 : t < t₁ := tt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have tt2 : t < t₂ := tt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have tD : t * D < 1 := (lt_div_iff₀ D0).1 (tt.trans_le (min_le_right _ _))
  have cw := continuous_isScalar hw
  obtain ⟨K₀, K00, hK₀⟩ := isScalar_le_exp hB t0 hw
  obtain ⟨e, he⟩ := exists_hermLp N a
  have B4 : B ^ 4 ≤ 1.11 := by
    have x : B ^ 4 = (B ^ 2) ^ 2 := by ring
    rw [x]
    have := pow_le_pow_left₀ (sq_nonneg B) hB2.le 2
    norm_num at this ⊢
    linarith
  -- the constants of the degrees of `a`
  have ex : ∀ j : ℕ, ∃ c C : ℝ, 1 ≤ j → 0 < c ∧ ∀ T : ℝ,
      0 < respI θ₀ B t w (2 * j) T ∧
      HasDerivAt (respI θ₀ B t w (2 * j))
        (eigenAt θ₀ B t w (2 * j) T * respI θ₀ B t w (2 * j) T + t⁻¹ * corrF (t * w T * B) ^ (2 * j)) T ∧
      (0 ≤ T → c * Real.exp (0.99 * T) ≤ respI θ₀ B t w (2 * j) T) ∧
      (T ≤ 0 → respI θ₀ B t w (2 * j) T ≤ C * Real.exp (2 * j * B ^ 2 * T)) := by
    intro j
    by_cases j1 : 1 ≤ j
    · obtain ⟨c, C, c0, h⟩ := H2 t t0 tt2 w hw j j1
      exact ⟨c, C, fun _ => ⟨c0, fun T => (h T).2⟩⟩
    · exact ⟨0, 0, fun h => absurd h j1⟩
  choose c C hc using ex
  have j1 : ∀ j ∈ Finset.Icc 1 N, 1 ≤ j := fun j hj => (Finset.mem_Icc.1 hj).1
  set M1 : ℝ := ∑ j ∈ Finset.Icc 1 N, (c j)⁻¹ * ‖e j‖ with hM1
  set M2 : ℝ := ∑ j ∈ Finset.Icc 1 N, (C j * (c j)⁻¹) * ‖e j‖ with hM2
  set M3 : ℝ := ∑ j ∈ Finset.Icc 1 N, ((t * B * K₀) ^ (2 * j) * (c j)⁻¹) * ‖e j‖ with hM3
  have Cpos : ∀ j ∈ Finset.Icc 1 N, 0 ≤ C j := fun j hj => by
    have h := (hc j (j1 j hj)).2 0
    have p := h.1.le.trans (h.2.2.2 le_rfl)
    rw [mul_zero, Real.exp_zero, mul_one] at p
    exact p
  have M10 : 0 ≤ M1 := Finset.sum_nonneg fun j hj =>
    mul_nonneg (inv_nonneg.2 (hc j (j1 j hj)).1.le) (norm_nonneg _)
  have M20 : 0 ≤ M2 := Finset.sum_nonneg fun j hj =>
    mul_nonneg (mul_nonneg (Cpos j hj) (inv_nonneg.2 (hc j (j1 j hj)).1.le)) (norm_nonneg _)
  have tBK : 0 ≤ t * B * K₀ := mul_nonneg (mul_nonneg t0.le hB.le) K00.le
  have M30 : 0 ≤ M3 := Finset.sum_nonneg fun j hj =>
    mul_nonneg (mul_nonneg (pow_nonneg tBK _) (inv_nonneg.2 (hc j (j1 j hj)).1.le)) (norm_nonneg _)
  set Cst : ℝ := 2 * (t⁻¹ * M1) with hCst
  have Cst0 : 0 ≤ Cst := mul_nonneg two_pos.le (mul_nonneg (inv_nonneg.2 t0.le) M10)
  set V : ℝ := K' + Cst + M2 with hV
  set F : ℝ := Cst + t⁻¹ * M3 with hF
  have F0 : 0 ≤ F := add_nonneg Cst0 (mul_nonneg (inv_nonneg.2 t0.le) M30)
  have V0 : 0 ≤ V := add_nonneg (add_nonneg K'0 Cst0) M20
  refine ⟨2 * Cst, 3 * V + F, mul_nonneg two_pos.le Cst0, fun α α0 T T1 τ τT => ?_⟩
  have T0 : 0 ≤ T := zero_le_one.trans T1.le
  set lam : ℕ → ℝ → ℝ := fun j => eigenAt θ₀ B t w (2 * j) with hlam
  set co : ℝ → ℝ := fun r => corrF (t * w r * B) with hco
  have cco : Continuous co := continuous_corrF.comp ((continuous_const.mul cw).mul continuous_const)
  have clam : ∀ j, Continuous (lam j) := fun j => continuous_eigenAt cw _
  have co0 : ∀ r, 0 ≤ co r := fun r => corrF_nonneg (mul_pos (mul_pos t0 (hw.mem r).1) hB).le
  have co1 : ∀ r, co r ≤ 1 := fun r => (corrF_mem _).2.le
  set β : ℕ → ℝ := fun j => α / respI θ₀ B t w (2 * j) T with hβ
  have IT : ∀ j ∈ Finset.Icc 1 N, 0 < respI θ₀ B t w (2 * j) T := fun j hj => ((hc j (j1 j hj)).2 T).1
  have β0 : ∀ j ∈ Finset.Icc 1 N, 0 ≤ β j := fun j hj => (div_pos α0 (IT j hj)).le
  set E : ℝ := α * Real.exp (-0.99 * T) with hE
  have E0 : 0 ≤ E := mul_nonneg α0.le (Real.exp_pos _).le
  have βle : ∀ j ∈ Finset.Icc 1 N, β j ≤ E * (c j)⁻¹ := fun j hj => by
    have low := ((hc j (j1 j hj)).2 T).2.2.1 T0
    have c0 := (hc j (j1 j hj)).1
    have p := mul_pos c0 (Real.exp_pos (0.99 * T))
    refine (div_le_div_of_nonneg_left α0.le p low).trans (le_of_eq ?_)
    have x : -0.99 * T = -(0.99 * T) := by ring
    rw [hE, x, Real.exp_neg, div_eq_mul_inv, mul_inv]
    ring
  -- the input polynomial
  set mT : ℝ := ‖∑ j ∈ Finset.Icc 1 N, β j • e j‖ with hmT
  have mTle : mT ≤ E * M1 := by
    have h := eLpNorm_hermSum_smul_le N a β (fun j => (c j)⁻¹) E0 (fun j hj => by
      rw [abs_of_nonneg (β0 j hj)]
      exact βle j hj) he
    rw [he] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg E0 M10)).1 h
  -- the forcing term
  have force : ∀ r, ‖∑ j ∈ Finset.Icc 1 N, (co r ^ (2 * j) * β j) • e j‖ ≤ mT := fun r => by
    have h := eLpNorm_mehler_le (ρ := co r) (pow_le_one₀ (co0 r) (co1 r))
      (continuous_hermSum N fun j => β j • a j).stronglyMeasurable (p := 40) (by norm_num) (by simp)
    rw [mehler_hermSum (by linarith [co0 r]) (co1 r)] at h
    have x : (fun j => co r ^ (2 * j) • β j • a j) = fun j => (co r ^ (2 * j) * β j) • a j :=
      funext fun j => smul_smul _ _ _
    rw [x, he, he] at h
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h
  -- the profile
  have prof : profile θ₀ B t w N a α T τ = hermSum N fun j => (respI θ₀ B t w (2 * j) τ * β j) • a j := rfl
  set v : ℝ := ‖∑ j ∈ Finset.Icc 1 N, (respI θ₀ B t w (2 * j) τ * β j) • e j‖ with hv
  have nv : eLpNorm (profile θ₀ B t w N a α T τ) 40 (gaussianReal 0 1) = ENNReal.ofReal v := by rw [prof, he]
  -- the two regimes
  have pos : τ ∈ Set.univ := mem_univ _
  have vmain : v ≤ K' * (α * Real.exp (-0.99 * (T - τ))) + Cst * E := by
    set P : ℝ → ℕ → ℝ := fun r j => Real.exp (-∫ l in τ..r, lam j l) with hP
    have split : ∑ j ∈ Finset.Icc 1 N, (respI θ₀ B t w (2 * j) τ * β j) • e j
        = α • (∑ j ∈ Finset.Icc 1 N, P T j • e j)
          - t⁻¹ • ∫ r in τ..T, ∑ j ∈ Finset.Icc 1 N, (P r j * (co r ^ (2 * j) * β j)) • e j := by
      have cP : ∀ j, Continuous fun r => P r j := fun j =>
        continuous_iff_continuousAt.2 fun r =>
          (((clam j).integral_hasStrictDerivAt τ r).hasDerivAt.neg).exp.continuousAt
      have int : ∫ r in τ..T, ∑ j ∈ Finset.Icc 1 N, (P r j * (co r ^ (2 * j) * β j)) • e j
          = ∑ j ∈ Finset.Icc 1 N, (β j * ∫ r in τ..T, co r ^ (2 * j) * P r j) • e j := by
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_smul_const, ← intervalIntegral.integral_const_mul]
          congr 1
          exact intervalIntegral.integral_congr fun r _ => by ring
        · exact fun j _ => (((cP j).mul ((cco.pow _).mul continuous_const)).smul continuous_const).intervalIntegrable _ _
      rw [int, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have b := respI_backward (θ₀ := θ₀) (B := B) (t := t) (n := 2 * j) cw τT
        fun r => ((hc j (j1 j hj)).2 r).2.1
      have q : respI θ₀ B t w (2 * j) T * β j = α := mul_div_cancel₀ _ (IT j hj).ne'
      rw [smul_smul, smul_smul, ← sub_smul]
      congr 1
      rw [b]
      change (respI θ₀ B t w (2 * j) T * P T j - t⁻¹ * ∫ r in τ..T, co r ^ (2 * j) * P r j) * β j = _
      linear_combination (P T j) * q
    have first : ‖∑ j ∈ Finset.Icc 1 N, P T j • e j‖ ≤ Real.exp (-0.99 * (T - τ)) * K' := by
      have h := (H1 t t0 tt1).2 w hw τ T τT N a
      change eLpNorm (hermSum N fun j => P T j • a j) 40 (gaussianReal 0 1) ≤ _ at h
      have g1 : eLpNorm (hermSum N a) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal K' :=
        ha.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      rw [he] at h
      have h' := h.trans (mul_le_mul_right g1 _)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at h'
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le K'0)).1 h'
    have second : ‖∫ r in τ..T, ∑ j ∈ Finset.Icc 1 N, (P r j * (co r ^ (2 * j) * β j)) • e j‖ ≤ (E * M1) * 2 := by
      have pt : ∀ r, τ ≤ r → ‖∑ j ∈ Finset.Icc 1 N, (P r j * (co r ^ (2 * j) * β j)) • e j‖
          ≤ (E * M1) * Real.exp (-0.99 * (r - τ)) := fun r hr => by
        have h := (H1 t t0 tt1).2 w hw τ r hr N fun j => (co r ^ (2 * j) * β j) • a j
        change eLpNorm (hermSum N fun j => P r j • (co r ^ (2 * j) * β j) • a j) 40 (gaussianReal 0 1) ≤ _ at h
        have x : (fun j => P r j • (co r ^ (2 * j) * β j) • a j) = fun j => (P r j * (co r ^ (2 * j) * β j)) • a j :=
          funext fun j => smul_smul _ _ _
        rw [x, he, he, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
        have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).1 h
        rw [mul_comm (E * M1)]
        exact h'.trans (mul_le_mul_of_nonneg_left ((force r).trans mTle) (Real.exp_pos _).le)
      have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) τT
        (g := fun r => (E * M1) * Real.exp (-0.99 * (r - τ))) (.of_forall fun r hr => pt r hr.1.le)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      refine h.trans ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left integral_exp_neg_le_two (mul_nonneg E0 M10)
    rw [hv, split]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg α0.le, Real.norm_of_nonneg (inv_nonneg.2 t0.le)]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_left first α0.le).trans (le_of_eq ?_)
      ring
    · refine (mul_le_mul_of_nonneg_left second (inv_nonneg.2 t0.le)).trans (le_of_eq ?_)
      rw [hCst]
      ring
  -- the rate
  set f : ℝ := ‖∑ j ∈ Finset.Icc 1 N, (co τ ^ (2 * j) * β j) • e j‖ with hf
  have rate : eLpNorm (profileRate θ₀ B t w N a α T τ) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal (2 * v + t⁻¹ * f) := by
    set d : ℝ := corrF (t * w τ ^ 2) with hd
    set b : ℝ := 1 - θ₀ * t ^ 30 with hb
    obtain ⟨-, -, sz, pert, -⟩ := (H1 t t0 tt1).1 (w τ) (hw.mem τ)
    have V1 := pert (profile θ₀ B t w N a α T τ) (by rw [prof]; exact memLp_hermSum _ _ 40 (by simp))
      (fun u => by rw [prof]; exact hermSum_neg _ _ _) (by rw [prof]; exact integral_hermSum _ _)
    rw [← hb, ← hd] at V1 sz
    have small : C₁ * (b * co τ ^ 4 + t⁻¹ * d ^ 2) ≤ 1 := by
      refine sz.trans ?_
      have x : C₁ * (2 * B ^ 4) * t ≤ |C₁| * 3 * t := by
        refine mul_le_mul_of_nonneg_right ?_ t0.le
        refine mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _)
      have y : t * D = |C₁| * 3 * t + t := by
        rw [hD]
        ring
      linarith
    have b0 : 0 ≤ b := by
      have t1 : t ≤ 1 := by
        have : (1 : ℝ) ≤ D := le_add_of_nonneg_left (by positivity)
        nlinarith
      have x := pow_le_pow_of_le_one t0.le t1 (by norm_num : 1 ≤ 30)
      rw [pow_one] at x
      have y : θ₀ * t ^ 30 ≤ 1 := by
        have z := (H1 t t0 tt1).1 (w τ) (hw.mem τ)
        have q := (z.2.2.2.2 1 le_rfl).1
        unfold eigen at q
        rw [← hb] at q
        by_contra hcon
        have bn : b < 0 := by
          rw [hb]
          linarith [not_le.1 hcon]
        have p1 : corrF (t * w τ * B) ^ (2 * (2 * 1)) ≤ 1 := pow_le_one₀ (co0 τ) (co1 τ)
        have p2 : 0 ≤ t⁻¹ * corrF (t * w τ ^ 2) ^ (2 * 1) :=
          mul_nonneg (inv_nonneg.2 t0.le) (pow_nonneg (corrF_nonneg (mul_nonneg t0.le (sq_nonneg _))) _)
        have p3 := mul_nonpos_of_nonpos_of_nonneg bn.le (sub_nonneg.2 p1)
        norm_num at q p2 p3
        linarith
      rw [hb]
      linarith
    have b1 : b ≤ 1 := by
      have := mul_nonneg hθ (pow_nonneg t0.le 30)
      rw [hb]
      linarith
    have opa : eLpNorm (opA b t (co τ) d (profile θ₀ B t w N a α T τ)) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal (2 * v) := by
      set g := profile θ₀ B t w N a α T τ with hg
      have x : opA b t (co τ) d g = (fun u => opA b t (co τ) d g u - b • g u) + b • g := funext fun u => by
        rw [Pi.add_apply, Pi.smul_apply, sub_add_cancel]
      rw [x]
      refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 40)).trans ?_
      have p : eLpNorm (b • g) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal v := by
        rw [eLpNorm_const_smul, Real.enorm_of_nonneg b0, nv]
        exact mul_le_of_le_one_left zero_le (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal b1)
      have q : eLpNorm (fun u => opA b t (co τ) d g u - b • g u) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal v := by
        refine V1.trans ?_
        rw [nv]
        exact mul_le_of_le_one_left zero_le (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal small)
      refine (add_le_add q p).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), two_mul]
    have inp : mehler (co τ) (inputPoly θ₀ B t w N a α T) = hermSum N fun j => (co τ ^ (2 * j) * β j) • a j := by
      unfold inputPoly
      rw [mehler_hermSum (by linarith [co0 τ]) (co1 τ)]
      congr 1
      exact funext fun j => smul_smul _ _ _
    have x : profileRate θ₀ B t w N a α T τ = opA b t (co τ) d (profile θ₀ B t w N a α T τ)
        + t⁻¹ • mehler (co τ) (inputPoly θ₀ B t w N a α T) := rfl
    rw [x]
    refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 40)).trans ?_
    have y : eLpNorm (t⁻¹ • mehler (co τ) (inputPoly θ₀ B t w N a α T)) 40 (gaussianReal 0 1)
        = ENNReal.ofReal (t⁻¹ * f) := by
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.2 t0.le), inp, he,
        ← ENNReal.ofReal_mul (inv_nonneg.2 t0.le)]
    refine (add_le_add opa y.le).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg two_pos.le (norm_nonneg _)) (mul_nonneg (inv_nonneg.2 t0.le) (norm_nonneg _))]
  have f1 : f ≤ E * M1 := (force τ).trans mTle
  -- assemble
  refine (add_le_add nv.le rate).trans ?_
  have v0 : 0 ≤ v := norm_nonneg _
  have f0 : 0 ≤ f := norm_nonneg _
  rw [← ENNReal.ofReal_add v0 (add_nonneg (mul_nonneg two_pos.le v0) (mul_nonneg (inv_nonneg.2 t0.le) f0))]
  refine ENNReal.ofReal_le_ofReal ?_
  have B99 : (0 : ℝ) ≤ 2 * B ^ 2 - 0.99 := by
    norm_num
    linarith
  set L : ℝ := α * Real.exp (-0.99 * (T - τ)) with hL
  have L0 : 0 ≤ L := mul_nonneg α0.le (Real.exp_pos _).le
  have ell_pos : 0 ≤ τ → ell B α T τ = L := fun h => by
    unfold ell
    rw [min_eq_left (Real.one_le_exp (mul_nonneg B99 h)), mul_one]
  have EL : 0 ≤ τ → E ≤ L := fun h => by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) α0.le
    linarith
  have tf : t⁻¹ * f ≤ Cst * E := by
    have h := mul_le_mul_of_nonneg_left f1 (inv_nonneg.2 t0.le)
    refine h.trans ?_
    have p : 0 ≤ t⁻¹ * M1 * E := mul_nonneg (mul_nonneg (inv_nonneg.2 t0.le) M10) E0
    rw [hCst]
    linarith
  split_ifs with hs
  · have τ0 : 0 ≤ τ := (mul_nonneg two_pos.le Cst0).trans hs
    have CE : Cst * E ≤ L := by
      have x : E = L * Real.exp (-0.99 * τ) := by
        rw [hE, hL, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have y : Cst ≤ Real.exp (0.99 * τ) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        norm_num
        linarith
      have z : Cst * Real.exp (-0.99 * τ) ≤ 1 := by
        have q : -0.99 * τ = -(0.99 * τ) := by ring
        rw [q, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact y
      rw [x, mul_left_comm]
      exact mul_le_of_le_one_right L0 z
    rw [ell_pos τ0]
    have a1 : v ≤ (K' + 1) * L := by
      refine vmain.trans ?_
      linarith
    linarith [tf.trans CE]
  · rcases le_or_gt 0 τ with τ0 | τ0
    · rw [ell_pos τ0]
      have a1 : v ≤ V * L := by
        refine vmain.trans ?_
        have p := mul_le_mul_of_nonneg_left (EL τ0) Cst0
        have q := mul_nonneg M20 L0
        rw [hV]
        linarith
      have a2 : t⁻¹ * f ≤ F * L := by
        refine tf.trans ?_
        have p := mul_le_mul_of_nonneg_left (EL τ0) Cst0
        have q := mul_nonneg (mul_nonneg (inv_nonneg.2 t0.le) M30) L0
        rw [hF]
        linarith
      linarith
    · set G : ℝ := Real.exp (2 * B ^ 2 * τ) with hG
      have G0 : 0 ≤ G := (Real.exp_pos _).le
      have ell_neg : ell B α T τ = E * G := by
        unfold ell
        have x : Real.exp ((2 * B ^ 2 - 0.99) * τ) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos B99 τ0.le)
        rw [min_eq_right x, hE, hG, mul_assoc, ← Real.exp_add, mul_assoc α, ← Real.exp_add]
        congr 2
        ring
      have eg : ∀ j ∈ Finset.Icc 1 N, Real.exp (2 * j * B ^ 2 * τ) ≤ G := fun j hj => by
        refine Real.exp_le_exp.2 ?_
        have x : (1 : ℝ) ≤ j := by exact_mod_cast j1 j hj
        have y : B ^ 2 * τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) τ0.le
        have z := mul_le_mul_of_nonpos_right x y
        linarith
      have a1 : v ≤ V * (E * G) := by
        have m : ∀ j ∈ Finset.Icc 1 N, |respI θ₀ B t w (2 * j) τ * β j| ≤ (E * G) * (C j * (c j)⁻¹) := by
          intro j hj
          have h := (hc j (j1 j hj)).2 τ
          rw [abs_of_nonneg (mul_nonneg h.1.le (β0 j hj))]
          have p := (h.2.2.2 τ0.le).trans (mul_le_mul_of_nonneg_left (eg j hj) (Cpos j hj))
          refine (mul_le_mul p (βle j hj) (β0 j hj) (mul_nonneg (Cpos j hj) G0)).trans (le_of_eq ?_)
          ring
        have h := eLpNorm_hermSum_smul_le N a _ (fun j => C j * (c j)⁻¹) (mul_nonneg E0 G0) m he
        rw [he] at h
        have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg E0 G0) M20)).1 h
        refine h'.trans ?_
        rw [mul_comm V, hV]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg K'0 Cst0)) (mul_nonneg E0 G0)
      have a2 : t⁻¹ * f ≤ F * (E * G) := by
        have m : ∀ j ∈ Finset.Icc 1 N, |co τ ^ (2 * j) * β j| ≤ (E * G) * ((t * B * K₀) ^ (2 * j) * (c j)⁻¹) := by
          intro j hj
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg (co0 τ) _) (β0 j hj))]
          have p : co τ ≤ t * B * K₀ * Real.exp (B ^ 2 * τ) := by
            have x0 : 0 ≤ t * w τ * B := (mul_pos (mul_pos t0 (hw.mem τ).1) hB).le
            refine (corrF_le x0).trans ?_
            have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK₀ τ τ0.le) t0.le) hB.le
            refine h.trans (le_of_eq ?_)
            ring
          have q : co τ ^ (2 * j) ≤ (t * B * K₀) ^ (2 * j) * G := by
            refine (pow_le_pow_left₀ (co0 τ) p _).trans ?_
            rw [mul_pow, ← Real.exp_nat_mul]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg tBK _)
            have x : ((2 * j : ℕ) : ℝ) * (B ^ 2 * τ) = 2 * j * B ^ 2 * τ := by
              push_cast
              ring
            rw [x]
            exact eg j hj
          refine (mul_le_mul q (βle j hj) (β0 j hj) (mul_nonneg (pow_nonneg tBK _) G0)).trans (le_of_eq ?_)
          ring
        have h := eLpNorm_hermSum_smul_le N a _ (fun j => (t * B * K₀) ^ (2 * j) * (c j)⁻¹) (mul_nonneg E0 G0) m he
        rw [he] at h
        have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg E0 G0) M30)).1 h
        have h'' := mul_le_mul_of_nonneg_left h' (inv_nonneg.2 t0.le)
        refine h''.trans ?_
        have p := mul_nonneg Cst0 (mul_nonneg E0 G0)
        rw [hF]
        linarith
      rw [ell_neg]
      linarith

end SGF.StartText
