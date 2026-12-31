module

public import SinkhornGradientFlow.Independent.StartProp
public import SinkhornGradientFlow.Independent.StartScalar

/-! # The response integrals `I_n` and the equation for the profile (lines 17206 to 17226) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- the range of the correlations and of the even eigenvalues along the trajectory -/
lemma scalar_eigen_bounds {B θ₀ : ℝ} (hB : 0 < B) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) : ∃ t₀ > 0, ∀ t, 0 < t →
    t < t₀ → ∀ w ∈ Ioo 0 B, corrF (t * w * B) ∈ Ioc 0 (t * B ^ 2) ∧
      ∀ j : ℕ, 1 ≤ j → eigen (1 - θ₀ * t ^ 30) t (corrF (t * w * B)) (corrF (t * w ^ 2)) (2 * j) ∈ Icc (0.99 : ℝ) 1 := by
  obtain ⟨C, t₀, t00, H⟩ := propagator_bound Unit hB hB2 hθ
  refine ⟨t₀, t00, fun t t0 tt w hw => ?_⟩
  obtain ⟨h1, -, -, -, h5⟩ := (H t t0 tt).1 w hw
  exact ⟨h1, h5⟩

/-- the trajectory is at most a multiple of `e^{B²τ}` for `τ ≤ 0` -/
lemma isScalar_le_exp {B t : ℝ} (hB : 0 < B) (ht : 0 < t) {w : ℝ → ℝ} (hw : IsScalar B t w) :
    ∃ K > 0, ∀ τ ≤ 0, w τ ≤ K * Real.exp (B ^ 2 * τ) := by
  obtain ⟨-, -, v, v0, dv, uniq, mem, -, -, -, c, c0, C, asy⟩ := scalar_trajectory hB ht
  have e : w = v := uniq w hw.start hw.deriv
  refine ⟨c + |C|, by positivity, fun τ hτ => ?_⟩
  have h := (abs_le.1 (asy τ hτ)).2
  have p : C * Real.exp (3 * B ^ 2 * τ) ≤ |C| * Real.exp (B ^ 2 * τ) := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg C)
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg B) hτ
    linarith
  rw [e]
  linarith

lemma continuous_isScalar {B t : ℝ} {w : ℝ → ℝ} (hw : IsScalar B t w) : Continuous w :=
  continuous_iff_continuousAt.2 fun x => (hw.deriv x).continuousAt

lemma continuous_eigenAt {θ₀ B t : ℝ} {w : ℝ → ℝ} (cw : Continuous w) (n : ℕ) : Continuous (eigenAt θ₀ B t w n) := by
  have cc : Continuous fun l => corrF (t * w l * B) := continuous_corrF.comp ((continuous_const.mul cw).mul continuous_const)
  have cd : Continuous fun l => corrF (t * w l ^ 2) := continuous_corrF.comp (continuous_const.mul (cw.pow 2))
  unfold eigenAt eigen
  exact (continuous_const.mul (continuous_const.sub (cc.pow _))).sub (continuous_const.mul (cd.pow _))

/-- **l. 17206–17223 and 17298–17303**: `I_n` for an even degree `n = 2j`: it is finite, solves `I' = λ I + t⁻¹ c^n`, and has
the bounds used for `T ≥ 0` and for `T ≤ 0` -/
theorem response_integral {B θ₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) : ∃ t₀ > 0, ∀ t, 0 < t →
    t < t₀ → ∀ w, IsScalar B t w → ∀ j : ℕ, 1 ≤ j → ∃ c C : ℝ, 0 < c ∧ ∀ T : ℝ,
      IntegrableOn (fun r => corrF (t * w r * B) ^ (2 * j) * Real.exp (∫ l in r..T, eigenAt θ₀ B t w (2 * j) l)) (Iic T) ∧
      0 < respI θ₀ B t w (2 * j) T ∧
      HasDerivAt (respI θ₀ B t w (2 * j))
        (eigenAt θ₀ B t w (2 * j) T * respI θ₀ B t w (2 * j) T + t⁻¹ * corrF (t * w T * B) ^ (2 * j)) T ∧
      (0 ≤ T → c * Real.exp (0.99 * T) ≤ respI θ₀ B t w (2 * j) T) ∧
      (T ≤ 0 → respI θ₀ B t w (2 * j) T ≤ C * Real.exp (2 * j * B ^ 2 * T)) := by
  have B0 : 0 < B := hB
  obtain ⟨t₀, t00, H⟩ := scalar_eigen_bounds hB hB2 hθ
  refine ⟨t₀, t00, fun t t0 tt w hw j j1 => ?_⟩
  obtain ⟨K, K0, hK⟩ := isScalar_le_exp hB t0 hw
  have cw := continuous_isScalar hw
  set n : ℕ := 2 * j with hn
  set co : ℝ → ℝ := fun r => corrF (t * w r * B) with hco
  set lam : ℝ → ℝ := eigenAt θ₀ B t w n with hlam
  have clam : Continuous lam := continuous_eigenAt cw n
  have cco : Continuous co := continuous_corrF.comp ((continuous_const.mul cw).mul continuous_const)
  have cpos : ∀ r, 0 < co r := fun r => (H t t0 tt (w r) (hw.mem r)).1.1
  have lb : ∀ r, lam r ∈ Icc (0.99 : ℝ) 1 := fun r => (H t t0 tt (w r) (hw.mem r)).2 j j1
  have cle : ∀ r ≤ 0, co r ≤ t * B * K * Real.exp (B ^ 2 * r) := fun r hr => by
    have x0 : 0 ≤ t * w r * B := (mul_pos (mul_pos t0 (hw.mem r).1) hB).le
    refine (corrF_le x0).trans ?_
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK r hr) t0.le) hB.le
    refine h.trans (le_of_eq ?_)
    ring
  set Λ : ℝ → ℝ := fun T => ∫ l in (0 : ℝ)..T, lam l with hΛ
  have split : ∀ r T, ∫ l in r..T, lam l = Λ T - Λ r := fun r T => by
    rw [hΛ]
    exact (intervalIntegral.integral_interval_sub_left (clam.intervalIntegrable _ _) (clam.intervalIntegrable _ _)).symm
  have dΛ : ∀ T, HasDerivAt Λ (lam T) T := fun T => (clam.integral_hasStrictDerivAt 0 T).hasDerivAt
  have cΛ : Continuous Λ := continuous_iff_continuousAt.2 fun x => (dΛ x).continuousAt
  have lamle : ∀ r T, r ≤ T → ∫ l in r..T, lam l ≤ T - r := fun r T h => by
    have p := intervalIntegral.integral_mono_on (μ := volume) h (clam.intervalIntegrable r T)
      (intervalIntegrable_const (c := (1 : ℝ))) fun x _ => (lb x).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one] at p
  have lamge : ∀ r T, r ≤ T → 0.99 * (T - r) ≤ ∫ l in r..T, lam l := fun r T h => by
    have p := intervalIntegral.integral_mono_on (μ := volume) h (intervalIntegrable_const (c := (0.99 : ℝ)))
      (clam.intervalIntegrable r T) fun x _ => (lb x).1
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at p
  set g : ℝ → ℝ := fun r => co r ^ n * Real.exp (-Λ r) with hg
  have cg : Continuous g := (cco.pow _).mul (Real.continuous_exp.comp cΛ.neg)
  have gpos : ∀ r, 0 < g r := fun r => mul_pos (pow_pos (cpos r) _) (Real.exp_pos _)
  set a : ℝ := (n : ℝ) * B ^ 2 - 1 with ha
  have a0 : 0 < a := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have := mul_le_mul this hB1.le zero_le_one (Nat.cast_nonneg (α := ℝ) n)
    rw [ha]
    linarith
  -- the bound for the integrand with the terminal time `T ≤ 0`
  have bnd : ∀ r T, r ≤ T → T ≤ 0 → co r ^ n * Real.exp (∫ l in r..T, lam l)
      ≤ ((t * B * K) ^ n * Real.exp T) * Real.exp (a * r) := fun r T h hT => by
    have p1 := pow_le_pow_left₀ (cpos r).le (cle r (h.trans hT)) n
    have p2 := Real.exp_le_exp.2 (lamle r T h)
    refine (mul_le_mul p1 p2 (Real.exp_pos _).le (by positivity)).trans (le_of_eq ?_)
    have e : Real.exp (n * (B ^ 2 * r)) * Real.exp (T - r) = Real.exp T * Real.exp (a * r) := by
      rw [← Real.exp_add, ← Real.exp_add, ha]
      congr 1
      ring
    rw [mul_pow (t * B * K), ← Real.exp_nat_mul, mul_assoc, e, ← mul_assoc]
  have ig0 : IntegrableOn g (Iic 0) := by
    refine ((integrableOn_exp_mul_Iic a0 0).const_mul ((t * B * K) ^ n)).mono' cg.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Iic).mono fun r (hr : r ≤ 0) => ?_
    rw [Real.norm_of_nonneg (gpos r).le]
    have h := bnd r 0 hr le_rfl
    have e : ∫ l in r..(0 : ℝ), lam l = -Λ r := by
      rw [split]
      have z : Λ 0 = 0 := intervalIntegral.integral_same
      rw [z, zero_sub]
    rw [e, Real.exp_zero, mul_one] at h
    exact h
  have igT : ∀ T, IntegrableOn g (Iic T) := fun T => by
    refine (ig0.union (cg.integrableOn_Icc (a := 0) (b := T))).mono_set fun x (hx : x ≤ T) => ?_
    rcases le_total x 0 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hx⟩
  have integrand : ∀ T, (fun r => co r ^ n * Real.exp (∫ l in r..T, lam l)) = fun r => Real.exp (Λ T) * g r :=
    fun T => funext fun r => by
      rw [split, hg, sub_eq_add_neg, Real.exp_add]
      ring
  have iT : ∀ T, IntegrableOn (fun r => co r ^ n * Real.exp (∫ l in r..T, lam l)) (Iic T) := fun T => by
    rw [integrand]
    exact (igT T).const_mul _
  have repr : ∀ T, respI θ₀ B t w n T = t⁻¹ * (Real.exp (Λ T) * ∫ r in Iic T, g r) := fun T => by
    have h : ∫ r in Iic T, co r ^ n * Real.exp (∫ l in r..T, lam l) = Real.exp (Λ T) * ∫ r in Iic T, g r := by
      rw [integrand, integral_const_mul]
    exact congrArg (t⁻¹ * ·) h
  have G0 : ∀ T, 0 < ∫ r in Iic T, g r := fun T => by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun r => (gpos r).le) (igT T)]
    have s : Function.support g = univ := eq_univ_of_forall fun r => (gpos r).ne'
    rw [s, univ_inter, Real.volume_Iic]
    exact ENNReal.zero_lt_top
  have pos : ∀ T, 0 < respI θ₀ B t w n T := fun T => by
    rw [repr]
    exact mul_pos (inv_pos.2 t0) (mul_pos (Real.exp_pos _) (G0 T))
  have der : ∀ T, HasDerivAt (respI θ₀ B t w n)
      (lam T * respI θ₀ B t w n T + t⁻¹ * co T ^ n) T := fun T => by
    have e : respI θ₀ B t w n = fun s => t⁻¹ * (Real.exp (Λ s) * ((∫ r in Iic 0, g r) + ∫ r in (0 : ℝ)..s, g r)) := by
      funext s
      rw [repr, ← intervalIntegral.integral_Iic_sub_Iic (igT 0) (igT s), add_sub_cancel]
    have dG : HasDerivAt (fun s => (∫ r in Iic 0, g r) + ∫ r in (0 : ℝ)..s, g r) (g T) T :=
      ((cg.integral_hasStrictDerivAt 0 T).hasDerivAt).const_add _
    have d := (((dΛ T).exp).mul dG).const_mul t⁻¹
    rw [e]
    refine d.congr_deriv ?_
    have c1 : Real.exp (Λ T) * g T = co T ^ n := by
      rw [hg]
      dsimp only
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [← c1]
    ring
  -- the constants
  set c₁ : ℝ := t⁻¹ * ∫ r in (-1 : ℝ)..0, co r ^ n with hc₁
  have c₁0 : 0 < c₁ := by
    refine mul_pos (inv_pos.2 t0) (intervalIntegral.intervalIntegral_pos_of_pos_on
      ((cco.pow _).intervalIntegrable _ _) (fun x _ => pow_pos (cpos x) _) (by norm_num))
  refine ⟨c₁, t⁻¹ * ((t * B * K) ^ n / a), c₁0, fun T => ⟨iT T, pos T, der T, fun hT => ?_, fun hT => ?_⟩⟩
  · change c₁ * Real.exp (0.99 * T) ≤ t⁻¹ * ∫ r in Iic T, co r ^ n * Real.exp (∫ l in r..T, lam l)
    rw [hc₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 t0.le)
    have i := iT T
    have sub : Ioc (-1 : ℝ) 0 ⊆ Iic T := fun x hx => le_trans hx.2 hT
    have s := setIntegral_mono_set i (.of_forall fun r => mul_nonneg (pow_nonneg (cpos r).le _) (Real.exp_pos _).le)
      (.of_forall fun _ hx => sub hx)
    refine le_trans ?_ s
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0), ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on (by norm_num) (((cco.pow _).mul continuous_const).intervalIntegrable _ _)
      ?_ fun r hr => ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      have e : (fun r => co r ^ n * Real.exp (∫ l in r..T, lam l)) = fun r => Real.exp (Λ T) * g r := integrand T
      rw [e]
      exact continuous_const.mul cg
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg (cpos r).le _)
      have p := lamge r T (hr.2.trans hT)
      have : r ≤ 0 := hr.2
      linarith
  · change t⁻¹ * (∫ r in Iic T, co r ^ n * Real.exp (∫ l in r..T, lam l)) ≤ _
    have e : Real.exp (2 * j * B ^ 2 * T) = Real.exp T * Real.exp (a * T) := by
      rw [← Real.exp_add, ha, hn]
      push_cast
      ring_nf
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 t0.le)
    have m := setIntegral_mono_on (iT T) ((integrableOn_exp_mul_Iic a0 T).const_mul ((t * B * K) ^ n * Real.exp T))
      measurableSet_Iic fun r (hr : r ≤ T) => bnd r T hr hT
    refine m.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_exp_mul_Iic a0]
    ring

/-- **l. 17221–17226**: the equation for `v` -/
theorem profile_ode {B θ₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) : ∃ t₀ > 0, ∀ t, 0 < t →
    t < t₀ → ∀ w, IsScalar B t w → ∀ (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (α T : ℝ),
      profile θ₀ B t w N a α T T = (fun u => α • hermSum N a u) ∧
      ∀ τ u, HasDerivAt (fun s => profile θ₀ B t w N a α T s u) (profileRate θ₀ B t w N a α T τ u) τ := by
  obtain ⟨t₀, t00, H⟩ := response_integral hB hB1 hB2 hθ
  refine ⟨t₀, t00, fun t t0 tt w hw N a α T => ⟨?_, fun τ u => ?_⟩⟩
  · unfold profile
    have e : hermSum N (fun j => (respI θ₀ B t w (2 * j) T * (α / respI θ₀ B t w (2 * j) T)) • a j)
        = fun u => α • hermSum N a u := by
      funext u
      rw [hermSum_eq, hermSum_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨c, C, -, h⟩ := H t t0 tt w hw j (Finset.mem_Icc.1 hj).1
      rw [mul_div_cancel₀ _ (h T).2.1.ne', smul_comm]
    exact e
  · set co : ℝ := corrF (t * w τ * B) with hco
    set d : ℝ := corrF (t * w τ ^ 2) with hd
    set b : ℝ := 1 - θ₀ * t ^ 30 with hb
    set q : ℕ → ℝ := fun j => α / respI θ₀ B t w (2 * j) T with hq
    set I : ℕ → ℝ := fun j => respI θ₀ B t w (2 * j) τ with hI
    have m1 : ∀ x ∈ Ioo (-1 : ℝ) 1, -1 ≤ x ∧ x ≤ 1 := fun x hx => ⟨hx.1.le, hx.2.le⟩
    have c1 := m1 co (corrF_mem _)
    have d1 := m1 d (corrF_mem _)
    have c2 : -1 ≤ co ^ 2 ∧ co ^ 2 ≤ 1 := by
      refine ⟨le_trans (by norm_num) (sq_nonneg co), ?_⟩
      have := pow_le_pow_left₀ (abs_nonneg co) (abs_le.2 c1) 2
      rwa [sq_abs, one_pow] at this
    have der : HasDerivAt (fun s => profile θ₀ B t w N a α T s u)
        (∑ j ∈ Finset.Icc 1 N, He (2 * j) u •
          (((eigenAt θ₀ B t w (2 * j) τ * I j + t⁻¹ * co ^ (2 * j)) * q j) • a j)) τ := by
      have f : (fun s => profile θ₀ B t w N a α T s u)
          = fun s => ∑ j ∈ Finset.Icc 1 N, He (2 * j) u • ((respI θ₀ B t w (2 * j) s * q j) • a j) :=
        funext fun s => rfl
      rw [f]
      refine HasDerivAt.fun_sum fun j hj => ?_
      obtain ⟨c, C, -, h⟩ := H t t0 tt w hw j (Finset.mem_Icc.1 hj).1
      exact (((h τ).2.2.1.mul_const (q j)).smul_const (a j)).const_smul (He (2 * j) u)
    refine der.congr_deriv ?_
    unfold profileRate opA inputPoly profile
    rw [← hco, ← hd, ← hb, mehler_hermSum c2.1 c2.2, mehler_hermSum d1.1 d1.2, mehler_hermSum c1.1 c1.2]
    simp only [hermSum_eq]
    rw [← Finset.sum_sub_distrib, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have pc : (co ^ 2) ^ (2 * j) = co ^ (2 * (2 * j)) := (pow_mul _ _ _).symm
    have ee : eigenAt θ₀ B t w (2 * j) τ = b * (1 - co ^ (2 * (2 * j))) - t⁻¹ * d ^ (2 * j) := rfl
    rw [ee, pc]
    simp only [hq, hI]
    module

end SGF.StartText
