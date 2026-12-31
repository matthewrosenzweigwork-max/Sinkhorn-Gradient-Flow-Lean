module

public import SinkhornGradientFlow.Independent.Jets
public import SinkhornGradientFlow.Independent.FormalSinkhorn
public import SinkhornGradientFlow.Independent.ExpansionIdent
import SinkhornGradientFlow.Independent.ExpansionCoeff
import SinkhornGradientFlow.Independent.LogIntegralJet

/-!
# The expansion of `∫ log S dν`

Manuscript lines 15715–15720. `S(y) = ∫ exp(b x·y - w_b(x)) dμ(x)`, where the potential `w_b` is smooth in `b`,
with bounded derivatives, for `x` in a ball; `ν` has all exponential moments, and its support is unbounded, so the
remainder of the expansion of `log S(y)` is bounded by a polynomial in `|y|`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Asymptotics SGF
open scoped ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF

open SGF.Fml SGF.Jet SGF.Ident SGF.LogJet

variable {ι : Type} [Fintype ι]

private lemma abs_exp_sub_le {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  have key : ∀ u v : ℝ, v ≤ u → u ≤ M → |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
    intro u v h hu
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    have e : Real.exp v = Real.exp u * Real.exp (v - u) := by rw [← Real.exp_add]; congr 1; ring
    have h1 : 1 - Real.exp (v - u) ≤ u - v := by linarith [Real.add_one_le_exp (v - u)]
    calc Real.exp u - Real.exp v = Real.exp u * (1 - Real.exp (v - u)) := by rw [e]; ring
      _ ≤ Real.exp u * (u - v) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp M * (u - v) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hu) (sub_nonneg.2 h)
  rcases le_total v u with h | h
  · exact key u v h hu
  · rw [abs_sub_comm, abs_sub_comm u]
    exact key v u h hv

private lemma abs_iteratedDeriv_mul_const_le (k b : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    |iteratedDeriv i (fun b => b * k) b| ≤ |k| := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have e : deriv (fun b : ℝ => b * k) = fun _ => k := by
    funext x
    rw [deriv_mul_const_field, deriv_id'', one_mul]
  rw [iteratedDeriv_succ', e, iteratedDeriv_const]
  split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

/-- the remainder of the expansion through a bound for the fiftieth derivative -/
private lemma abs_sub_tv_le {h : ℝ → ℝ} {β M : ℝ} {F : PowerSeries ℝ} (β0 : 0 < β)
    (hs : ContDiffOn ℝ ∞ h (Ioo (-β) β)) (coeffs : ∀ n < 50, PowerSeries.coeff n F = iteratedDeriv n h 0 / n !)
    (bnd : ∀ z ∈ Ioo (-β) β, |iteratedDeriv 50 h z| ≤ M) :
    ∀ b ∈ Ioo 0 (β / 2), |h b - tv F b| ≤ M * b ^ 50 := by
  intro b hb
  have I : IsOpen (Ioo (-β) β) := isOpen_Ioo
  have β2 : 0 < β / 2 := by positivity
  have sub : Icc (0 : ℝ) (β / 2) ⊆ Ioo (-β) β := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have le : ∀ n : ℕ, ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := fun n => WithTop.coe_le_coe.2 le_top
  have dW : ∀ n, ∀ z ∈ Icc (0 : ℝ) (β / 2), iteratedDerivWithin n h (Icc 0 (β / 2)) z = iteratedDeriv n h z := by
    intro n z hz
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc β2)
      ((hs.contDiffAt (I.mem_nhds (sub hz))).of_le (le n)) hz
  have m : b ∈ Icc (0 : ℝ) (β / 2) := ⟨hb.1.le, hb.2.le⟩
  have key : ∀ k : ℕ, k + 1 = 50 → |h b - taylorWithinEval h k (Icc 0 (β / 2)) 0 b| ≤ M * b ^ (k + 1) := by
    intro k hk
    have T := taylor_mean_remainder_bound (f := h) (a := 0) (b := β / 2) (n := k) (x := b) (C := M)
      ((hs.mono sub).of_le (le (k + 1))) m (fun z hz => by
        rw [dW (k + 1) z hz, Real.norm_eq_abs, hk]
        exact bnd z (sub hz))
    rw [Real.norm_eq_abs, sub_zero] at T
    refine T.trans (div_le_self ?_ ?_)
    · exact mul_nonneg ((abs_nonneg _).trans (bnd 0 (sub (left_mem_Icc.2 β2.le)))) (pow_nonneg hb.1.le _)
    · exact_mod_cast Nat.factorial_pos k
  have e : ∀ k : ℕ, k + 1 = 50 → taylorWithinEval h k (Icc 0 (β / 2)) 0 b = tv F b := by
    intro k hk
    rw [taylor_within_apply, tv_eq_sum, hk]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [dW n 0 (left_mem_Icc.2 β2.le), coeffs n (Finset.mem_range.1 hn), sub_zero, smul_eq_mul]
    ring
  have h49 := key 49 rfl
  rwa [e 49 rfl] at h49

/-- the integral of `log S` has the formal expansion, once `S` has it at every point -/
theorem jet_integral_log {μ ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {β R K5 : ℝ} {w : ℝ → EuclideanSpace ℝ ι → ℝ} {W G : PowerSeries (MvPolynomial ι ℝ)} {N : ℕ → ℝ}
    (hR : 0 ≤ R) (inB : ∀ᵐ x ∂μ, x ∈ ball (0 : EuclideanSpace ℝ ι) R) (β0 : 0 < β)
    (wsm : ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) R, ContDiffOn ℝ ∞ (fun b => w b x) (Ioo (-β) β))
    (N0 : ∀ i, 0 ≤ N i)
    (wd : ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) R, ∀ b ∈ Ioo (-β) β, ∀ i, |iteratedDeriv i (fun b => w b x) b| ≤ N i)
    (K50 : 0 ≤ K5)
    (wrem : ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) R, ∀ b ∈ Ioo 0 β,
      |w b x - tv (PowerSeries.map (ev x) W) b| ≤ K5 * b ^ 50)
    (wmeas : ∀ b ∈ Ioo (-β) β, AEStronglyMeasurable (w b) μ)
    (φm : ∀ (y : EuclideanSpace ℝ ι) n, ∀ b ∈ Ioo (-β) β, AEStronglyMeasurable
      (fun x => iteratedDeriv n (fun b => Real.exp (b * ⟪x, y⟫ - w b x)) b) μ)
    (ccS : PowerSeries.constantCoeff G = 1)
    (jT : ∀ y, Jet (fun b => ∫ x, Real.exp (b * ⟪x, y⟫ - tv (PowerSeries.map (ev x) W) b) ∂μ)
      (PowerSeries.map (ev y) G))
    (momν : ExpMom ν) :
    Jet (fun b => ∫ y, Real.log (∫ x, Real.exp (b * ⟪x, y⟫ - w b x) ∂μ) ∂ν)
      (Eser (rawMoment ν) (logS G)) := by
  have I : IsOpen (Ioo (-β) β) := isOpen_Ioo
  have res : μ.restrict (ball (0 : EuclideanSpace ℝ ι) R) = μ := Measure.restrict_eq_self_of_ae_mem inB
  have pos : ∀ b ∈ Ioo 0 β, b ∈ Ioo (-β) β := fun b hb => ⟨by linarith [hb.1], hb.2⟩
  set K0 : ℝ := N 0 with hK0
  have w0 : ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) R, ∀ b ∈ Ioo (-β) β, |w b x| ≤ K0 := by
    intro x hx b hb
    have h := wd x hx b hb 0
    rwa [iteratedDeriv_zero] at h
  set φ1 : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → ℝ := fun y b x => b * ⟪x, y⟫ - w b x with hφ1
  set S1 : EuclideanSpace ℝ ι → ℝ → ℝ := fun y b => ∫ x, Real.exp (φ1 y b x) ∂μ with hS1
  set c : ℕ → ℝ := fun n => R + ∑ i ∈ Finset.range (n + 1), N i + 1 with hc
  have c1 : ∀ n, 1 ≤ c n := by
    intro n
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), N i := Finset.sum_nonneg fun i _ => N0 i
    change 1 ≤ R + _ + 1
    linarith
  have c0 : ∀ n, 0 ≤ c n := fun n => zero_le_one.trans (c1 n)
  have ipb : ∀ (y x : EuclideanSpace ℝ ι), x ∈ ball (0 : EuclideanSpace ℝ ι) R → |⟪x, y⟫| ≤ R * ‖y‖ := by
    intro y x hx
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hx).le (norm_nonneg _))
  have φsm : ∀ y, ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) R,
      ContDiffOn ℝ ∞ (fun b => φ1 y b x) (Ioo (-β) β) :=
    fun y x hx => (contDiffOn_id.mul contDiffOn_const).sub (wsm x hx)
  have φK : ∀ y, ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) R, ∀ b ∈ Ioo (-β) β,
      |φ1 y b x| ≤ β * (R * ‖y‖) + K0 := by
    intro y x hx b hb
    refine (abs_sub _ _).trans (add_le_add ?_ (w0 x hx b hb))
    rw [abs_mul]
    exact mul_le_mul (abs_lt.2 ⟨hb.1, hb.2⟩).le (ipb y x hx) (abs_nonneg _) β0.le
  have φD : ∀ y n, ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) R, ∀ b ∈ Ioo (-β) β, ∀ i, 1 ≤ i → i ≤ n →
      |iteratedDeriv i (fun b => φ1 y b x) b| ≤ (c n * (1 + ‖y‖)) ^ i := by
    intro y n x hx b hb i i1 i2
    have le : ((i : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    have f1 : ContDiffAt ℝ i (fun b : ℝ => b * ⟪x, y⟫) b := (contDiff_id.mul contDiff_const).contDiffAt
    have f2 : ContDiffAt ℝ i (fun b => w b x) b := ((wsm x hx).contDiffAt (I.mem_nhds hb)).of_le le
    have e : (fun b => φ1 y b x) = (fun b : ℝ => b * ⟪x, y⟫) - fun b => w b x := rfl
    rw [e, iteratedDeriv_sub f1 f2]
    have h1 := (abs_iteratedDeriv_mul_const_le ⟪x, y⟫ b i1).trans (ipb y x hx)
    have h2 := wd x hx b hb i
    have h3 : N i ≤ ∑ i ∈ Finset.range (n + 1), N i :=
      Finset.single_le_sum (f := N) (fun i _ => N0 i)
        (Finset.mem_range.2 (by omega))
    have D1 : 1 ≤ c n * (1 + ‖y‖) :=
      one_le_mul_of_one_le_of_one_le (c1 n) (le_add_of_nonneg_right (norm_nonneg _))
    refine le_trans ?_ (le_self_pow₀ D1 (by omega))
    refine (abs_sub _ _).trans ((add_le_add h1 (h2.trans h3)).trans ?_)
    have h4 : 0 ≤ ∑ i ∈ Finset.range (n + 1), N i := Finset.sum_nonneg fun i _ => N0 i
    change _ ≤ (R + ∑ i ∈ Finset.range (n + 1), N i + 1) * (1 + ‖y‖)
    nlinarith [norm_nonneg y]
  have LJ := fun y => log_integral_exp (μ := μ) (β := β) (K := β * (R * ‖y‖) + K0) (ψ := φ1 y)
    (inB.mono fun x hx => φsm y x hx) (φm y) (inB.mono fun x hx => φK y x hx)
    (fun n => ⟨c n * (1 + ‖y‖), inB.mono fun x hx => φD y n x hx⟩)
  -- the jet of `S` at a fixed `y`
  have φint : ∀ y, ∀ b ∈ Ioo (-β) β, Integrable (fun x => Real.exp (φ1 y b x)) μ := by
    intro y b hb
    refine (integrable_const (Real.exp (β * (R * ‖y‖) + K0))).mono' ?_ ?_
    · exact Real.continuous_exp.comp_aestronglyMeasurable
        (((by fun_prop : Continuous fun x : EuclideanSpace ℝ ι => b * ⟪x, y⟫).aestronglyMeasurable).sub
          (wmeas b hb))
    · filter_upwards [inB] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (φK y x hx b hb))
  have jS : ∀ y, Jet (S1 y) (PowerSeries.map (ev y) G) := by
    intro y
    have j := jT y
    set T : ℝ → ℝ := fun b => ∫ x, Real.exp (b * ⟪x, y⟫ - tv (PowerSeries.map (ev x) W) b) ∂μ with hT
    have T' : ∀ b, T b = ∫ x, Real.exp (b * ⟪x, y⟫ - tv (PowerSeries.map (ev x) W) b) ∂μ := fun _ => rfl
    have close : (fun b => S1 y b - T b) =O[𝓝[>] (0 : ℝ)] fun b => b ^ 50 := by
      set M := β * (R * ‖y‖) + K0 + K5 * β ^ 50 with hM
      refine IsBigO.of_bound (Real.exp M * K5) ?_
      filter_upwards [Ioo_mem_nhdsGT β0] with b hb
      have hb' := pos b hb
      have bnd : ∀ᵐ x ∂μ, ‖Real.exp (φ1 y b x) - Real.exp (b * ⟪x, y⟫ - tv (PowerSeries.map (ev x) W) b)‖
          ≤ Real.exp M * (K5 * b ^ 50) := by
        filter_upwards [inB] with x hx
        have r := wrem x hx b hb
        have p := φK y x hx b hb'
        have bp : K5 * b ^ 50 ≤ K5 * β ^ 50 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.1.le hb.2.le _) K50
        have u : φ1 y b x ≤ M := by
          have := (le_abs_self _).trans p
          have : 0 ≤ K5 * β ^ 50 := mul_nonneg K50 (pow_nonneg β0.le _)
          rw [hM]; linarith
        have e : (b * ⟪x, y⟫ - tv (PowerSeries.map (ev x) W) b) - φ1 y b x
            = w b x - tv (PowerSeries.map (ev x) W) b := by
          change (b * ⟪x, y⟫ - tv (PowerSeries.map (ev x) W) b) - (b * ⟪x, y⟫ - w b x) = _
          ring
        have v : b * ⟪x, y⟫ - tv (PowerSeries.map (ev x) W) b ≤ M := by
          have h1 := (le_abs_self _).trans p
          have h2 := (le_abs_self _).trans r
          rw [hM]; linarith
        rw [Real.norm_eq_abs]
        refine (abs_exp_sub_le u v).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        rw [abs_sub_comm, e]
        exact r
      have i2 : Integrable (fun x => Real.exp (b * ⟪x, y⟫ - tv (PowerSeries.map (ev x) W) b)) μ := by
        have m : AEStronglyMeasurable (fun x => tv (PowerSeries.map (ev x) W) b) μ := by
          have : (fun x => tv (PowerSeries.map (ev x) W) b)
              = fun x => ∑ n ∈ Finset.range 50, ev x (PowerSeries.coeff n W) * b ^ n := by
            funext x
            rw [tv_eq_sum]
            simp only [PowerSeries.coeff_map]
          rw [this]
          exact (continuous_finsetSum _ fun n _ => (ev_cont _).mul continuous_const).aestronglyMeasurable
        refine (integrable_const (Real.exp M)).mono' (Real.continuous_exp.comp_aestronglyMeasurable
          (((by fun_prop : Continuous fun x : EuclideanSpace ℝ ι => b * ⟪x, y⟫).aestronglyMeasurable).sub m)) ?_
        filter_upwards [inB] with x hx
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.2 ?_
        have h1 := (le_abs_self _).trans (φK y x hx b hb')
        have h2 := (le_abs_self _).trans (wrem x hx b hb)
        have h3 : K5 * b ^ 50 ≤ K5 * β ^ 50 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.1.le hb.2.le _) K50
        have h4 : (b * ⟪x, y⟫ - tv (PowerSeries.map (ev x) W) b) = φ1 y b x + (w b x - tv (PowerSeries.map (ev x) W) b) := by
          change _ = (b * ⟪x, y⟫ - w b x) + (w b x - tv (PowerSeries.map (ev x) W) b)
          ring
        rw [h4, hM]; linarith
      rw [T' b, hS1]
      dsimp only
      rw [← integral_sub (φint y b hb') i2, Real.norm_eq_abs (b ^ 50), abs_of_nonneg (pow_nonneg hb.1.le _)]
      refine (norm_integral_le_of_norm_le_const bnd).trans_eq ?_
      rw [probReal_univ, mul_one, mul_assoc]
    refine (close.add j).congr_left fun b => ?_
    change (S1 y b - T b) + (T b - _) = S1 y b - _
    ring
  -- the jet of `log S`, with a remainder which grows polynomially in `y`
  have jlog : ∀ y, Jet (fun b => Real.log (S1 y b)) (PowerSeries.map (ev y) (logS G)) := by
    intro y
    have h := (jS y).log (by rw [cc_map _ ccS, map_one])
    rwa [← map_logS _ ccS] at h
  have coeffs : ∀ y, ∀ n < 50, PowerSeries.coeff n (PowerSeries.map (ev y) (logS G))
      = iteratedDeriv n (fun b => Real.log (S1 y b)) 0 / n ! := by
    intro y n hn
    have h := Jet.unique (jlog y) (jet_taylor β0 (LJ y).1) n hn
    rwa [PowerSeries.coeff_mk] at h
  have D : ∀ n, 1 ≤ n → ∃ C, 0 ≤ C ∧ ∀ y, ∀ z ∈ Ioo (-β) β,
      |iteratedDeriv n (fun b => Real.log (S1 y b)) z| ≤ C * (1 + ‖y‖) ^ n := by
    intro n hn
    refine ⟨(n ! : ℝ) * logC n * ((n ! : ℝ) * c n) ^ n,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (logC_nonneg _))
        (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (c0 _)) _), fun y z hz => ?_⟩
    have D0 : 0 ≤ c n * (1 + ‖y‖) := mul_nonneg (c0 _) (by positivity)
    refine ((LJ y).2 n hn _ D0 (inB.mono fun x hx => φD y n x hx) z hz).trans_eq ?_
    rw [← mul_assoc ((n ! : ℝ)) (c n), mul_pow ((n ! : ℝ) * c n)]
    ring
  obtain ⟨C50, C0, hC50⟩ := D 50 (by norm_num)
  have β2 : 0 < β / 2 := by positivity
  have lrem : ∀ y, ∀ b ∈ Ioo 0 (β / 2),
      |Real.log (S1 y b) - tv (PowerSeries.map (ev y) (logS G)) b| ≤ C50 * (1 + ‖y‖) ^ 50 * b ^ 50 :=
    fun y b hb => abs_sub_tv_le β0 (LJ y).1 (coeffs y) (hC50 y) b hb
  have pow_le : ∀ (y : EuclideanSpace ℝ ι), 1 + ‖y‖ ≤ Real.exp ‖y‖ := fun y => by
    rw [add_comm]; exact Real.add_one_le_exp _
  have lbound : ∀ y, ∀ b ∈ Ioo (-β) β, |Real.log (S1 y b)| ≤ β * (R * ‖y‖) + K0 := by
    intro y b hb
    have S0' : 0 < S1 y b := integral_exp_pos (φint y b hb)
    have up : S1 y b ≤ Real.exp (β * (R * ‖y‖) + K0) := by
      refine (integral_mono_ae (φint y b hb) (integrable_const (Real.exp (β * (R * ‖y‖) + K0))) ?_).trans_eq
        (by simp)
      filter_upwards [inB] with x hx
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (φK y x hx b hb))
    have lo : Real.exp (-(β * (R * ‖y‖) + K0)) ≤ S1 y b := by
      refine le_trans (le_of_eq (by simp)) (integral_mono_ae (integrable_const
        (Real.exp (-(β * (R * ‖y‖) + K0)))) (φint y b hb) ?_)
      filter_upwards [inB] with x hx
      exact Real.exp_le_exp.2 ((neg_le_neg (φK y x hx b hb)).trans (neg_abs_le _))
    rw [abs_le]
    exact ⟨(Real.le_log_iff_exp_le S0').2 lo, (Real.log_le_iff_le_exp S0').2 up⟩
  have lcont : ∀ b ∈ Ioo (-β) β, Continuous fun y => Real.log (S1 y b) := by
    intro b hb
    have c : Continuous fun y => S1 y b := by
      refine continuous_iff_continuousAt.2 fun y0 => ?_
      refine continuousAt_of_dominated
        (bound := fun _ => Real.exp (β * (R * (‖y0‖ + 1)) + K0))
        (Eventually.of_forall fun y => (φint y b hb).aestronglyMeasurable) ?_ (integrable_const _) ?_
      · filter_upwards [ball_mem_nhds y0 one_pos] with y hy
        filter_upwards [inB] with x hx
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ((φK y x hx b hb).trans ?_))
        have : ‖y‖ ≤ ‖y0‖ + 1 := by
          rw [mem_ball, dist_eq_norm] at hy
          linarith [norm_le_norm_add_norm_sub' y y0]
        have : 0 ≤ R := hR
        have := β0.le
        gcongr
      · refine Eventually.of_forall fun x => ?_
        have : Continuous fun y : EuclideanSpace ℝ ι => Real.exp (b * ⟪x, y⟫ - w b x) := by fun_prop
        exact this.continuousAt
    exact c.log fun y => (integral_exp_pos (φint y b hb)).ne'
  change Jet (fun b => ∫ y, Real.log (S1 y b) ∂ν) (Eser (rawMoment ν) (logS G))
  refine jet_integral (F := fun y => PowerSeries.map (ev y) (logS G)) (B := fun y => C50 * (1 + ‖y‖) ^ 50)
    (β := β / 2) β2 (fun b hb => ?_) (fun n _ => ?_) (fun n _ => ?_) ?_ (fun b hb => ?_)
  · have hb' : b ∈ Ioo (-β) β := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    refine (((momν 1).const_mul (β * R)).add (integrable_const K0)).mono'
      (lcont b hb').aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, pow_one]
    refine (lbound y b hb').trans ?_
    have h1 : ‖y‖ ≤ Real.exp ‖y‖ := (le_add_of_nonneg_left zero_le_one).trans (pow_le y)
    have h2 : 0 ≤ β * R := mul_nonneg β0.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  · simp only [PowerSeries.coeff_map]
    exact int_ev momν _
  · simp only [PowerSeries.coeff_map]
    rw [coeff_Eser, Em_eq momν]
  · refine ((momν 50).const_mul C50).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg C0 (by positivity))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (pow_le y) _) C0
  · exact Eventually.of_forall fun y => lrem y b hb

end SGF
