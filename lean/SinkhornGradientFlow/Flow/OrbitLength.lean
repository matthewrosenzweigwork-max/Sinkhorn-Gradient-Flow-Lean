module
public import SinkhornGradientFlow.Independent.EndSetup
import SinkhornGradientFlow.Independent.FastSpeed
import SinkhornGradientFlow.Flow.PathResidual

/-! # The length of the orbits, l. 18525–18530 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText

theorem lintegral_le_of_exp_decay {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ τ, f τ ≤ C * Real.exp (-0.98 * |τ|)) :
    ∫⁻ τ, ENNReal.ofReal (f τ) ≤ ENNReal.ofReal (C * 3 * Real.pi) := by
  have h1 : ∀ τ, f τ ≤ C * 3 * (1 + τ ^ 2)⁻¹ := fun τ => by
    refine (h τ).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 0.98 * |τ| by positivity)
    have h3 : 1 + τ ^ 2 ≤ 3 * Real.exp (0.98 * |τ|) := by nlinarith [abs_nonneg τ, sq_abs τ]
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  calc _ ≤ ∫⁻ τ, ENNReal.ofReal (C * 3 * (1 + τ ^ 2)⁻¹) := lintegral_mono fun τ => ENNReal.ofReal_le_ofReal (h1 τ)
    _ = ENNReal.ofReal (∫ τ, C * 3 * (1 + τ ^ 2)⁻¹) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul _) (ae_of_all _ fun τ => by positivity)).symm
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

variable {J e e' : ℕ} [NeZero J]

/-- a weighted mean of squares of numbers below `r` -/
theorem sqrt_weighted_le {n : ℕ} {a f : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (h1 : ∑ i, a i = 1) {r : ℝ} (hr : 0 ≤ r) (h0 : ∀ i, 0 ≤ f i) (hf : ∀ i, f i ≤ r) :
    √(∑ i, a i * f i ^ 2) ≤ r := by
  refine Real.sqrt_le_left hr |>.2 ?_
  calc ∑ i, a i * f i ^ 2 ≤ ∑ i, a i * r ^ 2 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 i) (hf i) 2) (ha i)
    _ = r ^ 2 := by rw [← Finset.sum_mul, h1, one_mul]

/-- **l. 18525–18530** (announced in l. 15310): the total length of the curves is bounded uniformly in `t` -/
theorem orbit_length (D : Setup J e e') (K : ℝ) : ∃ Kl : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∀ Z Z', D.OrbitPair K t ε Z Z' →
      ∑ i, ∫⁻ τ, ENNReal.ofReal ‖deriv (fun s => Z s i) τ‖ ≤ ENNReal.ofReal Kl := by
  obtain ⟨Kf, H⟩ := field_speed D (D.size K)
  set K' := max K 1
  have hK' : 0 ≤ K' := zero_le_one.trans (le_max_right _ _)
  have ha := D.pair.code.pos
  set C : Fin D.S.n → ℝ := fun i => (√(D.S.a i))⁻¹ * (|Kf| * K')
  have hC : ∀ i, 0 ≤ C i := fun i => by positivity
  refine ⟨∑ i, C i * 3 * Real.pi, ?_⟩
  filter_upwards [H] with t H ε hε Z Z' hO
  obtain ⟨q, hq, hd⟩ := hO.orbit₁
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hC i; positivity]
  refine Finset.sum_le_sum fun i _ => lintegral_le_of_exp_decay (hC i) fun τ => ?_
  have h1 := H ε hε (Z τ) (q τ) (fun i => ((hO.bounds τ).1 i).1) (hO.centered₁ τ) (hq τ)
  have h2 : min (√(∑ i, D.S.a i * ‖Z τ i‖ ^ 2)) (√(∑ i, D.S.a i * ‖Z τ i - D.S.x i‖ ^ 2)) ≤ K' * Real.exp (-0.98 * |τ|) := by
    rcases le_total τ 0 with hτ | hτ
    · refine (min_le_left _ _).trans (sqrt_weighted_le (fun i => (ha i).le) D.pair.code.sum_one (by positivity) (fun _ => norm_nonneg _) fun i => ?_)
      rw [abs_of_nonpos hτ, show -0.98 * -τ = 0.98 * τ by ring]
      exact ((hO.bounds τ).1 i).2 hτ
    · refine (min_le_right _ _).trans (sqrt_weighted_le (fun i => (ha i).le) D.pair.code.sum_one (by positivity) (fun _ => norm_nonneg _) fun i => ?_)
      rw [abs_of_nonneg hτ]
      refine ((hO.ends₁ τ hτ i).2.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.exp_pos _).le)).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hK'
  have h3 : √(∑ i, D.S.a i * ‖ε.1 • velocity ε (q τ) (D.p₁ t) (Z τ i)‖ ^ 2) ≤ |Kf| * K' * Real.exp (-0.98 * |τ|) := by
    refine h1.trans ((mul_le_mul (le_abs_self Kf) h2 (by positivity) (abs_nonneg _)).trans_eq (by ring))
  rw [(hd τ i).deriv]
  have h4 : √(D.S.a i) * ‖ε.1 • velocity ε (q τ) (D.p₁ t) (Z τ i)‖ ≤ √(∑ i, D.S.a i * ‖ε.1 • velocity ε (q τ) (D.p₁ t) (Z τ i)‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (ha i).le]
    exact Finset.single_le_sum (f := fun i => D.S.a i * ‖ε.1 • velocity ε (q τ) (D.p₁ t) (Z τ i)‖ ^ 2) (fun i _ => mul_nonneg (ha i).le (sq_nonneg _)) (Finset.mem_univ i)
  have hs : 0 < √(D.S.a i) := Real.sqrt_pos.2 (ha i)
  calc _ = (√(D.S.a i))⁻¹ * (√(D.S.a i) * ‖ε.1 • velocity ε (q τ) (D.p₁ t) (Z τ i)‖) := by rw [inv_mul_cancel_left₀ hs.ne']
    _ ≤ (√(D.S.a i))⁻¹ * (|Kf| * K' * Real.exp (-0.98 * |τ|)) := mul_le_mul_of_nonneg_left (h4.trans h3) (by positivity)
    _ = _ := by ring

end SGF.EndText
