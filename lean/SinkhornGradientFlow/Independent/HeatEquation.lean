module
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.Interval.ExpIntegral
import SinkhornGradientFlow.Stationary.LineWeight
import SinkhornGradientFlow.Interval.SiteFactors

/-! # Row N237 (manuscript, Appendix A, (sc:PDE), l. 10908–10922)

The equation for `b_τ` and the linear equation for `z_τ`. The heat transforms of the two factors are integrals
`∫ (y-x)^n g_τ(x-y) e^{y²/2} dσ(y)` against measures with all exponential moments -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

/-- `∫ (y-x)^n g_τ(x-y) e^{y²/2} σ(dy)` -/
def heatMom (σ : Measure ℝ) (n : ℕ) (τ x : ℝ) : ℝ :=
  ∫ y, (y - x) ^ n * (heatKernel τ (x - y) * Real.exp (y ^ 2 / 2)) ∂σ

/-- the first three space derivatives of the heat transform `heatMom σ 0` -/
def heatD1 (σ : Measure ℝ) (τ x : ℝ) : ℝ := heatMom σ 1 τ x / τ

def heatD2 (σ : Measure ℝ) (τ x : ℝ) : ℝ := heatMom σ 2 τ x / τ ^ 2 - heatMom σ 0 τ x / τ

def heatD3 (σ : Measure ℝ) (τ x : ℝ) : ℝ := heatMom σ 3 τ x / τ ^ 3 - 3 * heatMom σ 1 τ x / τ ^ 2

namespace AllExp
variable {σ : Measure ℝ} (hσ : AllExp σ)
include hσ

theorem integrable_exp_abs (K : ℝ) : Integrable (fun y => Real.exp (K * |y|)) σ := by
  refine ((hσ K).add (hσ (-K))).mono' (by fun_prop) (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [e, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- one integrable bound for `τ₀ ≤ τ ≤ 1` and `|x| ≤ R` -/
theorem heat_dom (n : ℕ) {τ₀ R : ℝ} (h0 : 0 < τ₀) (hR : 0 ≤ R) : ∃ G : ℝ → ℝ, Integrable G σ ∧
    ∀ τ ∈ Icc τ₀ 1, ∀ x, |x| ≤ R → ∀ y, ‖(y - x) ^ n * (heatKernel τ (x - y) * Real.exp (y ^ 2 / 2))‖ ≤ G y := by
  refine ⟨fun y => (√(2 * Real.pi * τ₀))⁻¹ * n.factorial * Real.exp R * Real.exp ((1 + R / τ₀) * |y|),
    (hσ.integrable_exp_abs _).const_mul _, fun τ hτ x hx y => ?_⟩
  have τ0 : 0 < τ := h0.trans_le hτ.1
  have p1 : |y - x| ^ n ≤ n.factorial * (Real.exp R * Real.exp |y|) := by
    have k : |y - x| ≤ |y| + R := (abs_sub _ _).trans (add_le_add le_rfl hx)
    have e := Real.pow_div_factorial_le_exp (|y| + R) (by positivity) n
    rw [div_le_iff₀ (by positivity), add_comm |y|, Real.exp_add] at e
    rw [add_comm |y|] at k
    exact (pow_le_pow_left₀ (abs_nonneg _) k n).trans (e.trans_eq (mul_comm _ _))
  have p2 : Real.exp (-(x - y) ^ 2 / (2 * τ)) * Real.exp (y ^ 2 / 2) ≤ Real.exp (R / τ₀ * |y|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have a : -(x - y) ^ 2 / (2 * τ) + y ^ 2 / 2 ≤ x * y / τ := by
      have : x * y / τ - (-(x - y) ^ 2 / (2 * τ) + y ^ 2 / 2) = (x ^ 2 + y ^ 2 * (1 - τ)) / (2 * τ) := by
        field_simp; ring
      have : 0 ≤ (x ^ 2 + y ^ 2 * (1 - τ)) / (2 * τ) := by
        have := mul_nonneg (sq_nonneg y) (sub_nonneg.2 hτ.2)
        positivity
      linarith
    have b : x * y ≤ R * |y| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    refine a.trans ?_
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right b τ0.le).trans (div_le_div_of_nonneg_left (by positivity) h0 hτ.1)
  have p3 : (√(2 * Real.pi * τ))⁻¹ ≤ (√(2 * Real.pi * τ₀))⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hτ.1 (by positivity)))
  have k0 : 0 ≤ heatKernel τ (x - y) := by unfold heatKernel; positivity
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg k0 (Real.exp_pos _).le), heatKernel, mul_assoc]
  calc _ ≤ n.factorial * (Real.exp R * Real.exp |y|) * ((√(2 * Real.pi * τ₀))⁻¹ * Real.exp (R / τ₀ * |y|)) :=
        mul_le_mul p1 (mul_le_mul p3 p2 (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by simp only; rw [add_mul, one_mul, Real.exp_add]; ring

omit hσ in
theorem heat_meas (n : ℕ) (τ x : ℝ) :
    AEStronglyMeasurable (fun y => (y - x) ^ n * (heatKernel τ (x - y) * Real.exp (y ^ 2 / 2))) σ := by
  unfold heatKernel; fun_prop

theorem integrable_heat (n : ℕ) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    Integrable (fun y => (y - x) ^ n * (heatKernel τ (x - y) * Real.exp (y ^ 2 / 2))) σ := by
  obtain ⟨G, iG, hG⟩ := hσ.heat_dom n hτ.1 (abs_nonneg x)
  exact iG.mono' (heat_meas n τ x) (.of_forall fun y => hG τ ⟨le_rfl, hτ.2⟩ x le_rfl y)

theorem heatMom_pos [NeZero σ] {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) : 0 < heatMom σ 0 τ x := by
  have := hτ.1
  have p (y : ℝ) : 0 < (y - x) ^ 0 * (heatKernel τ (x - y) * Real.exp (y ^ 2 / 2)) := by
    unfold heatKernel; positivity
  rw [heatMom, integral_pos_iff_support_of_nonneg (fun y => (p y).le) (hσ.integrable_heat 0 hτ x),
    show Function.support _ = univ from eq_univ_of_forall fun y => (p y).ne']
  exact Measure.measure_univ_pos.2 (NeZero.ne σ)

theorem hasDerivAt_heatMom (n : ℕ) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (heatMom σ n τ) (-n * heatMom σ (n - 1) τ x + heatMom σ (n + 1) τ x / τ) x := by
  have R0 : 0 ≤ |x| + 1 := by positivity
  obtain ⟨G1, i1, h1⟩ := hσ.heat_dom (n - 1) hτ.1 R0
  obtain ⟨G2, i2, h2⟩ := hσ.heat_dom (n + 1) hτ.1 R0
  set k : ℝ → ℝ → ℝ := fun x y => heatKernel τ (x - y) * Real.exp (y ^ 2 / 2) with hk
  have d (y x' : ℝ) : HasDerivAt (fun x => (y - x) ^ n * k x y)
      (-n * ((y - x') ^ (n - 1) * k x' y) + (y - x') ^ (n + 1) * k x' y / τ) x' := by
    have a := ((hasDerivAt_id x').const_sub y).fun_pow n
    have b : HasDerivAt (fun x => k x y) ((y - x') / τ * k x' y) x' := by
      have c := (((((hasDerivAt_id x').sub_const y).fun_pow 2).fun_neg.div_const (2 * τ)).exp.const_mul
        (√(2 * Real.pi * τ))⁻¹).mul_const (Real.exp (y ^ 2 / 2))
      refine c.congr_deriv ?_
      have := hτ.1.ne'
      simp only [hk, heatKernel, id]; push_cast; field_simp; ring
    refine (a.fun_mul b).congr_deriv ?_
    simp only [id]; ring
  have main := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ)
    (F := fun x y => (y - x) ^ n * k x y)
    (F' := fun x y => -n * ((y - x) ^ (n - 1) * k x y) + (y - x) ^ (n + 1) * k x y / τ)
    (x₀ := x) (bound := fun y => n * G1 y + G2 y / τ) (Metric.ball_mem_nhds x one_pos)
    (.of_forall fun x' => heat_meas n τ x') (hσ.integrable_heat n hτ x)
    (((heat_meas (n - 1) τ x).const_mul _).add (by
      simp only [div_eq_mul_inv]; exact (heat_meas (n + 1) τ x).mul_const _))
    (.of_forall fun y x' hx' => by
      have hx : |x'| ≤ |x| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hx'
        linarith [abs_sub_abs_le_abs_sub x' x]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_neg, Real.norm_natCast]
        exact mul_le_mul_of_nonneg_left (h1 τ ⟨le_rfl, hτ.2⟩ x' hx y) (Nat.cast_nonneg _)
      · rw [norm_div, Real.norm_of_nonneg hτ.1.le]
        exact div_le_div_of_nonneg_right (h2 τ ⟨le_rfl, hτ.2⟩ x' hx y) hτ.1.le)
    ((i1.const_mul _).add (i2.div_const _)) (.of_forall fun y x' _ => d y x')
  refine main.2.congr_deriv ?_
  rw [integral_add ((hσ.integrable_heat (n - 1) hτ x).const_mul _) ((hσ.integrable_heat (n + 1) hτ x).div_const _),
    integral_const_mul, integral_div]
  rfl

theorem hasDerivAt_heatMom_time (n : ℕ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun τ => heatMom σ n τ x) ((heatMom σ (n + 2) τ x / τ ^ 2 - heatMom σ n τ x / τ) / 2) τ := by
  have h0 : 0 < τ / 2 := half_pos hτ.1
  obtain ⟨G1, i1, h1⟩ := hσ.heat_dom n h0 (abs_nonneg x)
  obtain ⟨G2, i2, h2⟩ := hσ.heat_dom (n + 2) h0 (abs_nonneg x)
  set k : ℝ → ℝ → ℝ := fun τ y => heatKernel τ (x - y) * Real.exp (y ^ 2 / 2) with hk
  have d (y t : ℝ) (ht : 0 < t) : HasDerivAt (fun τ => (y - x) ^ n * k τ y)
      (((y - x) ^ (n + 2) * k t y / t ^ 2 - (y - x) ^ n * k t y / t) / 2) t := by
    have q : 0 < 2 * Real.pi * t := by positivity
    have c : HasDerivAt (fun τ => (√(2 * Real.pi * τ))⁻¹) (-(√(2 * Real.pi * t))⁻¹ / (2 * t)) t := by
      have s := ((hasDerivAt_id t).const_mul (2 * Real.pi)).sqrt q.ne'
      have r := s.fun_inv (Real.sqrt_pos.2 q).ne'
      refine r.congr_deriv ?_
      have e : √(2 * Real.pi * t) ^ 2 = 2 * Real.pi * t := Real.sq_sqrt q.le
      simp only [id, mul_one]
      rw [e]
      have := (Real.sqrt_pos.2 q).ne'
      field_simp
    have e : HasDerivAt (fun τ => Real.exp (-(x - y) ^ 2 / (2 * τ)))
        (Real.exp (-(x - y) ^ 2 / (2 * t)) * ((x - y) ^ 2 / (2 * t ^ 2))) t := by
      have a := ((hasDerivAt_id t).const_mul 2).fun_inv (by simpa using ht.ne')
      have b := (a.const_mul (-(x - y) ^ 2)).exp
      simp only [id, ← div_eq_mul_inv] at b
      refine b.congr_deriv ?_
      have := ht.ne'
      field_simp
    have a := ((c.fun_mul e).mul_const (Real.exp (y ^ 2 / 2))).const_mul ((y - x) ^ n)
    refine a.congr_deriv ?_
    simp only [hk, heatKernel, pow_add]
    have := ht.ne'
    field_simp
    ring
  have main := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ)
    (F := fun τ y => (y - x) ^ n * k τ y)
    (F' := fun t y => ((y - x) ^ (n + 2) * k t y / t ^ 2 - (y - x) ^ n * k t y / t) / 2)
    (x₀ := τ) (bound := fun y => (G2 y / (τ / 2) ^ 2 + G1 y / (τ / 2)) / 2)
    (Ioo_mem_nhds (half_lt_self hτ.1) hτ.2)
    (.of_forall fun t => heat_meas n t x) (hσ.integrable_heat n ⟨hτ.1, hτ.2.le⟩ x)
    (by
      simp only [div_eq_mul_inv]
      exact (((heat_meas (n + 2) τ x).mul_const _).sub ((heat_meas n τ x).mul_const _)).mul_const _)
    (.of_forall fun y t ht => by
      have t0 : 0 < t := h0.trans ht.1
      have m : t ∈ Icc (τ / 2) 1 := ⟨ht.1.le, ht.2.le⟩
      rw [norm_div, Real.norm_two]
      refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) zero_le_two
      · rw [norm_div, norm_pow, Real.norm_of_nonneg t0.le]
        exact div_le_div₀ ((norm_nonneg _).trans (h2 t m x le_rfl y)) (h2 t m x le_rfl y) (by positivity)
          (pow_le_pow_left₀ h0.le ht.1.le 2)
      · rw [norm_div, Real.norm_of_nonneg t0.le]
        exact div_le_div₀ ((norm_nonneg _).trans (h1 t m x le_rfl y)) (h1 t m x le_rfl y) h0 ht.1.le)
    (((i2.div_const _).add (i1.div_const _)).div_const _) (.of_forall fun y t ht => d y t (h0.trans ht.1))
  refine main.2.congr_deriv ?_
  have a := (hσ.integrable_heat (n + 2) ⟨hτ.1, hτ.2.le⟩ x).div_const (τ ^ 2)
  have b := (hσ.integrable_heat n ⟨hτ.1, hτ.2.le⟩ x).div_const τ
  rw [integral_div, integral_sub a b, integral_div, integral_div]
  rfl

theorem continuousOn_heatMom_time (n : ℕ) {τ₀ : ℝ} (h0 : 0 < τ₀) (x : ℝ) :
    ContinuousOn (fun τ => heatMom σ n τ x) (Icc τ₀ 1) := by
  obtain ⟨G, iG, hG⟩ := hσ.heat_dom n h0 (abs_nonneg x)
  refine continuousOn_of_dominated (fun τ _ => heat_meas n τ x) (fun τ hτ => .of_forall fun y => hG τ hτ x le_rfl y) iG
    (.of_forall fun y τ hτ => ContinuousAt.continuousWithinAt ?_)
  have t0 : 0 < τ := h0.trans_le hτ.1
  have a : √(2 * Real.pi * τ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have b : 2 * τ ≠ 0 := by positivity
  unfold heatKernel
  fun_prop (disch := assumption)

/-- the time derivative, from the left at `τ = 1` -/
theorem hasDerivWithinAt_heatMom_time (n : ℕ) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    HasDerivWithinAt (fun τ => heatMom σ n τ x) ((heatMom σ (n + 2) τ x / τ ^ 2 - heatMom σ n τ x / τ) / 2) (Iic 1) τ := by
  rcases hτ.2.lt_or_eq with h1 | rfl
  · exact (hσ.hasDerivAt_heatMom_time n ⟨hτ.1, h1⟩ x).hasDerivWithinAt
  have mem : Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have cont (j : ℕ) : ContinuousWithinAt (fun τ => heatMom σ j τ x) (Ioo (1 / 2 : ℝ) 1) 1 := by
    have := hσ.continuousOn_heatMom_time j (τ₀ := 1 / 2) (by norm_num) x 1 (by norm_num)
    exact (this.mono Ioo_subset_Icc_self)
  have d (t : ℝ) (ht : t ∈ Ioo (1 / 2 : ℝ) 1) := hσ.hasDerivAt_heatMom_time n (τ := t) ⟨by linarith [ht.1], ht.2⟩ x
  refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo (1 / 2 : ℝ) 1)
    (fun t ht => (d t ht).differentiableAt.differentiableWithinAt) (cont n) mem ?_
  have le : 𝓝[<] (1 : ℝ) ≤ 𝓝[Ioo (1 / 2 : ℝ) 1] 1 := nhdsWithin_le_of_mem mem
  have L : Tendsto (fun t : ℝ => (heatMom σ (n + 2) t x / t ^ 2 - heatMom σ n t x / t) / 2) (𝓝[<] 1)
      (𝓝 ((heatMom σ (n + 2) 1 x / 1 ^ 2 - heatMom σ n 1 x / 1) / 2)) := by
    have i : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    exact ((((cont (n + 2)).mono_left le).div (i.pow 2) (by norm_num)).sub
      (((cont n).mono_left le).div i one_ne_zero)).div_const 2
  exact L.congr' (by filter_upwards [mem] with t ht using ((d t ht).deriv).symm)

/-! the three derivatives of `u = heatMom σ 0` -/

theorem hasDerivAt_heat0 {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) : HasDerivAt (heatMom σ 0 τ) (heatD1 σ τ x) x := by
  refine (hσ.hasDerivAt_heatMom 0 hτ x).congr_deriv ?_
  simp [heatD1]

theorem hasDerivAt_heat1 {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) : HasDerivAt (heatD1 σ τ) (heatD2 σ τ x) x := by
  refine ((hσ.hasDerivAt_heatMom 1 hτ x).div_const τ).congr_deriv ?_
  have := hτ.1.ne'
  simp only [heatD2, Nat.cast_one, Nat.sub_self, Nat.reduceAdd]; field_simp; ring

theorem hasDerivAt_heat2 {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) : HasDerivAt (heatD2 σ τ) (heatD3 σ τ x) x := by
  refine (((hσ.hasDerivAt_heatMom 2 hτ x).div_const (τ ^ 2)).fun_sub ((hσ.hasDerivAt_heatMom 0 hτ x).div_const τ)).congr_deriv ?_
  have := hτ.1.ne'
  simp only [heatD3, Nat.cast_ofNat, Nat.cast_zero, Nat.add_one_sub_one, Nat.reduceAdd, zero_add, neg_zero, zero_mul]
  field_simp; ring

theorem hasDerivWithinAt_heat0 {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    HasDerivWithinAt (fun τ => heatMom σ 0 τ x) (heatD2 σ τ x / 2) (Iic 1) τ :=
  hσ.hasDerivWithinAt_heatMom_time 0 hτ x

theorem hasDerivWithinAt_heat1 {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    HasDerivWithinAt (fun τ => heatD1 σ τ x) (heatD3 σ τ x / 2) (Iic 1) τ := by
  have h := (hσ.hasDerivWithinAt_heatMom_time 1 hτ x).fun_div (hasDerivWithinAt_id τ (Iic 1)) hτ.1.ne'
  refine h.congr_deriv ?_
  have := hτ.1.ne'
  simp only [heatD3, id, Nat.reduceAdd]; field_simp; ring

end AllExp

end SGF

namespace SGF.BridgeText

/-- `v_τ = g_τ * a` -/
def factorHeat (a : Measure ℝ) (τ x : ℝ) : ℝ := ∫ y, heatKernel τ (x - y) ∂a

/-- `z_τ = v_τ' - b_τ v_τ`; at `τ = 1` it is `heatZ` -/
def heatZt (U : ℝ → ℝ) (s : PTwo ℝ) (f fs : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  deriv (factorHeat (selfA s fs) τ) x - heatB U s f τ x * factorHeat (selfA s fs) τ x

/-- **N237, (sc:PDE), l. 10908-10922**: the equation for `b_τ` and the linear equation for `z_τ` -/
theorem heat_equation {U : ℝ → ℝ} {s p : PTwo ℝ} {f g fs : ℝ → ℝ} (h : IsLineStationary U s p)
    (hd : IsDualPair unitCoeff s p f g) (hs : IsDualPair unitCoeff s s fs fs) :
    (∀ x, heatZt U s f fs 1 x = heatZ U s f fs x) ∧
    ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x,
      HasDerivWithinAt (fun τ => heatB U s f τ x)
        (1 / 2 * deriv (fun x' => heatV U s f τ x' + heatB U s f τ x' ^ 2) x) (Iic 1) τ ∧
      HasDerivWithinAt (fun τ => heatZt U s f fs τ x)
        (1 / 2 * deriv (deriv (heatZt U s f fs τ)) x + heatV U s f τ x * heatZt U s f fs τ x) (Iic 1) τ := by
  refine ⟨fun _ => rfl, fun τ hτ x => ?_⟩
  obtain ⟨m0, C0, -, -, Hw⟩ := h.exists_isHeatWeight
  have w := Hw f g hd
  set σ := lineMeasure (lineW U s f) with hσ
  set ρ := selfSigma s fs with hρ
  have Bσ : AllExp σ := w.allExp
  have Aρ : AllExp ρ := allExp_selfSigma hs
  have : NeZero σ := ⟨fun e => by
    have i : Integrable (fun _ : ℝ => (1 : ℝ)) volume := by
      have e' : (volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (Real.exp (-lineW U s f r))) = 0 := e
      have m : Measurable fun r => Real.exp (-lineW U s f r) := by
        have := w.continuous_W; fun_prop
      rw [withDensity_eq_zero_iff m.ennreal_ofReal.aemeasurable] at e'
      have : ∀ᵐ r : ℝ, False := e'.mono fun r hr => by
        rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hr
        exact absurd hr (Real.exp_pos _).not_ge
      rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at this
      rw [this]; exact integrable_zero_measure
    rw [integrable_const_iff] at i
    rcases i with i | i
    · exact one_ne_zero i
    · have := i.measure_univ_lt_top
      rw [Real.volume_univ] at this
      exact lt_irrefl _ this⟩
  have eu (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : heatU U s f t = heatMom σ 0 t := by
    funext y
    rw [heatU, ite_eq_right ht.1.ne', heatMom, hσ, integral_lineMeasure w.continuous_W, crossB_eq_heatWeight hd h.potential]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [heatWeight, pow_zero, one_mul]
    rw [sub_eq_add_neg (r ^ 2 / 2), Real.exp_add]; ring
  have ea (t : ℝ) : factorHeat (selfA s fs) t = heatMom ρ 0 t := by
    funext y
    rw [factorHeat, heatMom, selfA_eq, hρ, selfSigma, integral_ofReal_exp_withDensity (by have := hs.measurable_left; fun_prop),
      integral_ofReal_exp_withDensity hs.measurable_left.fun_neg]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [pow_zero, one_mul]
    rw [sub_eq_add_neg (r ^ 2 / 2), Real.exp_add]; ring
  have pos (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (y : ℝ) : heatMom σ 0 t y ≠ 0 := (Bσ.heatMom_pos ht y).ne'
  have eb (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : heatB U s f t = fun y => heatD1 σ t y / heatMom σ 0 t y := by
    funext y
    rw [heatB, eu t ht]
    exact ((Bσ.hasDerivAt_heat0 ht y).log (pos t ht y)).deriv
  have ez (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (y : ℝ) :
      heatZt U s f fs t y = heatD1 ρ t y - heatD1 σ t y / heatMom σ 0 t y * heatMom ρ 0 t y := by
    rw [heatZt, ea, eb t ht, (Aρ.hasDerivAt_heat0 ht y).deriv]
  set b : ℝ → ℝ := fun y => heatD1 σ τ y / heatMom σ 0 τ y with hb
  set b' : ℝ → ℝ := fun y => heatD2 σ τ y / heatMom σ 0 τ y - b y ^ 2 with hb'
  set q : ℝ → ℝ := fun y => heatD3 σ τ y / heatMom σ 0 τ y - heatD2 σ τ y / heatMom σ 0 τ y * b y with hq
  have db (y : ℝ) : HasDerivAt b (b' y) y := by
    refine ((Bσ.hasDerivAt_heat1 hτ y).fun_div (Bσ.hasDerivAt_heat0 hτ y) (pos τ hτ y)).congr_deriv ?_
    have := pos τ hτ y
    simp only [hb', hb]; field_simp
  have dr (y : ℝ) : HasDerivAt (fun y => heatD2 σ τ y / heatMom σ 0 τ y) (q y) y := by
    refine ((Bσ.hasDerivAt_heat2 hτ y).fun_div (Bσ.hasDerivAt_heat0 hτ y) (pos τ hτ y)).congr_deriv ?_
    have := pos τ hτ y
    simp only [hq, hb]; field_simp
  have db' (y : ℝ) : HasDerivAt b' (q y - 2 * b y * b' y) y := by
    refine ((dr y).fun_sub ((db y).fun_pow 2)).congr_deriv ?_
    push_cast; ring
  have eV : heatV U s f τ = b' := by
    funext y
    rw [heatV, eb τ hτ]
    exact (db y).deriv
  have eq1 : (fun y => heatV U s f τ y + heatB U s f τ y ^ 2) = fun y => heatD2 σ τ y / heatMom σ 0 τ y := by
    funext y
    rw [eV, eb τ hτ]
    simp only [hb', hb]; ring
  have near : ∀ᶠ t in 𝓝[Iic 1] τ, t ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hτ.1)] with t h1 h2 using ⟨h2, h1⟩
  have tb : HasDerivWithinAt (fun t => heatD1 σ t x / heatMom σ 0 t x) (q x / 2) (Iic 1) τ := by
    refine ((Bσ.hasDerivWithinAt_heat1 hτ x).fun_div (Bσ.hasDerivWithinAt_heat0 hτ x) (pos τ hτ x)).congr_deriv ?_
    have := pos τ hτ x
    simp only [hq, hb]; field_simp
  refine ⟨?_, ?_⟩
  · rw [eq1, (dr x).deriv]
    refine (tb.congr_of_eventuallyEq (near.mono fun t ht => by rw [eb t ht]) (by rw [eb τ hτ])).congr_deriv ?_
    ring
  · have dz (y : ℝ) : HasDerivAt (heatZt U s f fs τ) (heatD2 ρ τ y - (b' y * heatMom ρ 0 τ y + b y * heatD1 ρ τ y)) y := by
      rw [show heatZt U s f fs τ = fun y => heatD1 ρ τ y - b y * heatMom ρ 0 τ y from funext (ez τ hτ)]
      exact (Aρ.hasDerivAt_heat1 hτ y).fun_sub ((db y).fun_mul (Aρ.hasDerivAt_heat0 hτ y))
    have ddz : HasDerivAt (fun y => heatD2 ρ τ y - (b' y * heatMom ρ 0 τ y + b y * heatD1 ρ τ y))
        (heatD3 ρ τ x - ((q x - 2 * b x * b' x) * heatMom ρ 0 τ x + b' x * heatD1 ρ τ x +
          (b' x * heatD1 ρ τ x + b x * heatD2 ρ τ x))) x :=
      (Aρ.hasDerivAt_heat2 hτ x).fun_sub (((db' x).fun_mul (Aρ.hasDerivAt_heat0 hτ x)).fun_add
        ((db x).fun_mul (Aρ.hasDerivAt_heat1 hτ x)))
    rw [show deriv (heatZt U s f fs τ) = _ from funext fun y => (dz y).deriv, ddz.deriv, eV, ez τ hτ]
    have tz := (Aρ.hasDerivWithinAt_heat1 hτ x).fun_sub (tb.fun_mul (Aρ.hasDerivWithinAt_heat0 hτ x))
    refine (tz.congr_of_eventuallyEq (near.mono fun t ht => ez t ht x) (ez τ hτ x)).congr_deriv ?_
    simp only [hb', hb]; ring

end SGF.BridgeText
