module

public import SinkhornGradientFlow.Independent.StartGain
public import SinkhornGradientFlow.Independent.StartCorr

/-! # The operator `𝒜` and its propagator on even Hermite sums (lines 17189 to 17204) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

lemma hermSum_neg (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (u : ℝ) : hermSum N a (-u) = hermSum N a u := by
  rw [hermSum_eq, hermSum_eq]
  exact Finset.sum_congr rfl fun j _ => by rw [He_neg_even]

lemma integrable_hermSum (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) : Integrable (hermSum N a) (gaussianReal 0 1) := by
  have e : hermSum N a = fun u => ∑ j ∈ Finset.Icc 1 N, He (2 * j) u • a j := funext (hermSum_eq N a)
  rw [e]
  exact integrable_finsetSum _ fun j _ => (integrable_He (2 * j)).smul_const _

lemma integral_hermSum (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) : ∫ u, hermSum N a u ∂gaussianReal 0 1 = 0 := by
  have e : hermSum N a = fun u => ∑ j ∈ Finset.Icc 1 N, He (2 * j) u • a j := funext (hermSum_eq N a)
  rw [e, integral_finsetSum _ fun j _ => (integrable_He (2 * j)).smul_const _]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [integral_smul_const, integral_He (by have := (Finset.mem_Icc.1 hj).1; omega), zero_smul]

/-- the perturbation of `b I` in `𝒜` is small in `L^40` -/
lemma eLpNorm_mehler_pair (ι : Type) [Fintype ι] : ∃ C : ℝ, 0 ≤ C ∧ ∀ b k r s : ℝ, 0 ≤ b → 0 ≤ k → r ∈ Icc 0 (1 / 10) →
    s ∈ Icc 0 (1 / 10) → ∀ g : ℝ → EuclideanSpace ℝ ι, MemLp g 40 (gaussianReal 0 1) → (∀ u, g (-u) = g u) →
      ∫ u, g u ∂gaussianReal 0 1 = 0 →
      eLpNorm (fun u => b • mehler r g u + k • mehler s g u) 40 (gaussianReal 0 1) ≤
        ENNReal.ofReal (C * (b * r ^ 2 + k * s ^ 2)) * eLpNorm g 40 (gaussianReal 0 1) := by
  have h1 : (1 : ℝ) / 10 < 1 / √39 := by
    refine one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (by norm_num)) ?_
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  obtain ⟨C, H⟩ := mehler_gain ι (ρ₀ := 1 / 10) (by norm_num) h1
  refine ⟨100 * max C 0, by positivity, fun b k r s b0 k0 hr hs g hg even cen => ?_⟩
  have g2 : MemLp g 2 (gaussianReal 0 1) := hg.mono_exponent (by norm_num)
  have n2 : eLpNorm g 2 (gaussianReal 0 1) ≤ eLpNorm g 40 (gaussianReal 0 1) :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have one : ∀ x ∈ Icc (0 : ℝ) (1 / 10), eLpNorm (mehler x g) 40 (gaussianReal 0 1)
      ≤ ENNReal.ofReal (100 * max C 0 * x ^ 2) * eLpNorm g 40 (gaussianReal 0 1) := fun x hx => by
    refine (H x hx g g2 even cen).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) n2)
    have e : 100 * max C 0 * x ^ 2 = max C 0 * (x / (1 / 10)) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have sm : ∀ (c : ℝ), 0 ≤ c → ∀ x ∈ Icc (0 : ℝ) (1 / 10), eLpNorm (fun u => c • mehler x g u) 40 (gaussianReal 0 1)
      ≤ ENNReal.ofReal (c * (100 * max C 0 * x ^ 2)) * eLpNorm g 40 (gaussianReal 0 1) := fun c c0 x hx => by
    have e : (fun u => c • mehler x g u) = c • mehler x g := rfl
    rw [e, eLpNorm_const_smul, Real.enorm_of_nonneg c0, ENNReal.ofReal_mul c0, mul_assoc]
    exact mul_le_mul_right (one x hx) _
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 40)).trans
    ((add_le_add (sm b b0 r hr) (sm k k0 s hs)).trans (le_of_eq ?_))
  have p : ∀ c x : ℝ, 0 ≤ c → 0 ≤ c * (100 * max C 0 * x ^ 2) := fun c x c0 => by positivity
  rw [← add_mul, ← ENNReal.ofReal_add (p b r b0) (p k s k0)]
  congr 2
  ring

local instance : Fact (1 ≤ (40 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- the elements of `L^40` behind the even Hermite sums -/
lemma exists_hermLp (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) :
    ∃ e : ℕ → Lp (EuclideanSpace ℝ ι) 40 (gaussianReal 0 1), ∀ m : ℕ → ℝ,
      eLpNorm (hermSum N fun j => m j • a j) 40 (gaussianReal 0 1)
        = ENNReal.ofReal ‖∑ j ∈ Finset.Icc 1 N, m j • e j‖ := by
  have h : ∀ j, MemLp (fun u => He (2 * j) u • a j) 40 (gaussianReal 0 1) := fun j =>
    MemLp.smul (p := 40) (q := ⊤) (memLp_He (2 * j) 40 (by simp)) (memLp_const (a j))
  refine ⟨fun j => (h j).toLp _, fun m => ?_⟩
  have key : ∀ S : Finset ℕ, ⇑(∑ j ∈ S, m j • (h j).toLp _)
      =ᵐ[gaussianReal 0 1] fun u => ∑ j ∈ S, He (2 * j) u • m j • a j := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero _ _ _
    | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (m i • (h i).toLp _) (∑ j ∈ S, m j • (h j).toLp _),
        Lp.coeFn_smul (m i) ((h i).toLp _), (h i).coeFn_toLp, ih] with u h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert hi, smul_comm]
  rw [ofReal_norm, Lp.enorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [key (Finset.Icc 1 N)] with u hu
  rw [hu]
  rfl

/-- `exp` of an operator that is small on the even Hermite sums -/
lemma norm_sum_exp_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Finset ℕ) (e : ℕ → X) (κ : ℕ → ℝ)
    {M : ℝ} (M0 : 0 ≤ M) (h : ∀ m : ℕ → ℝ, ‖∑ j ∈ S, (κ j * m j) • e j‖ ≤ M * ‖∑ j ∈ S, m j • e j‖) :
    ‖∑ j ∈ S, Real.exp (κ j) • e j‖ ≤ Real.exp M * ‖∑ j ∈ S, e j‖ := by
  have pow : ∀ n : ℕ, ‖∑ j ∈ S, κ j ^ n • e j‖ ≤ M ^ n * ‖∑ j ∈ S, e j‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have s : ∑ j ∈ S, κ j ^ (n + 1) • e j = ∑ j ∈ S, (κ j * κ j ^ n) • e j :=
        Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      rw [s, pow_succ', mul_assoc]
      exact (h _).trans (mul_le_mul_of_nonneg_left ih M0)
  have ex : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ n / (n ! : ℝ)) (Real.exp x) := fun x => by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have s1 : HasSum (fun n : ℕ => ∑ j ∈ S, (κ j ^ n / (n ! : ℝ)) • e j) (∑ j ∈ S, Real.exp (κ j) • e j) :=
    hasSum_sum fun j _ => (ex (κ j)).smul_const (e j)
  refine s1.norm_le_of_bounded ((ex M).mul_right _) fun n => ?_
  have f : ∑ j ∈ S, (κ j ^ n / (n ! : ℝ)) • e j = (n ! : ℝ)⁻¹ • ∑ j ∈ S, κ j ^ n • e j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, div_eq_inv_mul]
  rw [f, norm_smul, norm_inv, RCLike.norm_natCast, div_mul_eq_mul_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (pow n) (by positivity)

lemma continuous_corrF : Continuous corrF := contDiff_corrF.continuous

/-- the propagator on even Hermite sums, for a given smallness of the perturbation -/
lemma eLpNorm_propagator_le {b k C M t : ℝ} (b0 : 0 ≤ b) (k0 : 0 ≤ k) (M0 : 0 ≤ M) {c d : ℝ → ℝ} (cc : Continuous c)
    (cd : Continuous d) (hc : ∀ l, c l ^ 2 ∈ Icc (0 : ℝ) (1 / 10)) (hd : ∀ l, d l ∈ Icc (0 : ℝ) (1 / 10))
    (small : ∀ l, C * (b * (c l ^ 2) ^ 2 + k * d l ^ 2) ≤ M)
    (H : ∀ b k r s : ℝ, 0 ≤ b → 0 ≤ k → r ∈ Icc (0 : ℝ) (1 / 10) →
      s ∈ Icc (0 : ℝ) (1 / 10) → ∀ g : ℝ → EuclideanSpace ℝ ι, MemLp g 40 (gaussianReal 0 1) → (∀ u, g (-u) = g u) →
        ∫ u, g u ∂gaussianReal 0 1 = 0 →
        eLpNorm (fun u => b • mehler r g u + k • mehler s g u) 40 (gaussianReal 0 1) ≤
          ENNReal.ofReal (C * (b * r ^ 2 + k * s ^ 2)) * eLpNorm g 40 (gaussianReal 0 1))
    {r τ : ℝ} (rτ : r ≤ τ) (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (Λ : ℕ → ℝ → ℝ)
    (hΛ : ∀ j l, Λ j l = b * (1 - c l ^ (2 * (2 * j))) - k * d l ^ (2 * j)) :
    eLpNorm (hermSum N fun j => Real.exp (-∫ l in r..τ, Λ j l) • a j) 40 (gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp ((M - b) * (τ - r))) * eLpNorm (hermSum N a) 40 (gaussianReal 0 1) := by
  obtain ⟨e, he⟩ := exists_hermLp N a
  set S := Finset.Icc 1 N with hS
  set p : ℕ → ℝ → ℝ := fun j l => b * c l ^ (2 * (2 * j)) + k * d l ^ (2 * j) with hp
  have cp : ∀ j, Continuous (p j) := fun j =>
    (continuous_const.mul (cc.pow _)).add (continuous_const.mul (cd.pow _))
  set κ : ℕ → ℝ := fun j => ∫ l in r..τ, p j l with hκ
  -- one application of the integrated perturbation
  have step : ∀ m : ℕ → ℝ, ‖∑ j ∈ S, (κ j * m j) • e j‖ ≤ (M * (τ - r)) * ‖∑ j ∈ S, m j • e j‖ := by
    intro m
    set h : ℝ → EuclideanSpace ℝ ι := hermSum N fun j => m j • a j with hh
    have mh : MemLp h 40 (gaussianReal 0 1) := memLp_hermSum _ _ 40 (by simp)
    have pt : ∀ l, ‖∑ j ∈ S, (p j l * m j) • e j‖ ≤ M * ‖∑ j ∈ S, m j • e j‖ := by
      intro l
      have A := H b k (c l ^ 2) (d l) b0 k0 (hc l) (hd l) h mh (hermSum_neg _ _) (integral_hermSum _ _)
      have eq : (fun u => b • mehler (c l ^ 2) h u + k • mehler (d l) h u)
          = hermSum N fun j => (p j l * m j) • a j := by
        have c2 := (hc l).2
        have c0 := (hc l).1
        have d0 := (hd l).1
        have d2 := (hd l).2
        rw [hh, mehler_hermSum (by linarith) (by linarith), mehler_hermSum (by linarith) (by linarith)]
        funext u
        rw [hermSum_eq, hermSum_eq, hermSum_eq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have pc : (c l ^ 2) ^ (2 * j) = c l ^ (2 * (2 * j)) := (pow_mul _ _ _).symm
        rw [pc, hp]
        module
      rw [eq, he] at A
      have hA : eLpNorm h 40 (gaussianReal 0 1) = ENNReal.ofReal ‖∑ j ∈ S, m j • e j‖ := he m
      rw [hA] at A
      have A' := A.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (small l)) _)
      rw [← ENNReal.ofReal_mul M0] at A'
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg M0 (norm_nonneg _))).1 A'
    have int : ∑ j ∈ S, (κ j * m j) • e j = ∫ l in r..τ, ∑ j ∈ S, (p j l * m j) • e j := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const]
      · exact fun j _ => (((cp j).mul continuous_const).smul continuous_const).intervalIntegrable _ _
    rw [int]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun l _ => pt l).trans (le_of_eq ?_)
    rw [abs_of_nonneg (sub_nonneg.2 rτ)]
    ring
  have E := norm_sum_exp_le S e κ (mul_nonneg M0 (sub_nonneg.2 rτ)) step
  have intΛ : ∀ j, -(∫ l in r..τ, Λ j l) = -(b * (τ - r)) + κ j := fun j => by
    have f : (fun l => Λ j l) = fun l => b - p j l := funext fun l => by
      rw [hΛ, hp]
      ring
    rw [f, intervalIntegral.integral_sub intervalIntegrable_const ((cp j).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, hκ]
    ring
  have lhs : (fun j => Real.exp (-∫ l in r..τ, Λ j l) • a j)
      = fun j => (Real.exp (-(b * (τ - r))) * Real.exp (κ j)) • a j := funext fun j => by
    rw [intΛ, Real.exp_add]
  have one : eLpNorm (hermSum N a) 40 (gaussianReal 0 1) = ENNReal.ofReal ‖∑ j ∈ S, e j‖ := by
    have h := he fun _ => 1
    simp only [one_smul] at h
    exact h
  rw [lhs, he, one, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have f : ∑ j ∈ S, (Real.exp (-(b * (τ - r))) * Real.exp (κ j)) • e j
      = Real.exp (-(b * (τ - r))) • ∑ j ∈ S, Real.exp (κ j) • e j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
  rw [f, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left E (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **l. 17189–17204**: `𝒜` is close to `b I` on even centred functions of `L^40`, its eigenvalues on the even degrees lie in
`[0.99, 1]`, and `exp(-∫_r^τ 𝒜)` has norm at most `e^{-0.99(τ-r)}` (on even centred polynomials, which are dense); the
threshold does not depend on the degree -/
theorem propagator_bound (ι : Type) [Fintype ι] {B θ₀ : ℝ} (hB : 0 < B) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ →
    (∀ w ∈ Ioo 0 B, corrF (t * w * B) ∈ Ioc 0 (t * B ^ 2) ∧ corrF (t * w ^ 2) ∈ Ioc 0 (t * B ^ 2) ∧
      C * ((1 - θ₀ * t ^ 30) * corrF (t * w * B) ^ 4 + t⁻¹ * corrF (t * w ^ 2) ^ 2) ≤ C * (2 * B ^ 4) * t ∧
      (∀ g : ℝ → EuclideanSpace ℝ ι, MemLp g 40 (gaussianReal 0 1) → (∀ u, g (-u) = g u) →
        ∫ u, g u ∂gaussianReal 0 1 = 0 →
        eLpNorm (fun u => opA (1 - θ₀ * t ^ 30) t (corrF (t * w * B)) (corrF (t * w ^ 2)) g u -
            (1 - θ₀ * t ^ 30) • g u) 40 (gaussianReal 0 1) ≤
          ENNReal.ofReal (C * ((1 - θ₀ * t ^ 30) * corrF (t * w * B) ^ 4 + t⁻¹ * corrF (t * w ^ 2) ^ 2)) *
            eLpNorm g 40 (gaussianReal 0 1)) ∧
      ∀ j : ℕ, 1 ≤ j → eigen (1 - θ₀ * t ^ 30) t (corrF (t * w * B)) (corrF (t * w ^ 2)) (2 * j) ∈ Icc (0.99 : ℝ) 1) ∧
    ∀ w, IsScalar B t w → ∀ r τ, r ≤ τ → ∀ (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι),
      eLpNorm (hermSum N fun j => Real.exp (-∫ l in r..τ, eigenAt θ₀ B t w (2 * j) l) • a j) 40 (gaussianReal 0 1) ≤
        ENNReal.ofReal (Real.exp (-0.99 * (τ - r))) * eLpNorm (hermSum N a) 40 (gaussianReal 0 1) := by
  obtain ⟨C, C0, H⟩ := eLpNorm_mehler_pair ι
  set t₀ : ℝ := 1 / (100 * (θ₀ + 3 * C + 4)) with ht₀
  have den : (0 : ℝ) < 100 * (θ₀ + 3 * C + 4) := by positivity
  refine ⟨C, t₀, one_div_pos.2 den, fun t t0 tt => ?_⟩
  have tb : t * (100 * (θ₀ + 3 * C + 4)) < 1 := (lt_div_iff₀ den).1 tt
  have tθ : t * θ₀ ≤ 1 / 100 := by nlinarith [mul_nonneg t0.le C0]
  have tC : t * θ₀ + t * (3 * C) ≤ 1 / 100 := by nlinarith
  have t400 : t ≤ 1 / 400 := by nlinarith [mul_nonneg t0.le hθ, mul_nonneg t0.le C0]
  have t30 : t ^ 30 ≤ t := by
    have := pow_le_pow_of_le_one t0.le (by linarith : t ≤ 1) (by norm_num : 1 ≤ 30)
    rwa [pow_one] at this
  have θ30 : θ₀ * t ^ 30 ≤ t * θ₀ := by
    rw [mul_comm t θ₀]
    exact mul_le_mul_of_nonneg_left t30 hθ
  have b0 : (0 : ℝ) ≤ 1 - θ₀ * t ^ 30 := by linarith
  have b1 : 1 - θ₀ * t ^ 30 ≤ 1 := by
    have := mul_nonneg hθ (pow_nonneg t0.le 30)
    linarith
  have B4 : B ^ 4 ≤ 1.11 := by
    have e : B ^ 4 = (B ^ 2) ^ 2 := by ring
    rw [e]
    have := pow_le_pow_left₀ (sq_nonneg B) hB2.le 2
    norm_num at this ⊢
    linarith
  have tB : t * B ^ 2 ≤ 1 / 100 := by nlinarith [sq_nonneg B]
  -- the two correlations along any scalar value
  have cor : ∀ w ∈ Ioo (0 : ℝ) B, corrF (t * w * B) ∈ Ioc 0 (t * B ^ 2) ∧ corrF (t * w ^ 2) ∈ Ioc 0 (t * B ^ 2) := by
    intro w hw
    have x0 : 0 < t * w * B := mul_pos (mul_pos t0 hw.1) hB
    have y0 : 0 < t * w ^ 2 := mul_pos t0 (pow_pos hw.1 2)
    refine ⟨⟨corrF_pos x0, (corrF_le x0.le).trans ?_⟩, ⟨corrF_pos y0, (corrF_le y0.le).trans ?_⟩⟩
    · have e : t * B ^ 2 = t * B * B := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.2.le t0.le) hB.le
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1.le hw.2.le 2) t0.le
  have range : ∀ w ∈ Ioo (0 : ℝ) B, corrF (t * w * B) ^ 2 ∈ Icc (0 : ℝ) (1 / 10)
      ∧ corrF (t * w ^ 2) ∈ Icc (0 : ℝ) (1 / 10) := by
    intro w hw
    obtain ⟨⟨c0, c1⟩, d0, d1⟩ := cor w hw
    refine ⟨⟨sq_nonneg _, ?_⟩, d0.le, d1.trans (tB.trans (by norm_num))⟩
    have := pow_le_pow_left₀ c0.le (c1.trans tB) 2
    exact this.trans (by norm_num)
  have size : ∀ w ∈ Ioo (0 : ℝ) B, C * ((1 - θ₀ * t ^ 30) * corrF (t * w * B) ^ 4 + t⁻¹ * corrF (t * w ^ 2) ^ 2)
      ≤ C * (2 * B ^ 4) * t := by
    intro w hw
    obtain ⟨⟨c0, c1⟩, d0, d1⟩ := cor w hw
    rw [mul_assoc C (2 * B ^ 4)]
    refine mul_le_mul_of_nonneg_left ?_ C0
    have c4 : corrF (t * w * B) ^ 4 ≤ t * B ^ 4 := by
      have h1 := pow_le_pow_left₀ c0.le c1 4
      have e : (t * B ^ 2) ^ 4 = (t * B ^ 4) * (t ^ 3 * B ^ 4) := by ring
      rw [e] at h1
      refine h1.trans (mul_le_of_le_one_right (mul_nonneg t0.le (by positivity)) ?_)
      have t3 : t ^ 3 ≤ 1 / 8 := by
        have := pow_le_pow_left₀ t0.le (t400.trans (by norm_num : (1 : ℝ) / 400 ≤ 1 / 2)) 3
        exact this.trans (by norm_num)
      have := mul_le_mul t3 B4 (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      exact this.trans (by norm_num)
    have d2 : t⁻¹ * corrF (t * w ^ 2) ^ 2 ≤ t * B ^ 4 := by
      rw [inv_mul_le_iff₀ t0]
      refine (pow_le_pow_left₀ d0.le d1 2).trans (le_of_eq ?_)
      ring
    have p := (mul_le_of_le_one_left (pow_nonneg c0.le 4) b1).trans c4
    linarith
  refine ⟨fun w hw => ?_, fun w hw r τ rτ N a => ?_⟩
  · obtain ⟨hc, hd⟩ := cor w hw
    refine ⟨hc, hd, size w hw, fun g hg even cen => ?_, fun j j1 => ?_⟩
    · have k0 : (0 : ℝ) ≤ t⁻¹ := inv_nonneg.2 t0.le
      have A := H (1 - θ₀ * t ^ 30) t⁻¹ (corrF (t * w * B) ^ 2) (corrF (t * w ^ 2)) b0 k0 (range w hw).1
        (range w hw).2 g hg even cen
      have e : (fun u => opA (1 - θ₀ * t ^ 30) t (corrF (t * w * B)) (corrF (t * w ^ 2)) g u - (1 - θ₀ * t ^ 30) • g u)
          = -fun u => (1 - θ₀ * t ^ 30) • mehler (corrF (t * w * B) ^ 2) g u + t⁻¹ • mehler (corrF (t * w ^ 2)) g u :=
        funext fun u => by
          rw [Pi.neg_apply]
          unfold opA
          module
      have p : (corrF (t * w * B) ^ 2) ^ 2 = corrF (t * w * B) ^ 4 := by ring
      rw [e, eLpNorm_neg, ← p]
      exact A
    · obtain ⟨c0, c1⟩ := hc
      obtain ⟨d0, d1⟩ := hd
      unfold eigen
      have c100 : corrF (t * w * B) ≤ 1 / 100 := c1.trans tB
      have cp : corrF (t * w * B) ^ (2 * (2 * j)) ≤ t * B ^ 2 := by
        have := pow_le_pow_of_le_one c0.le (c100.trans (by norm_num)) (by omega : 1 ≤ 2 * (2 * j))
        rw [pow_one] at this
        exact this.trans c1
      have dp : t⁻¹ * corrF (t * w ^ 2) ^ (2 * j) ≤ t * B ^ 4 := by
        rw [inv_mul_le_iff₀ t0]
        have := pow_le_pow_of_le_one d0.le (d1.trans (tB.trans (by norm_num))) (by omega : 2 ≤ 2 * j)
        refine this.trans ((pow_le_pow_left₀ d0.le d1 2).trans (le_of_eq ?_))
        ring
      have cn : 0 ≤ corrF (t * w * B) ^ (2 * (2 * j)) := pow_nonneg c0.le _
      have dn : 0 ≤ t⁻¹ * corrF (t * w ^ 2) ^ (2 * j) := mul_nonneg (inv_nonneg.2 t0.le) (pow_nonneg d0.le _)
      have c1' : corrF (t * w * B) ^ (2 * (2 * j)) ≤ 1 := cp.trans (tB.trans (by norm_num))
      refine ⟨?_, ?_⟩
      · have m : (1 - θ₀ * t ^ 30) * corrF (t * w * B) ^ (2 * (2 * j)) ≤ corrF (t * w * B) ^ (2 * (2 * j)) :=
          mul_le_of_le_one_left cn b1
        have s : t * B ^ 2 + t * B ^ 4 ≤ 3 * t := by
          have := mul_le_mul_of_nonneg_left (add_le_add hB2.le B4) t0.le
          nlinarith
        have s' : t * θ₀ + 3 * t ≤ 0.01 := by
          norm_num
          nlinarith [mul_nonneg t0.le C0]
        rw [mul_sub, mul_one]
        norm_num at s' ⊢
        linarith
      · have := mul_le_of_le_one_right b0 (by linarith : 1 - corrF (t * w * B) ^ (2 * (2 * j)) ≤ 1)
        linarith
  · have cw : Continuous w := continuous_iff_continuousAt.2 fun x => (hw.deriv x).continuousAt
    set c : ℝ → ℝ := fun l => corrF (t * w l * B) with hcdef
    set d : ℝ → ℝ := fun l => corrF (t * w l ^ 2) with hddef
    have cc : Continuous c := continuous_corrF.comp ((continuous_const.mul cw).mul continuous_const)
    have cd : Continuous d := continuous_corrF.comp (continuous_const.mul (cw.pow 2))
    have M0 : 0 ≤ C * (2 * B ^ 4) * t := mul_nonneg (mul_nonneg C0 (by positivity)) t0.le
    have P := eLpNorm_propagator_le (b := 1 - θ₀ * t ^ 30) (k := t⁻¹) (C := C) (M := C * (2 * B ^ 4) * t) (t := t) b0
      (inv_nonneg.2 t0.le) M0 cc cd (fun l => (range (w l) (hw.mem l)).1) (fun l => (range (w l) (hw.mem l)).2)
      (fun l => by
        have p : (c l ^ 2) ^ 2 = c l ^ 4 := by ring
        rw [p]
        exact size (w l) (hw.mem l))
      H rτ N a (fun j l => eigenAt θ₀ B t w (2 * j) l) (fun j l => rfl)
    refine P.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 rτ)
    have s : C * (2 * B ^ 4) * t ≤ t * (3 * C) := by
      have := mul_le_mul_of_nonneg_left B4 (mul_nonneg C0 t0.le)
      nlinarith [mul_nonneg C0 t0.le]
    norm_num
    linarith

end SGF.StartText
