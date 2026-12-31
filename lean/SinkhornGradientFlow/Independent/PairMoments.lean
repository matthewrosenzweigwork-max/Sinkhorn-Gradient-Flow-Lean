module

public import SinkhornGradientFlow.DefsB.Rest4
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Group.Convolution

/-! # Lemma `ng:lem:code-moments` (line 16514): the moments of the mixture laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal InnerProductSpace Nat

noncomputable section

namespace SGF.CodePair

/-! ## the Gaussian on the line -/

/-- its moments -/
def gB (B : ℝ) (n : ℕ) : ℝ := ∫ x, x ^ n ∂lineGaussian B

lemma line_eq (B : ℝ) : lineGaussian B = gaussianReal 0 (B ^ 2).toNNReal := by
  unfold lineGaussian
  congr 1
  exact NNReal.coe_injective (Real.coe_toNNReal _ (sq_nonneg B)).symm

instance (B : ℝ) : IsProbabilityMeasure (lineGaussian B) := by
  rw [line_eq]; infer_instance

lemma integrable_pow_line (B : ℝ) (n : ℕ) : Integrable (fun x => x ^ n) (lineGaussian B) := by
  have h : MemLp id (n : ℝ≥0∞) (lineGaussian B) := by
    rw [line_eq]
    exact memLp_id_gaussianReal' _ (by simp)
  refine h.integrable_norm_pow'.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [norm_pow]; rfl

lemma gB_zero (B : ℝ) : gB B 0 = 1 := by simp [gB]

lemma gB_one (B : ℝ) : gB B 1 = 0 := by
  simp only [gB, pow_one, line_eq]
  exact integral_id_gaussianReal

/-- `E (ρF + √(1-ρ²) G)^n` -/
def phi (B ρ F : ℝ) (n : ℕ) : ℝ := ∫ g, (ρ * F + √(1 - ρ ^ 2) * g) ^ n ∂lineGaussian B

lemma integrable_phi (B a b : ℝ) (n : ℕ) : Integrable (fun g => (a + b * g) ^ n) (lineGaussian B) := by
  simp only [add_pow, mul_pow]
  refine integrable_finsetSum _ fun k _ => ?_
  refine Integrable.mul_const ?_ _
  exact ((integrable_pow_line B (n - k)).const_mul _).const_mul _

lemma phi_expand (B ρ F : ℝ) (n : ℕ) :
    phi B ρ F n = ∑ k ∈ range (n + 1), n.choose k * (ρ * F) ^ k * √(1 - ρ ^ 2) ^ (n - k) * gB B (n - k) := by
  have e : ∀ g : ℝ, (ρ * F + √(1 - ρ ^ 2) * g) ^ n
      = ∑ k ∈ range (n + 1), (n.choose k * (ρ * F) ^ k * √(1 - ρ ^ 2) ^ (n - k)) * g ^ (n - k) := fun g => by
    rw [add_pow]
    exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
  simp only [phi, e]
  rw [integral_finsetSum _ fun k _ => (integrable_pow_line B (n - k)).const_mul _]
  exact sum_congr rfl fun k _ => by rw [integral_const_mul]; rfl

lemma phi_zero_deg (B ρ F : ℝ) : phi B ρ F 0 = 1 := by simp [phi]

lemma phi_one (B ρ F : ℝ) : phi B ρ F 1 = ρ * F := by
  rw [phi_expand, sum_range_succ, sum_range_succ, sum_range_zero]
  simp [gB_zero, gB_one]

/-- `ρX + √(1-ρ²) G` has the law of `G` -/
lemma sum_gB {B ρ : ℝ} (ρ1 : ρ ^ 2 ≤ 1) (n : ℕ) :
    ∑ k ∈ range (n + 1), n.choose k * ρ ^ k * √(1 - ρ ^ 2) ^ (n - k) * (gB B k * gB B (n - k)) = gB B n := by
  set σ := √(1 - ρ ^ 2) with hσ
  have σ2 : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have law : ((lineGaussian B).map (ρ * ·)).conv ((lineGaussian B).map (σ * ·)) = lineGaussian B := by
    rw [line_eq, gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal, mul_zero,
      mul_zero, add_zero]
    congr 1
    refine NNReal.coe_injective ?_
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg B), σ2]; ring
  have int : Integrable (fun p : ℝ × ℝ => (ρ * p.1 + σ * p.2) ^ n) ((lineGaussian B).prod (lineGaussian B)) := by
    simp only [add_pow, mul_pow]
    refine integrable_finsetSum _ fun k _ => Integrable.mul_const ?_ _
    exact ((integrable_pow_line B k).const_mul _).mul_prod ((integrable_pow_line B (n - k)).const_mul _)
  have m1 : Measurable fun x : ℝ => ρ * x := measurable_const.mul measurable_id
  have m2 : Measurable fun x : ℝ => σ * x := measurable_const.mul measurable_id
  have val : gB B n = ∫ p : ℝ × ℝ, (ρ * p.1 + σ * p.2) ^ n ∂((lineGaussian B).prod (lineGaussian B)) := by
    conv_lhs => rw [gB, ← law, Measure.conv]
    rw [integral_map (by fun_prop) (by fun_prop), Measure.map_prod_map _ _ m1 m2,
      integral_map (m1.prodMap m2).aemeasurable (by fun_prop)]
    rfl
  rw [val]
  have e : ∀ p : ℝ × ℝ, (ρ * p.1 + σ * p.2) ^ n
      = ∑ k ∈ range (n + 1), (n.choose k * ρ ^ k * σ ^ (n - k)) * (p.1 ^ k * p.2 ^ (n - k)) := fun p => by
    rw [add_pow]
    exact sum_congr rfl fun k _ => by rw [mul_pow, mul_pow]; ring
  simp only [e]
  rw [integral_finsetSum _ fun k _ =>
    ((integrable_pow_line B k).mul_prod (integrable_pow_line B (n - k))).const_mul _]
  exact sum_congr rfl fun k _ => by
    rw [integral_const_mul, integral_prod_mul (fun x : ℝ => x ^ k) (fun y : ℝ => y ^ (n - k))]; rfl

/-- **the Gaussian moments of `Y_ρ` through degree `120`** -/
theorem mix_moment {J : ℕ} [NeZero J] {B ρ : ℝ} {h : ZMod J → ℝ} (H : IsNodes J B h) (ρ1 : ρ ^ 2 ≤ 1)
    {n : ℕ} (hn : n ≤ 120) : (J : ℝ)⁻¹ * ∑ s, phi B ρ (h s) n = gB B n := by
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  rw [← sum_gB ρ1 n]
  simp only [phi_expand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have k120 : k ≤ 120 := by have := mem_range.1 hk; omega
  have mk : (J : ℝ)⁻¹ * ∑ s, h s ^ k = gB B k := H.moments k k120
  rw [← mk]
  have : ∀ s, (n.choose k : ℝ) * (ρ * h s) ^ k * √(1 - ρ ^ 2) ^ (n - k) * gB B (n - k)
      = ((n.choose k : ℝ) * ρ ^ k * √(1 - ρ ^ 2) ^ (n - k) * gB B (n - k)) * h s ^ k := fun s => by
    rw [mul_pow]; ring
  rw [sum_congr rfl fun s _ => this s, ← mul_sum]
  ring

/-! ## the groups of one array -/

section array

variable {J e : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {η : ℝ} {S : SiteArray J e} (H : S.IsCode v η)

/-- `Σ_{c(i) = c} a_i x_i^α` -/
def Mc (S : SiteArray J e) (c : ZMod J) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ) : ℝ :=
  ∑ i, if S.c i = c then S.a i * monomialAt α (S.x i) else 0

/-- `E x^α` -/
def mT (S : SiteArray J e) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ) : ℝ := ∑ i, S.a i * monomialAt α (S.x i)

lemma defect_eq (c : ZMod J) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ) :
    S.groupDefect c α = J * Mc S c α - mT S α := rfl

lemma Mc_eq (c : ZMod J) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ) :
    Mc S c α = (J : ℝ)⁻¹ * (mT S α + S.groupDefect c α) := by
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  rw [defect_eq, add_sub_cancel, inv_mul_cancel_left₀ J0]

lemma sum_group (F : Fin S.n → ℝ) : ∑ c : ZMod J, ∑ i, (if S.c i = c then F i else 0) = ∑ i, F i := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_ite_eq, if_pos (Finset.mem_univ _)]

lemma sum_defect (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ) : ∑ c : ZMod J, S.groupDefect c α = 0 := by
  simp only [defect_eq]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sub_eq_zero]
  exact congrArg _ (sum_group fun i => S.a i * monomialAt α (S.x i))

include H

lemma mT_zero : mT S 0 = 1 := by
  simp only [mT, monomialAt, Finsupp.coe_zero, Pi.zero_apply, pow_zero, prod_const_one, mul_one]
  exact H.sum_one

lemma Mc_zero (c : ZMod J) : Mc S c 0 = (J : ℝ)⁻¹ := by
  rw [Mc_eq, H.group_low c 0 (by simp), mT_zero H, add_zero, mul_one]

/-- the defect vanishes below degree `24`, and at degree `24` it is nonzero only at `24 e_b` -/
lemma defect_ne_zero {c : ZMod J} {α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ} (h : S.groupDefect c α ≠ 0) :
    24 ≤ α.degree ∧ (α.degree = 24 → ∃ b, α = Finsupp.single (.inl b) 24) := by
  refine ⟨?_, fun d => ?_⟩
  · by_contra lt
    exact h (H.group_low c α (by omega))
  · by_contra ne
    exact h (H.group_other c α d fun b hb => ne ⟨b, hb⟩)

end array

/-! ## the labels -/

section pair

variable {J e e' : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ} {S : SiteArray J e}
  {S' : SiteArray J e'} (H : IsCodePair v B η h S S')

include H

lemma label_eq : labelMeasure B S S' = ∑ i, ∑ j, ENNReal.ofReal (S.a i * S'.a j) •
    (lineGaussian B).map (Prod.mk (i, j)) := by
  have dist : ∀ (s : Finset (Fin S.n × Fin S'.n)) (f : Fin S.n × Fin S'.n → ℝ≥0∞),
      (∑ p ∈ s, f p • Measure.dirac p).prod (lineGaussian B)
        = ∑ p ∈ s, f p • (lineGaussian B).map (Prod.mk p) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, Measure.add_prod, ih, Measure.prod_smul_left, Measure.dirac_prod]
  have e : ∑ i, ∑ j, ENNReal.ofReal (S.a i * S'.a j) • Measure.dirac (i, j)
      = ∑ p : Fin S.n × Fin S'.n, ENNReal.ofReal (S.a p.1 * S'.a p.2) • Measure.dirac p :=
    (Fintype.sum_prod_type (f := fun p : Fin S.n × Fin S'.n =>
      ENNReal.ofReal (S.a p.1 * S'.a p.2) • Measure.dirac p)).symm
  rw [labelMeasure, e, dist]
  exact Fintype.sum_prod_type (f := fun p : Fin S.n × Fin S'.n =>
    ENNReal.ofReal (S.a p.1 * S'.a p.2) • (lineGaussian B).map (Prod.mk p))

lemma integral_label {F : (Fin S.n × Fin S'.n) × ℝ → ℝ} (m : Measurable F)
    (int : ∀ p, Integrable (fun g => F (p, g)) (lineGaussian B)) :
    Integrable F (labelMeasure B S S') ∧
      ∫ w, F w ∂labelMeasure B S S' = ∑ i, ∑ j, (S.a i * S'.a j) * ∫ g, F ((i, j), g) ∂lineGaussian B := by
  have one : ∀ p : Fin S.n × Fin S'.n, Integrable F ((lineGaussian B).map (Prod.mk p)) := fun p =>
    (integrable_map_measure m.aestronglyMeasurable measurable_prodMk_left.aemeasurable).2 (int p)
  have term : ∀ i j, Integrable F (ENNReal.ofReal (S.a i * S'.a j) • (lineGaussian B).map (Prod.mk (i, j))) :=
    fun i j => (one (i, j)).smul_measure ENNReal.ofReal_ne_top
  rw [label_eq H]
  refine ⟨integrable_finsetSum_measure.2 fun i _ => integrable_finsetSum_measure.2 fun j _ => term i j, ?_⟩
  rw [integral_finsetSum_measure fun i _ => integrable_finsetSum_measure.2 fun j _ => term i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure fun j _ => term i j]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_map measurable_prodMk_left.aemeasurable m.aestronglyMeasurable,
    ENNReal.toReal_ofReal (mul_pos (H.code.pos i) (H.code'.pos j)).le, smul_eq_mul]

/-- the product of the two array laws, through the labels -/
lemma law_prod : S.law.prod S'.law = (∑ i, ∑ j, ENNReal.ofReal (S.a i * S'.a j) • Measure.dirac (i, j)).map
    (fun p : Fin S.n × Fin S'.n => (S.x p.1, S'.x p.2)) := by
  have m : Measurable fun p : Fin S.n × Fin S'.n => (S.x p.1, S'.x p.2) := measurable_of_countable _
  have fin : IsFiniteMeasure S.law := by
    unfold SiteArray.law
    exact ⟨by
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have fin' : IsFiniteMeasure S'.law := by
    unfold SiteArray.law
    exact ⟨by
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply m (hs.prod ht)]
  simp only [SiteArray.law, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ ht]
  rw [Finset.sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete), ENNReal.ofReal_mul (H.code.pos i).le]
  have : Set.indicator ((fun p : Fin S.n × Fin S'.n => (S.x p.1, S'.x p.2)) ⁻¹' (s ×ˢ t))
      (1 : Fin S.n × Fin S'.n → ℝ≥0∞) (i, j)
      = s.indicator 1 (S.x i) * t.indicator 1 (S'.x j) := by
    classical
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_prod, Pi.one_apply]
    by_cases h1 : S.x i ∈ s <;> by_cases h2 : S'.x j ∈ t <;> simp [h1, h2]
  rw [this]; ring

/-- at `ρ = 0` the mixture law is the product of the two arrays and the line Gaussian -/
lemma mixLaw_zero : mixLaw B h S S' 0
    = ((S.law.prod S'.law).prod (lineGaussian B)).map (fun w => joint w.1.1 w.1.2 w.2) := by
  have m : Measurable fun p : Fin S.n × Fin S'.n => (S.x p.1, S'.x p.2) := measurable_of_countable _
  have mj : Measurable fun w : (Blk J e × Blk J e') × ℝ => joint w.1.1 w.1.2 w.2 := by
    unfold joint joinE
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun s => ?_)
    rcases s with (s | s) | u
    · exact ((measurable_pi_apply s).comp (WithLp.measurable_ofLp 2 _)).comp (measurable_fst.comp measurable_fst)
    · exact ((measurable_pi_apply s).comp (WithLp.measurable_ofLp 2 _)).comp (measurable_snd.comp measurable_fst)
    · exact measurable_snd
  have fin : IsFiniteMeasure (∑ i, ∑ j, ENNReal.ofReal (S.a i * S'.a j) • Measure.dirac (i, j)) :=
    ⟨by
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have prod : (S.law.prod S'.law).prod (lineGaussian B)
      = (labelMeasure B S S').map (Prod.map (fun p : Fin S.n × Fin S'.n => (S.x p.1, S'.x p.2)) id) := by
    rw [law_prod H]
    conv_lhs => rw [← Measure.map_id (μ := lineGaussian B)]
    exact Measure.map_prod_map _ _ m measurable_id
  rw [prod, Measure.map_map mj (m.prodMap measurable_id), mixLaw]
  congr 1
  funext w
  have : mixY h S S' 0 w = w.2 := by simp [mixY]
  change joint (S.x w.1.1) (S'.x w.1.2) (mixY h S S' 0 w) = joint (S.x w.1.1) (S'.x w.1.2) w.2
  rw [this]

end pair

end SGF.CodePair
