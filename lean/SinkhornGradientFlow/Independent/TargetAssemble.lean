module

public import SinkhornGradientFlow.Independent.TargetProps

/-! # Lemma `ng:lem:code-target` (line 16571): the properties of `p_t = (1 + R) p_t^0` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal ContDiff InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Target

open SGF.CodePair

variable {J e e' : ℕ} [NeZero J]

/-- the multi-index `24 e_a` -/
def a24 (e : ℕ) (a : Fin (J - 1)) : Ex (Fin (J - 1) ⊕ Fin e) :=
  ⟨Pi.single (.inl a) 24, by
    rw [sum_eq_single (.inl a) (fun b _ h => by rw [Pi.single_eq_of_ne h]; rfl)
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    rfl⟩

lemma ex_a24 (e : ℕ) (a : Fin (J - 1)) : ex (a24 e a) = fun s => if s = .inl a then 24 else 0 := by
  funext s
  unfold ex a24
  by_cases h : s = .inl a
  · subst h; simp
  · simp [h]

lemma deg_a24 (e : ℕ) (a : Fin (J - 1)) : ∑ s, ex (a24 (J := J) e a) s = 24 := by
  rw [ex_a24, sum_ite_eq' univ, if_pos (Finset.mem_univ _)]

/-- `f_a` for one block: the pairing with a monomial of degree at most `24` -/
structure Dual {σ : Type} [Fintype σ] [DecidableEq σ] (μ : Measure (EuclideanSpace ℝ σ)) (α₀ : Ex σ)
    (g : Ex σ → ℝ) : Prop where
  odd : ∀ α, Odd (∑ s, ex α s) → g α = 0
  pair : ∀ β : Ex σ, ∫ x, mon (ex β) x * (pol g x * wt x) ∂μ = if β = α₀ then 1 else 0

lemma Dual.pair_mon {σ : Type} [Fintype σ] [DecidableEq σ] {μ : Measure (EuclideanSpace ℝ σ)} {α₀ : Ex σ}
    {g : Ex σ → ℝ} (D : Dual μ α₀ g) (m : σ → ℕ) (le : ∑ s, m s ≤ 24) :
    ∫ x, mon m x * (pol g x * wt x) ∂μ = if m = ex α₀ then 1 else 0 := by
  have lt : ∀ s, m s < 25 := fun s => by
    have := single_le_sum (fun s _ => Nat.zero_le (m s)) (Finset.mem_univ s)
    omega
  set β : Ex σ := ⟨fun s => ⟨m s, lt s⟩, le⟩ with hβ
  have e : ex β = m := rfl
  rw [← e, D.pair]
  refine if_congr ⟨fun h => by rw [h], fun h => ?_⟩ rfl rfl
  exact Subtype.ext (funext fun s => Fin.ext (congrFun h s))

lemma joint_eta {σ₁ σ₂ : Type} (z : Joint σ₁ σ₂) : joint (blockOne z) (blockTwo z) (lastCoord z) = z := by
  refine PiLp.ext fun s => ?_
  rcases s with (s | s) | u <;> rfl

lemma monomial_split (α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ)
    (z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) :
    monomialAt α z = mon (a1 α) (blockOne z) * mon (a2 α) (blockTwo z) * lastCoord z ^ a3 α := by
  conv_lhs => rw [← joint_eta z]
  rw [monomial_joint]
  rfl

lemma inner_mon {σ : Type} [Fintype σ] [DecidableEq σ] (u x : EuclideanSpace ℝ σ) :
    ⟪x, u⟫ = ∑ s, u s * mon (Pi.single s 1) x := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun s _ => ?_
  have : mon (Pi.single s 1) x = x s := by
    rw [mon, prod_eq_single s (fun b _ h => by rw [Pi.single_eq_of_ne h, pow_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, pow_one]
  rw [this]
  rfl

lemma integrable_lin {σ : Type} [Fintype σ] [DecidableEq σ] {μ : Measure (EuclideanSpace ℝ σ)}
    (ok : ∀ m : σ → ℕ, Integrable (mon m) μ) (u : EuclideanSpace ℝ σ) : Integrable (fun x => ⟪x, u⟫) μ := by
  simp only [inner_mon u]
  exact integrable_finsetSum _ fun s _ => (ok _).const_mul _

/-- `∫ ⟨x, u⟩ f_a dp = 0` -/
lemma pair_lin {σ : Type} [Fintype σ] [DecidableEq σ] {μ : Measure (EuclideanSpace ℝ σ)} {α₀ : Ex σ}
    {g : Ex σ → ℝ} (D : Dual μ α₀ g) (ok : ∀ m : σ → ℕ, Integrable (mon m) μ) (d : ∑ s, ex α₀ s = 24)
    (u : EuclideanSpace ℝ σ) : ∫ x, ⟪x, u⟫ * (pol g x * wt x) ∂μ = 0 := by
  have it : ∀ s, Integrable (fun x => u s * mon (Pi.single s 1) x * (pol g x * wt x)) μ := fun s => by
    obtain ⟨C, hC⟩ := bdd_pol_wt g
    exact ((ok _).const_mul _).mul_bdd (c := C) (continuous_pol_wt _).aestronglyMeasurable (.of_forall hC)
  simp only [inner_mon u, sum_mul]
  rw [integral_finsetSum _ fun s _ => it s]
  refine sum_eq_zero fun s _ => ?_
  have deg : ∑ t, (Pi.single s 1 : σ → ℕ) t = 1 := by
    rw [sum_eq_single s (fun b _ h => by rw [Pi.single_eq_of_ne h])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  have z : ∫ x, mon (Pi.single s 1) x * (pol g x * wt x) ∂μ = 0 := by
    rw [D.pair_mon _ (by rw [deg]; norm_num), if_neg]
    intro h
    have := congrArg (fun f : σ → ℕ => ∑ t, f t) h
    simp only [deg, d] at this
    exact absurd this (by norm_num)
  simp only [mul_assoc]
  rw [integral_const_mul, z, mul_zero]

variable {μ₁ : Measure (Blk J e)} {μ₂ : Measure (Blk J e')} {c₀ c₀' : ℝ} {B : ℝ}
  {D : Fin (J - 1) → Fin (J - 1) → ℝ} {g₁ : Fin (J - 1) → Ex (Fin (J - 1) ⊕ Fin e) → ℝ}
  {g₂ : Fin (J - 1) → Ex (Fin (J - 1) ⊕ Fin e') → ℝ}

/-- the constant `2 / ∫ H² e^{-H²}`: the text's `2 b(H) = κ H e^{-H²}` -/
def kap (B : ℝ) : ℝ := 2 / Nb B

/-- the coefficients of `R` -/
abbrev cR (B : ℝ) (D : Fin (J - 1) → Fin (J - 1) → ℝ) (g₁ : Fin (J - 1) → Ex (Fin (J - 1) ⊕ Fin e) → ℝ)
    (g₂ : Fin (J - 1) → Ex (Fin (J - 1) ⊕ Fin e') → ℝ) := cq D g₁ g₂ (kap B)

variable [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
  (ok₁ : BlockOK μ₁ c₀) (ok₂ : BlockOK μ₂ c₀') (D₁ : ∀ a, Dual μ₁ (a24 e a) (g₁ a))
  (D₂ : ∀ a, Dual μ₂ (a24 e' a) (g₂ a)) (small : ∀ z, |Rf (cR B D g₁ g₂) z| ≤ 1 / 2)

include ok₁ ok₂ small

/-- the master formula for products of monomials and a function of `H` -/
lemma master_mon (m₁ : (Fin (J - 1) ⊕ Fin e) → ℕ) (m₂ : (Fin (J - 1) ⊕ Fin e') → ℕ) {h : ℝ → ℝ}
    (mh : Measurable h) (ih : Integrable h (lineGaussian B)) :
    ∫ z, mon m₁ (blockOne z) * mon m₂ (blockTwo z) * h (lastCoord z) ∂mu μ₁ μ₂ B (cR B D g₁ g₂)
      = (∫ x, mon m₁ x ∂μ₁) * (∫ y, mon m₂ y ∂μ₂) * (∫ H, h H ∂lineGaussian B)
        + ∑ p : Fin (J - 1) × Fin (J - 1), kap B * D p.1 p.2 * ((∫ x, mon m₁ x * (pol (g₁ p.1) x * wt x) ∂μ₁)
          * (∫ y, mon m₂ y * (pol (g₂ p.2) y * wt y) ∂μ₂) * ∫ H, h H * hb H ∂lineGaussian B) :=
  master D g₁ g₂ (kap B) small (continuous_mon m₁).measurable (continuous_mon m₂).measurable mh
    (ok₁.int m₁) (ok₂.int m₂) ih

include D₁ D₂

omit ok₁ ok₂ D₂ in
/-- `∫ f_a dp = 0` -/
lemma pair_one (a : Fin (J - 1)) : ∫ x, pol (g₁ a) x * wt x ∂μ₁ = 0 := by
  have := (D₁ a).pair_mon 0 (by simp)
  simp only [mon, Pi.zero_apply, pow_zero, prod_const_one, one_mul] at this
  rw [this, if_neg]
  intro h
  have := congrArg (fun f => ∑ s, f s) h
  simp only [Pi.zero_apply, sum_const_zero] at this
  rw [deg_a24] at this
  exact absurd this (by norm_num)

/-- the two marginals: only the `p^0` part is seen by a product with a factor independent of one block -/
lemma master_left {F : Blk J e → ℝ} {G : Blk J e' → ℝ} {h : ℝ → ℝ} (mF : Measurable F) (mG : Measurable G)
    (mh : Measurable h) (iF : Integrable F μ₁) (iG : Integrable G μ₂) (ih : Integrable h (lineGaussian B))
    (zero : (∀ a, ∫ x, F x * (pol (g₁ a) x * wt x) ∂μ₁ = 0) ∨ (∀ a, ∫ y, G y * (pol (g₂ a) y * wt y) ∂μ₂ = 0)
      ∨ ∫ H, h H * hb H ∂lineGaussian B = 0) :
    ∫ z, F (blockOne z) * G (blockTwo z) * h (lastCoord z) ∂mu μ₁ μ₂ B (cR B D g₁ g₂)
      = (∫ x, F x ∂μ₁) * (∫ y, G y ∂μ₂) * (∫ H, h H ∂lineGaussian B) := by
  rw [master D g₁ g₂ (kap B) small mF mG mh iF iG ih, add_eq_left]
  refine sum_eq_zero fun p _ => ?_
  rcases zero with z | z | z <;> rw [z] <;> ring

omit ok₁ ok₂ D₁ D₂ in
lemma mu_le : mu μ₁ μ₂ B (cR B D g₁ g₂) ≤ ENNReal.ofReal (3 / 2) • (nu μ₁ μ₂ B).map Jm := by
  have mJ : Measurable (Jm : _ → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) :=
    (preserving_Jm (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).measurable
  rw [mu, ← Measure.map_smul, ← withDensity_const]
  refine Measure.map_mono (withDensity_mono (.of_forall fun w => ENNReal.ofReal_le_ofReal ?_)) mJ
  have := (abs_le.1 (small (Jm w))).2
  linarith
  exact mJ.aemeasurable

/-- `p_t` is a probability measure with finite second moment -/
lemma prob_mu (m1 : MemLp id 2 μ₁) (m2 : MemLp id 2 μ₂) :
    IsProbabilityMeasure (mu μ₁ μ₂ B (cR B D g₁ g₂)) ∧ MemLp id 2 (mu μ₁ μ₂ B (cR B D g₁ g₂)) := by
  have mJ : Measurable (Jm : _ → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) :=
    (preserving_Jm (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).measurable
  have le := mu_le (μ₁ := μ₁) (μ₂ := μ₂) small
  have : IsProbabilityMeasure (nu μ₁ μ₂ B) := by unfold nu; infer_instance
  have fin : IsFiniteMeasure (mu μ₁ μ₂ B (cR B D g₁ g₂)) := by
    have : IsFiniteMeasure (ENNReal.ofReal (3 / 2) • (nu μ₁ μ₂ B).map Jm :
        Measure (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    exact isFiniteMeasure_of_le _ le
  have mass : ∫ _, (1 : ℝ) ∂mu μ₁ μ₂ B (cR B D g₁ g₂) = 1 := by
    have := master_left (D := D) ok₁ ok₂ D₁ D₂ small (B := B) (F := fun _ => (1 : ℝ)) (G := fun _ => (1 : ℝ))
      (h := fun _ => (1 : ℝ)) measurable_const measurable_const measurable_const (integrable_const _)
      (integrable_const _) (integrable_const _)
      (.inl fun a => by simp only [one_mul]; exact pair_one D₁ small a)
    simpa using this
  refine ⟨⟨?_⟩, ?_⟩
  · rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at mass
    exact (ENNReal.toReal_eq_one_iff _).1 mass
  · have base : MemLp id 2 ((nu μ₁ μ₂ B).map (Jm : _ → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))) := by
      rw [memLp_map_measure_iff aestronglyMeasurable_id mJ.aemeasurable]
      refine (memLp_two_iff_integrable_sq_norm (mJ.aestronglyMeasurable)).2 ?_
      have i1 : Integrable (fun x => ‖x‖ ^ 2) μ₁ := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 m1
      have i2 : Integrable (fun x => ‖x‖ ^ 2) μ₂ := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 m2
      have c1 : Integrable (fun _ => (1 : ℝ)) μ₁ := integrable_const _
      have c2 : Integrable (fun _ => (1 : ℝ)) μ₂ := integrable_const _
      have c3 : Integrable (fun _ => (1 : ℝ)) (lineGaussian B) := integrable_const _
      have sum := ((integrable_three i1 c2 c3).add (integrable_three c1 i2 c3)).add
        (integrable_three c1 c2 (integrable_pow_line B 2))
      refine sum.congr (.of_forall fun w => ?_)
      simp only [Pi.add_apply, mul_one, one_mul]
      rw [normSq_split]
      rfl
    exact base.of_measure_le_smul ENNReal.ofReal_ne_top le

end SGF.Target
