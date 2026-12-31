module

public import SinkhornGradientFlow.Independent.PairMoments

/-! # Lemma `ng:lem:code-moments` (line 16514): the exact moment identities -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal InnerProductSpace Nat

noncomputable section

namespace SGF.CodePair

/-! ## the joint moments -/

section joint

variable {J e e' : ℕ} [NeZero J]

/-- the three parts of a multi-index of the ambient space -/
def a1 (α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ) : (Fin (J - 1) ⊕ Fin e) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => α (.inl (.inl s))

def a2 (α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ) : (Fin (J - 1) ⊕ Fin e') →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => α (.inl (.inr s))

def a3 (α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ) : ℕ := α (.inr ())

lemma degree_parts (α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ) :
    α.degree = (a1 α).degree + (a2 α).degree + a3 α := by
  simp only [Finsupp.degree_eq_sum, Fintype.sum_sum_type, Finset.univ_unique, sum_singleton]
  rfl

lemma monomial_joint (α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ)
    (x : Blk J e) (y : Blk J e') (H : ℝ) :
    monomialAt α (joint x y H) = monomialAt (a1 α) x * monomialAt (a2 α) y * H ^ a3 α := by
  rw [monomialAt, Fintype.prod_sum_type, Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) rfl (Fintype.prod_unique _)

variable {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ} {S : SiteArray J e}
  {S' : SiteArray J e'} (H : IsCodePair v B η h S S')

include H

lemma measurable_joint_mix (ρ : ℝ) :
    Measurable fun w : (Fin S.n × Fin S'.n) × ℝ => joint (S.x w.1.1) (S'.x w.1.2) (mixY h S S' ρ w) := by
  refine measurable_from_prod_countable_right fun p => ?_
  unfold joint joinE mixY
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun s => ?_)
  rcases s with s | u
  · change Measurable fun _ : ℝ => joinE (S.x p.1) (S'.x p.2) s
    exact measurable_const
  · change Measurable fun g : ℝ => ρ * nodeF h S S' p + √(1 - ρ ^ 2) * g
    exact measurable_const.add (measurable_const.mul measurable_id)

/-- a raw moment of `μ_ρ` -/
lemma rawMoment_mix (ρ : ℝ) (α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ) :
    rawMoment (mixLaw B h S S' ρ) α = ∑ c : ZMod J, ∑ d : ZMod J,
      Mc S c (a1 α) * Mc S' d (a2 α) * phi B ρ (h (c + d)) (a3 α) := by
  have mm : Measurable fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') => monomialAt α z := by
    unfold monomialAt; fun_prop
  set F : (Fin S.n × Fin S'.n) × ℝ → ℝ := fun w =>
    monomialAt α (joint (S.x w.1.1) (S'.x w.1.2) (mixY h S S' ρ w)) with hF
  have mF : Measurable F := mm.comp (measurable_joint_mix H ρ)
  have eF : ∀ (i : Fin S.n) (j : Fin S'.n) (g : ℝ), F ((i, j), g)
      = monomialAt (a1 α) (S.x i) * monomialAt (a2 α) (S'.x j)
        * (ρ * h (S.c i + S'.c j) + √(1 - ρ ^ 2) * g) ^ a3 α := fun i j g => by
    rw [hF]; exact monomial_joint α _ _ _
  have int : ∀ p, Integrable (fun g => F (p, g)) (lineGaussian B) := fun ⟨i, j⟩ => by
    simp only [eF]
    exact (integrable_phi B _ _ _).const_mul _
  rw [rawMoment, mixLaw, integral_map (measurable_joint_mix H ρ).aemeasurable mm.aestronglyMeasurable]
  change ∫ w, F w ∂labelMeasure B S S' = _
  rw [(integral_label H mF int).2]
  have val : ∀ i j, (S.a i * S'.a j) * ∫ g, F ((i, j), g) ∂lineGaussian B
      = (S.a i * monomialAt (a1 α) (S.x i)) * (S'.a j * monomialAt (a2 α) (S'.x j))
        * phi B ρ (h (S.c i + S'.c j)) (a3 α) := fun i j => by
    simp only [eF]
    rw [integral_const_mul, phi]; ring
  simp only [val, Mc]
  have regroup : ∀ (f : Fin S.n → ℝ) (g : Fin S'.n → ℝ) (K : ZMod J → ZMod J → ℝ),
      ∑ i, ∑ j, f i * g j * K (S.c i) (S'.c j)
        = ∑ c : ZMod J, ∑ d : ZMod J, (∑ i, if S.c i = c then f i else 0)
          * (∑ j, if S'.c j = d then g j else 0) * K c d := by
    intro f g K
    symm
    calc ∑ c : ZMod J, ∑ d : ZMod J, (∑ i, if S.c i = c then f i else 0)
          * (∑ j, if S'.c j = d then g j else 0) * K c d
        = ∑ c : ZMod J, ∑ d : ZMod J, ∑ i, ∑ j,
            (if S.c i = c then (if S'.c j = d then f i * g j * K c d else 0) else 0) := by
          refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
          rw [sum_mul_sum, sum_mul]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ = ∑ i, ∑ j, ∑ c : ZMod J, ∑ d : ZMod J,
            (if S.c i = c then (if S'.c j = d then f i * g j * K c d else 0) else 0) := by
          rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
      _ = ∑ i, ∑ j, f i * g j * K (S.c i) (S'.c j) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          rw [sum_eq_single (S.c i) (fun c _ hc => sum_eq_zero fun d _ => if_neg (Ne.symm hc))
            (fun h => absurd (Finset.mem_univ _) h)]
          simp only [if_true, sum_ite_eq, Finset.mem_univ]
  exact regroup (fun i => S.a i * monomialAt (a1 α) (S.x i)) (fun j => S'.a j * monomialAt (a2 α) (S'.x j))
    fun c d => phi B ρ (h (c + d)) (a3 α)

/-- **the displayed identity of the proof**: the moment minus the product moment is carried by the group
defects -/
theorem joint_moment_sub {ρ : ℝ} (ρ1 : ρ ^ 2 ≤ 1)
    (α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ) (l : a3 α ≤ 120) :
    rawMoment (mixLaw B h S S' ρ) α - mT S (a1 α) * mT S' (a2 α) * gB B (a3 α)
      = ((J : ℝ) ^ 2)⁻¹ * ∑ c : ZMod J, ∑ d : ZMod J,
          S.groupDefect c (a1 α) * S'.groupDefect d (a2 α) * phi B ρ (h (c + d)) (a3 α) := by
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  set f : ZMod J → ℝ := fun s => phi B ρ (h s) (a3 α) with hf
  have mm : (J : ℝ)⁻¹ * ∑ s, f s = gB B (a3 α) := mix_moment H.nodes ρ1 l
  have shiftl : ∀ c : ZMod J, ∑ d, f (c + d) = ∑ s, f s := fun c => Equiv.sum_comp (Equiv.addLeft c) f
  have shiftr : ∀ d : ZMod J, ∑ c, f (c + d) = ∑ s, f s := fun d => Equiv.sum_comp (Equiv.addRight d) f
  set m := mT S (a1 α)
  set m' := mT S' (a2 α)
  set D : ZMod J → ℝ := fun c => S.groupDefect c (a1 α)
  set D' : ZMod J → ℝ := fun d => S'.groupDefect d (a2 α)
  have D0 : ∑ c, D c = 0 := sum_defect _
  have D0' : ∑ d, D' d = 0 := sum_defect _
  have expand : ∀ c d : ZMod J, Mc S c (a1 α) * Mc S' d (a2 α) * f (c + d)
      = ((J : ℝ) ^ 2)⁻¹ * (m * m' * f (c + d) + m * (D' d * f (c + d)) + m' * (D c * f (c + d))
          + D c * D' d * f (c + d)) := fun c d => by
    rw [Mc_eq, Mc_eq]
    change (J : ℝ)⁻¹ * (m + D c) * ((J : ℝ)⁻¹ * (m' + D' d)) * f (c + d) = _
    rw [← inv_pow]; ring
  have t1 : ∑ c : ZMod J, ∑ d : ZMod J, m * m' * f (c + d) = m * m' * ((J : ℝ) * ∑ s, f s) := by
    simp_rw [← mul_sum, shiftl]
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have t2 : ∑ c : ZMod J, ∑ d : ZMod J, m * (D' d * f (c + d)) = 0 := by
    rw [sum_comm]
    simp_rw [← mul_sum, shiftr]
    rw [← sum_mul, D0', zero_mul, mul_zero]
  have t3 : ∑ c : ZMod J, ∑ d : ZMod J, m' * (D c * f (c + d)) = 0 := by
    simp_rw [← mul_sum, shiftl]
    rw [← sum_mul, D0, zero_mul, mul_zero]
  rw [rawMoment_mix H]
  change ∑ c : ZMod J, ∑ d : ZMod J, Mc S c (a1 α) * Mc S' d (a2 α) * f (c + d) - _ = _
  simp_rw [expand, ← mul_sum, sum_add_distrib]
  rw [t1, t2, t3, ← mm, add_zero, add_zero]
  change _ = ((J : ℝ) ^ 2)⁻¹ * ∑ c : ZMod J, ∑ d : ZMod J, D c * D' d * f (c + d)
  field_simp
  ring

/-- `D_{ab}` through the node table -/
lemma codeD_eq (a b : Fin (J - 1)) : codeD v η h S S' a b
    = η ^ 2 * ((J : ℝ) ^ 2)⁻¹ * ∑ c : ZMod J, ∑ d : ZMod J, h (c + d) * v c a * v d b := by
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  have r := rawMoment_mix (B := B) H 1 0
  have z1 : a1 (0 : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ) = 0 :=
    Finsupp.ext fun _ => rfl
  have W : ∀ (c : ZMod J), ∑ i, (if S.c i = c then S.a i else 0) = (J : ℝ)⁻¹ := fun c => by
    have := Mc_zero H.code c
    simpa [Mc, monomialAt] using this
  have W' : ∀ (d : ZMod J), ∑ j, (if S'.c j = d then S'.a j else 0) = (J : ℝ)⁻¹ := fun d => by
    have := Mc_zero H.code' d
    simpa [Mc, monomialAt] using this
  have inner : ∀ (F : ZMod J → ℝ), ∑ j, S'.a j * F (S'.c j) = (J : ℝ)⁻¹ * ∑ d, F d := by
    intro F
    rw [mul_sum, ← sum_group (S := S') fun j => S'.a j * F (S'.c j)]
    refine sum_congr rfl fun d _ => ?_
    rw [← W' d, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [hj]
    · rw [zero_mul]
  have outer : ∀ (F : ZMod J → ℝ), ∑ i, S.a i * F (S.c i) = (J : ℝ)⁻¹ * ∑ c, F c := by
    intro F
    rw [mul_sum, ← sum_group (S := S) fun i => S.a i * F (S.c i)]
    refine sum_congr rfl fun c _ => ?_
    rw [← W c, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [hi]
    · rw [zero_mul]
  have step : ∀ i, ∑ j, S.a i * S'.a j * (nodeF h S S' (i, j) * v (S.c i) a * v (S'.c j) b)
      = S.a i * ((J : ℝ)⁻¹ * ∑ d, h (S.c i + d) * v (S.c i) a * v d b) := fun i => by
    rw [← inner fun d => h (S.c i + d) * v (S.c i) a * v d b, mul_sum]
    exact sum_congr rfl fun j _ => by rw [nodeF]; ring
  rw [codeD]
  simp only [step]
  rw [outer fun c => (J : ℝ)⁻¹ * ∑ d, h (c + d) * v c a * v d b, ← mul_sum, ← inv_pow]
  ring

end joint

end SGF.CodePair

namespace SGF

open CodePair

variable {J e e' : ℕ} [NeZero J]

/-- **the signal** (ng:eq:code-signal) -/
theorem code_signal {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ} {S : SiteArray J e}
    {S' : SiteArray J e'} (H : IsCodePair v B η h S S') (i : Fin S.n) (j : Fin S'.n) :
    ((24 ! : ℝ) ^ 2)⁻¹ * ∑ a, ∑ b, codeD v η h S S' a b * hermite24 (S.x i (.inl a)) *
      hermite24 (S'.x j (.inl b)) = η ^ 4 / (24 ! : ℝ) ^ 2 * nodeF h S S' (i, j) := by
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  have h0 : ∑ s, h s = 0 := by
    have m : (J : ℝ)⁻¹ * ∑ s, h s ^ 1 = gB B 1 := H.nodes.moments 1 (by norm_num)
    rw [gB_one] at m
    simp only [pow_one] at m
    exact (mul_eq_zero.1 m).resolve_left (inv_ne_zero J0)
  have shiftl : ∀ c : ZMod J, ∑ d, h (c + d) = 0 := fun c => (Equiv.sum_comp (Equiv.addLeft c) h).trans h0
  have shiftr : ∀ d : ZMod J, ∑ c, h (c + d) = 0 := fun d => (Equiv.sum_comp (Equiv.addRight d) h).trans h0
  have gram : ∀ c c' : ZMod J, ∑ a, v c a * v c' a = J * (if c = c' then 1 else 0) - 1 := fun c c' => by
    have := H.frame c c'
    rw [PiLp.inner_apply] at this
    rw [← this]
    exact sum_congr rfl fun a _ => mul_comm _ _
  set c₀ := S.c i
  set d₀ := S'.c j
  have key : ∑ a, ∑ b, codeD v η h S S' a b * (η * v c₀ a) * (η * v d₀ b)
      = η ^ 4 * h (c₀ + d₀) := by
    have swap : ∑ a, ∑ b, (∑ c : ZMod J, ∑ d : ZMod J, h (c + d) * v c a * v d b) * (v c₀ a * v d₀ b)
        = ∑ c : ZMod J, ∑ d : ZMod J, h (c + d) * (∑ a, v c a * v c₀ a) * (∑ b, v d b * v d₀ b) := by
      simp only [sum_mul]
      rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_assoc, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    have val : ∑ c : ZMod J, ∑ d : ZMod J, h (c + d) * (J * (if c = c₀ then 1 else 0) - 1)
        * (J * (if d = d₀ then 1 else 0) - 1) = (J : ℝ) ^ 2 * h (c₀ + d₀) := by
      have inner : ∀ c : ZMod J, ∑ d : ZMod J, h (c + d) * (J * (if c = c₀ then 1 else 0) - 1)
          * (J * (if d = d₀ then 1 else 0) - 1)
          = (J * (if c = c₀ then 1 else 0) - 1) * (J * h (c + d₀)) := by
        intro c
        have : ∀ d : ZMod J, h (c + d) * (J * (if c = c₀ then 1 else 0) - 1) * (J * (if d = d₀ then 1 else 0) - 1)
            = (J * (if c = c₀ then 1 else 0) - 1) * ((if d = d₀ then J * h (c + d) else 0) - h (c + d)) :=
          fun d => by split_ifs <;> ring
        rw [sum_congr rfl fun d _ => this d, ← mul_sum, sum_sub_distrib, sum_ite_eq' univ d₀,
          if_pos (Finset.mem_univ _), shiftl, sub_zero]
      rw [sum_congr rfl fun c _ => inner c]
      have : ∀ c : ZMod J, (J * (if c = c₀ then 1 else 0) - 1) * (J * h (c + d₀))
          = (if c = c₀ then (J : ℝ) ^ 2 * h (c + d₀) else 0) - J * h (c + d₀) := fun c => by
        split_ifs <;> ring
      rw [sum_congr rfl fun c _ => this c, sum_sub_distrib, sum_ite_eq' univ c₀, if_pos (Finset.mem_univ _),
        ← mul_sum, shiftr, mul_zero, sub_zero]
    have pull : ∀ a b, codeD v η h S S' a b * (η * v c₀ a) * (η * v d₀ b)
        = η ^ 4 * ((J : ℝ) ^ 2)⁻¹ * ((∑ c : ZMod J, ∑ d : ZMod J, h (c + d) * v c a * v d b)
            * (v c₀ a * v d₀ b)) := fun a b => by
      rw [codeD_eq H]; ring
    simp only [pull, ← mul_sum]
    rw [swap]
    simp only [gram]
    rw [val]
    field_simp
  have her : ∀ a, hermite24 (S.x i (.inl a)) = η * v c₀ a := fun a => H.code.hermite i a
  have her' : ∀ b, hermite24 (S'.x j (.inl b)) = η * v d₀ b := fun b => H.code'.hermite j b
  simp only [her, her']
  rw [key, nodeF]
  ring

/-- **Lemma C.6** (`ng:lem:code-moments`) -/
theorem code_moments {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ} {S : SiteArray J e} {S' : SiteArray J e'}
    (H : IsCodePair v B η h S S') :
    mixLaw B h S S' 0 = ((S.law.prod S'.law).prod (lineGaussian B)).map (fun w => joint w.1.1 w.1.2 w.2) ∧
    (∀ ρ ∈ Icc (0 : ℝ) 1,
      (∀ a b, rawMoment (mixLaw B h S S' ρ) (specialIndex e e' a b) -
        rawMoment (mixLaw B h S S' 0) (specialIndex e e' a b) = ρ * codeD v η h S S' a b) ∧
      ∀ α, Finsupp.degree α ≤ 49 → (∀ a b, α ≠ specialIndex e e' a b) →
        rawMoment (mixLaw B h S S' ρ) α - rawMoment (mixLaw B h S S' 0) α = 0) ∧
    ∀ i j, ((24 ! : ℝ) ^ 2)⁻¹ * ∑ a, ∑ b, codeD v η h S S' a b * hermite24 (S.x i (.inl a)) *
      hermite24 (S'.x j (.inl b)) = η ^ 4 / (24 ! : ℝ) ^ 2 * nodeF h S S' (i, j) := by
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  refine ⟨mixLaw_zero H, fun ρ hρ => ?_, fun i j => code_signal H i j⟩
  have ρ1 : ρ ^ 2 ≤ 1 := by
    have h1 := hρ.1
    have h2 := hρ.2
    nlinarith
  -- the difference of the moments
  have diff : ∀ α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ, a3 α ≤ 120 →
      rawMoment (mixLaw B h S S' ρ) α - rawMoment (mixLaw B h S S' 0) α
      = ((J : ℝ) ^ 2)⁻¹ * ∑ c : ZMod J, ∑ d : ZMod J, S.groupDefect c (a1 α) * S'.groupDefect d (a2 α)
          * (phi B ρ (h (c + d)) (a3 α) - phi B 0 (h (c + d)) (a3 α)) := by
    intro α l
    have a := joint_moment_sub H ρ1 α l
    have b := joint_moment_sub H (ρ := 0) (by norm_num) α l
    simp only [mul_sub, sum_sub_distrib]
    linarith
  refine ⟨fun a b => ?_, fun α deg ne => ?_⟩
  · have e1 : a1 (specialIndex e e' a b) = Finsupp.single (.inl a) 24 := by
      classical
      refine Finsupp.ext fun s => ?_
      change (specialIndex e e' a b) (.inl (.inl s)) = _
      simp [specialIndex, Finsupp.single_apply]
    have e2 : a2 (specialIndex e e' a b) = Finsupp.single (.inl b) 24 := by
      classical
      refine Finsupp.ext fun s => ?_
      change (specialIndex e e' a b) (.inl (.inr s)) = _
      simp [specialIndex, Finsupp.single_apply]
    have e3 : a3 (specialIndex e e' a b) = 1 := by
      classical
      change (specialIndex e e' a b) (.inr ()) = 1
      simp [specialIndex, Finsupp.single_apply]
    rw [diff _ (by rw [e3]; norm_num), e1, e2, e3, codeD_eq H]
    have term : ∀ c d : ZMod J, S.groupDefect c (Finsupp.single (.inl a) 24)
        * S'.groupDefect d (Finsupp.single (.inl b) 24) * (phi B ρ (h (c + d)) 1 - phi B 0 (h (c + d)) 1)
        = ρ * η ^ 2 * (h (c + d) * v c a * v d b) := fun c d => by
      rw [H.code.group_special, H.code'.group_special, phi_one, phi_one]; ring
    simp only [term, ← mul_sum]
    ring
  · have l : a3 α ≤ 120 := by
      have := degree_parts α
      omega
    rw [diff α l]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun c _ => sum_eq_zero fun d _ => ?_)
    by_contra nz
    have n1 := left_ne_zero_of_mul (left_ne_zero_of_mul nz)
    have n2 := right_ne_zero_of_mul (left_ne_zero_of_mul nz)
    have n3 := right_ne_zero_of_mul nz
    have d1 := defect_ne_zero H.code n1
    have d2 := defect_ne_zero H.code' n2
    have l0 : a3 α ≠ 0 := fun h0 => n3 (by rw [h0, phi_zero_deg, phi_zero_deg, sub_self])
    have tot := degree_parts α
    obtain ⟨b1, h1⟩ := d1.2 (by have := d2.1; omega)
    obtain ⟨b2, h2⟩ := d2.2 (by have := d1.1; omega)
    have l1 : a3 α = 1 := by
      have := d1.1
      have := d2.1
      omega
    refine ne b1 b2 (Finsupp.ext fun s => ?_)
    classical
    rcases s with (s | s) | u
    · have := DFunLike.congr_fun h1 s
      change α (.inl (.inl s)) = _ at this
      rw [this]; simp [specialIndex, Finsupp.single_apply]
    · have := DFunLike.congr_fun h2 s
      change α (.inl (.inr s)) = _ at this
      rw [this]; simp [specialIndex, Finsupp.single_apply]
    · change a3 α = _
      rw [l1]; simp [specialIndex, Finsupp.single_apply]

end SGF
