module

public import SinkhornGradientFlow.Independent.CodeTarget

/-! # Lemma `ng:lem:code-target` (lines 16643-16644): the vanishing of the low moments of `p_t - p_t⁰` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal ContDiff InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Target

open SGF.CodePair

variable {J e e' : ℕ} [NeZero J]

/-- **`∫ x^α (x')^β g(H) d(p_t - p_t⁰) = 0`** for `|α| + |β| ≤ 47` and bounded measurable `g`, for the density
`(1 + R) p_t⁰` with `R = Σ κ D_{ab} f_a(x) f_b(x') h(H)` built from the dual functions -/
lemma low_moments {p₁ : PTwo (Blk J e)} {p₂ : PTwo (Blk J e')} {r₁ : Blk J e → ℝ} {r₂ : Blk J e' → ℝ}
    {c₀ c₀' B : ℝ} {D : Fin (J - 1) → Fin (J - 1) → ℝ} {g₁ : Fin (J - 1) → Ex (Fin (J - 1) ⊕ Fin e) → ℝ}
    {g₂ : Fin (J - 1) → Ex (Fin (J - 1) ⊕ Fin e') → ℝ} [IsProbabilityMeasure p₁.meas] [IsProbabilityMeasure p₂.meas]
    (ok₁ : BlockOK p₁.meas c₀) (ok₂ : BlockOK p₂.meas c₀') (D₁ : ∀ a, Dual p₁.meas (a24 e a) (g₁ a))
    (D₂ : ∀ a, Dual p₂.meas (a24 e' a) (g₂ a))
    (small : ∀ z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'), |Rf (cR B D g₁ g₂) z| ≤ 1 / 2)
    {p : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))}
    (meas : p.meas = mu p₁.meas p₂.meas B (cR B D g₁ g₂))
    (m1 : Continuous r₁) (m2 : Continuous r₂) (pos1 : ∀ x, 0 < r₁ x) (pos2 : ∀ x, 0 < r₂ x) (B0 : 0 < B)
    (d1 : HasDensity p₁.meas r₁) (d2 : HasDensity p₂.meas r₂)
    (α : ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) →₀ ℕ) (deg : Finsupp.degree α ≤ 47) (g : ℝ → ℝ)
    (mg : Measurable g) (bg : ∃ K, ∀ H, |g H| ≤ K) :
    ∫ z, monomialAt α (blocks z) * g (lastCoord z) ∂p.meas =
      ∫ z, monomialAt α (blocks z) * g (lastCoord z) * (r₁ (blockOne z) * r₂ (blockTwo z) *
        gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z)) := by
  obtain ⟨K, hK⟩ := bg
  set β := α.mapDomain (Sum.inl : _ → ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) with hβ
  have hb0 : ∀ s, β (.inl s) = α s := fun s => Finsupp.mapDomain_apply_of_injective Sum.inl_injective α s
  have split : ∀ z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'),
      monomialAt α (blocks z) = SGF.Target.mon (a1 β) (blockOne z) * SGF.Target.mon (a2 β) (blockTwo z) := by
    intro z
    have a3z : a3 β = 0 := Finsupp.mapDomain_notin_range _ _ (by rintro ⟨x, hx⟩; exact Sum.inl_ne_inr hx)
    have h := monomial_split β z
    rw [a3z, pow_zero, mul_one] at h
    rw [← h]
    have m1 : monomialAt α (blocks z) = monomialAt β z := by
      change ∏ s, blocks z s ^ α s = ∏ s, z s ^ β s
      have z0 : β (.inr ()) = 0 := a3z
      rw [Fintype.prod_sum_type (fun s => z s ^ β s), Fintype.prod_unique (fun u : Unit => z (.inr u) ^ β (.inr u)),
        show β (.inr default) = 0 from z0, pow_zero, mul_one]
      exact prod_congr rfl fun s _ => by rw [hb0]; rfl
    exact m1
  have gi : Integrable g (lineGaussian B) := by
    refine Integrable.of_bound mg.aestronglyMeasurable K (.of_forall fun H => ?_)
    rw [Real.norm_eq_abs]; exact hK H
  have mon := master_mon (D := D) ok₁ ok₂ small (a1 β) (a2 β) mg gi
  have deg' : ∑ s, a1 β s + ∑ s, a2 β s ≤ 47 := by
    have h : Finsupp.degree α = ∑ s, a1 β s + ∑ s, a2 β s := by
      rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
      congr 1
      · exact sum_congr rfl fun s _ => (hb0 (.inl s)).symm
      · exact sum_congr rfl fun s _ => (hb0 (.inr s)).symm
    omega
  have corr : ∑ q : Fin (J - 1) × Fin (J - 1), kap B * D q.1 q.2 *
      ((∫ x, SGF.Target.mon (a1 β) x * (pol (g₁ q.1) x * wt x) ∂p₁.meas)
        * (∫ y, SGF.Target.mon (a2 β) y * (pol (g₂ q.2) y * wt y) ∂p₂.meas)
        * ∫ H, g H * hb H ∂lineGaussian B) = 0 := by
    refine sum_eq_zero fun q _ => ?_
    obtain ⟨x, y⟩ := q
    have key : (∫ z, SGF.Target.mon (a1 β) z * (pol (g₁ x) z * wt z) ∂p₁.meas) = 0 ∨
        (∫ z, SGF.Target.mon (a2 β) z * (pol (g₂ y) z * wt z) ∂p₂.meas) = 0 := by
      by_cases big : ∑ s, a1 β s < 24
      · refine .inl ?_
        rw [(D₁ x).pair_mon _ big.le, if_neg]
        intro h0
        rw [h0, deg_a24] at big
        exact lt_irrefl _ big
      · have small2 : ∑ s, a2 β s < 24 := by omega
        refine .inr ?_
        rw [(D₂ y).pair_mon _ small2.le, if_neg]
        intro h0
        rw [h0, deg_a24] at small2
        exact lt_irrefl _ small2
    rcases key with z | z <;> rw [z] <;> ring
  rw [corr, add_zero] at mon
  -- the product part is the integral against `p_t⁰`
  have m0 : ∫ z, monomialAt α (blocks z) * g (lastCoord z) * base r₁ r₂ B z
      = (∫ x, SGF.Target.mon (a1 β) x ∂p₁.meas) * (∫ y, SGF.Target.mon (a2 β) y ∂p₂.meas)
        * ∫ H, g H ∂lineGaussian B := by
    have mb : Measurable (base (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e') r₁ r₂ B) := by
      unfold base
      exact ((m1.measurable.comp (L1 (σ₁ := Fin (J - 1) ⊕ Fin e)
        (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous.measurable).mul (m2.measurable.comp
        (L2 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous.measurable)).mul
        ((measurable_gaussianPDFReal _ _).comp (L3 (σ₁ := Fin (J - 1) ⊕ Fin e)
          (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous.measurable)
    have bpos : ∀ z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'), 0 < base r₁ r₂ B z := fun z =>
      mul_pos (mul_pos (pos1 _) (pos2 _)) (gaussianPDFReal_pos _ _ _ (var_ne B0))
    have dmap := density_map (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e') (μ₁ := p₁.meas)
      (μ₂ := p₂.meas) (B := B) B0 m1.measurable m2.measurable pos1 pos2 d1 d2
      (fun _ => 1) measurable_const (fun _ => zero_le_one)
    simp only [ENNReal.ofReal_one, one_mul] at dmap
    rw [show (fun _ : (Blk J e × Blk J e') × ℝ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] at dmap
    have mm : Measurable fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') =>
        monomialAt α (blocks z) * g (lastCoord z) := by
      refine Measurable.mul ?_ (mg.comp (L3 (σ₁ := Fin (J - 1) ⊕ Fin e)
        (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous.measurable)
      simp only [split]
      exact ((continuous_mon (a1 β)).measurable.comp (L1 (σ₁ := Fin (J - 1) ⊕ Fin e)
        (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous.measurable).mul ((continuous_mon (a2 β)).measurable.comp
        (L2 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous.measurable)
    have w : ∫ z, monomialAt α (blocks z) * g (lastCoord z) * base r₁ r₂ B z
        = ∫ z, monomialAt α (blocks z) * g (lastCoord z)
            ∂(volume.withDensity fun z => ENNReal.ofReal (base r₁ r₂ B z)) := by
      rw [integral_withDensity_eq_integral_toReal_smul mb.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun z => ?_)
      change monomialAt α (blocks z) * g (lastCoord z) * base r₁ r₂ B z
        = (ENNReal.ofReal (base r₁ r₂ B z)).toReal • (monomialAt α (blocks z) * g (lastCoord z))
      rw [ENNReal.toReal_ofReal (bpos z).le, smul_eq_mul, mul_comm]
    have mJ : Measurable (Jm : _ → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) :=
      (preserving_Jm (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).measurable
    rw [w, ← dmap, integral_map mJ.aemeasurable mm.aestronglyMeasurable,
      ← integral_three (fun x => SGF.Target.mon (a1 β) x) (fun y => SGF.Target.mon (a2 β) y) g]
    refine integral_congr_ae (.of_forall fun q => ?_)
    change monomialAt α (blocks (Jm q)) * g (lastCoord (Jm q)) = _
    rw [split]
    rfl
  have lhs : ∫ z, monomialAt α (blocks z) * g (lastCoord z) ∂p.meas
      = ∫ z, SGF.Target.mon (a1 β) (blockOne z) * SGF.Target.mon (a2 β) (blockTwo z) * g (lastCoord z)
        ∂(mu p₁.meas p₂.meas B (cR B D g₁ g₂)) := by
    rw [meas]
    exact integral_congr_ae (.of_forall fun z => by simp only [split])
  rw [lhs, mon]
  exact m0.symm

end SGF.Target

namespace SGF

open SGF.CodePair SGF.Target

variable {J : ℕ} [NeZero J]

/-- **Lemma C.7 with the clause of lines 16643-16644**: `∫ x^α (x')^β g(H) d(p_t - p_t⁰) = 0` for `|α| + |β| ≤ 47`
and bounded measurable `g` -/
theorem code_target_cond (e e' : ℕ) (v : ZMod J → E (J - 1)) (B : ℝ) (h : ZMod J → ℝ) (δ c₀ : ℝ) (Ck : ℕ → ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 0.01) (hc₀ : 0 < c₀) :
    ∃ (C c₁ : ℝ) (Ck' : ℕ → ℝ) (η₀ : ℝ), 0 < c₁ ∧ 0 < η₀ ∧ ∀ η < η₀, ∀ (S : SiteArray J e) (S' : SiteArray J e'),
      IsCodePair v B η h S S' → ∀ θ₀ t₁ : ℝ, 0 < θ₀ → 0 < t₁ → ∀ p₁ r₁ p₂ r₂,
        IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁ → IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂ →
        ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → t < t₁ →
          ∃ p r, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C c₁ Ck' p r ∧
            ∀ α : ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) →₀ ℕ, Finsupp.degree α ≤ 47 →
              ∀ g : ℝ → ℝ, Measurable g → (∃ K, ∀ H, |g H| ≤ K) →
                ∫ z, monomialAt α (blocks z) * g (lastCoord z) ∂p.meas =
                  ∫ z, monomialAt α (blocks z) * g (lastCoord z) * (r₁ t (blockOne z) * r₂ t (blockTwo z) *
                    gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z)) := by
  obtain ⟨lam1, lam10, pd1⟩ := gram_gauss (σ := Fin (J - 1) ⊕ Fin e)
  obtain ⟨lam2, lam20, pd2⟩ := gram_gauss (σ := Fin (J - 1) ⊕ Fin e')
  have derivs : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : Qx (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') (Fin (J - 1)) → ℝ)
      (b : ℝ), (∀ q, |c q| ≤ b) → ∀ z, ‖iteratedFDeriv ℝ k (Rf c) z‖ ≤ b * M := fun k => Rf_derivs k
  choose M M0 hM using derivs
  set Mh := ∑ s, |h s| with hMh
  set Mv := ∑ c, ‖v c‖ with hMv
  have Mh0 : 0 ≤ Mh := sum_nonneg fun _ _ => abs_nonneg _
  have G1 : 0 ≤ (c₀ * lam1)⁻¹ := (inv_pos.2 (mul_pos hc₀ lam10)).le
  have G2 : 0 ≤ (c₀ * lam2)⁻¹ := (inv_pos.2 (mul_pos hc₀ lam20)).le
  obtain ⟨Kc, Kc0, hKc⟩ : ∃ Kc : ℝ, 0 ≤ Kc ∧ Kc = |kap B| * (Mh * Mv ^ 2) * (c₀ * lam1)⁻¹ * (c₀ * lam2)⁻¹ :=
    ⟨_, mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg Mh0 (sq_nonneg _))) G1) G2, rfl⟩
  obtain ⟨K, K_nn, hK⟩ : ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧ ∀ k, K k = Kc * M k :=
    ⟨fun k => Kc * M k, fun k => mul_nonneg Kc0 (M0 k), fun _ => rfl⟩
  have T0 : 0 < 2 * K 0 + 200 * K 2 + 400 * K 1 ^ 2 + 1 := by
    have := K_nn 0
    have := K_nn 2
    positivity
  refine ⟨2 * K 0 + 2 * K 1 + 2 * K 2 + 4 * K 1 ^ 2, 1 / 2, fun k => 2 + K k,
    min 1 (2 * K 0 + 200 * K 2 + 400 * K 1 ^ 2 + 1)⁻¹, by norm_num, lt_min one_pos (inv_pos.2 T0), ?_⟩
  intro η ηη S S' H θ₀ t₁ _ t10 p₁ r₁ p₂ r₂ F1 F2
  refine ⟨t₁, t10, fun t t0 _ tt => ?_⟩
  have ht : t ∈ Set.Ioo 0 t₁ := ⟨t0, tt⟩
  have η0 := H.eta_pos
  have η_1 : η ≤ 1 := (ηη.trans_le (min_le_left _ _)).le
  have ηT : η * (2 * K 0 + 200 * K 2 + 400 * K 1 ^ 2 + 1) ≤ 1 := by
    have := (ηη.trans_le (min_le_right _ _)).le
    rwa [← one_div, le_div_iff₀ T0] at this
  have sq_le : η ^ 2 ≤ η := by
    have := mul_le_mul_of_nonneg_left η_1 η0.le
    nlinarith
  have η2 : η ^ 2 ≤ 1 := sq_le.trans η_1
  have K0' : η ^ 2 * K 0 ≤ 1 / 2 := by
    have a := mul_le_mul_of_nonneg_right sq_le (K_nn 0)
    have b : 0 ≤ η * (200 * K 2 + 400 * K 1 ^ 2 + 1) := by
      have := K_nn 2
      exact mul_nonneg η0.le (by positivity)
    nlinarith
  have Ksm : (2 * K 2 + 4 * K 1 ^ 2) * η ^ 2 ≤ 0.01 := by
    have a : (2 * K 2 + 4 * K 1 ^ 2) * η ^ 2 ≤ (2 * K 2 + 4 * K 1 ^ 2) * η := by
      have := K_nn 2
      exact mul_le_mul_of_nonneg_left sq_le (by positivity)
    have b : 0 ≤ η * (2 * K 0 + 1) := by
      have := K_nn 0
      exact mul_nonneg η0.le (by positivity)
    nlinarith
  obtain ⟨ok1, -, -, -⟩ := block_facts F1 hc₀ ht
  obtain ⟨ok2, -, -, -⟩ := block_facts F2 hc₀ ht
  have ev : ∀ (f : ℕ) (a : Fin (J - 1)), Even (∑ s, ex (a24 (J := J) f a) s) := fun f a => by
    rw [deg_a24]; exact ⟨12, rfl⟩
  have du1 := fun a => exists_dual ok1 hc₀ lam10 pd1 (a24 e a) (ev e a)
  have du2 := fun a => exists_dual ok2 hc₀ lam20 pd2 (a24 e' a) (ev e' a)
  choose g1 b1 o1 q1 using du1
  choose g2 b2 o2 q2 using du2
  have D1 : ∀ a, Dual (p₁ t).meas (a24 e a) (g1 a) := fun a => ⟨o1 a, q1 a⟩
  have D2 : ∀ a, Dual (p₂ t).meas (a24 e' a) (g2 a) := fun a => ⟨o2 a, q2 a⟩
  have coef : ∀ q, |cR B (codeD v η h S S') g1 g2 q| ≤ η ^ 2 * Kc := by
    rintro ⟨⟨a, b⟩, α, β⟩
    have d := abs_codeD_le (h := h) H.code H.code' a b
    rw [← hMh, ← hMv] at d
    change |kap B * codeD v η h S S' a b * g1 a α * g2 b β| ≤ _
    rw [abs_mul, abs_mul, abs_mul]
    have d0 : 0 ≤ η ^ 2 * (Mh * Mv ^ 2) := mul_nonneg (sq_nonneg _) (mul_nonneg Mh0 (sq_nonneg _))
    have s1 := mul_le_mul_of_nonneg_left d (abs_nonneg (kap B))
    have s2 := mul_le_mul s1 (b1 a α) (abs_nonneg _) (mul_nonneg (abs_nonneg _) d0)
    have s3 := mul_le_mul s2 (b2 b β) (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) d0) G1)
    refine s3.trans_eq ?_
    rw [hKc]; ring
  have hR : ∀ k z, ‖iteratedFDeriv ℝ k (Rf (cR B (codeD v η h S S') g1 g2)) z‖ ≤ η ^ 2 * K k := fun k z => by
    refine (hM k _ _ coef z).trans_eq ?_
    rw [hK]; ring
  obtain ⟨p, r, T, meas⟩ := target_core H F1 F2 hc₀ ht hδ1 D1 D2 η2 K_nn hR K0' Ksm rfl
  refine ⟨p, r, T, fun α deg g mg bg => ?_⟩
  obtain ⟨-, prob1, cont1, -⟩ := block_facts F1 hc₀ ht
  obtain ⟨-, prob2, cont2, -⟩ := block_facts F2 hc₀ ht
  have small : ∀ z, |Rf (cR B (codeD v η h S S') g1 g2) z| ≤ 1 / 2 := fun z => by
    have h0 := hR 0 z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0.trans K0'
  exact low_moments ok1 ok2 D1 D2 small meas cont1 cont2 (F1.pos t ht) (F2.pos t ht) H.pos (F1.density t ht)
    (F2.density t ht) α deg g mg bg

end SGF
