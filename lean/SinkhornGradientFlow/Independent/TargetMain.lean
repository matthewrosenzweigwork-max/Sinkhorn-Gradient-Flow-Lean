module

public import SinkhornGradientFlow.Independent.TargetCore

/-! # Lemma `ng:lem:code-target` (line 16571): marginals, conditional moments and raw moments -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal ContDiff InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Target

open SGF.CodePair

variable {J e e' : ℕ} [NeZero J]

section core

variable {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ} {S : SiteArray J e} {S' : SiteArray J e'}
  {δ θ₀ t₁ c₀ t : ℝ} {Ck : ℕ → ℝ} {p₁ : ℝ → PTwo (Blk J e)} {r₁ : ℝ → Blk J e → ℝ}
  {p₂ : ℝ → PTwo (Blk J e')} {r₂ : ℝ → Blk J e' → ℝ}
  {g₁ : Fin (J - 1) → Ex (Fin (J - 1) ⊕ Fin e) → ℝ} {g₂ : Fin (J - 1) → Ex (Fin (J - 1) ⊕ Fin e') → ℝ}

/-- **the target**, once the functions `f_a` and the bounds on `R` are given -/
lemma target_core (H : IsCodePair v B η h S S') (F1 : IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁)
    (F2 : IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂) (hc₀ : 0 < c₀) (ht : t ∈ Set.Ioo 0 t₁) (δle : δ ≤ 0.01)
    (D₁ : ∀ a, Dual (p₁ t).meas (a24 e a) (g₁ a)) (D₂ : ∀ a, Dual (p₂ t).meas (a24 e' a) (g₂ a))
    {K : ℕ → ℝ} {C : ℝ} (η1 : η ^ 2 ≤ 1) (K_nn : ∀ k, 0 ≤ K k)
    (hR : ∀ k z, ‖iteratedFDeriv ℝ k (Rf (cR B (codeD v η h S S') g₁ g₂)) z‖ ≤ η ^ 2 * K k)
    (K0 : η ^ 2 * K 0 ≤ 1 / 2) (Ksm : (2 * K 2 + 4 * K 1 ^ 2) * η ^ 2 ≤ 0.01)
    (hC : C = 2 * K 0 + 2 * K 1 + 2 * K 2 + 4 * K 1 ^ 2) :
    ∃ p r, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C (1 / 2) (fun k => 2 + K k) p r ∧
      p.meas = mu (p₁ t).meas (p₂ t).meas B (cR B (codeD v η h S S') g₁ g₂) := by
  obtain ⟨ok1, prob1, cont1, mem1⟩ := block_facts F1 hc₀ ht
  obtain ⟨ok2, prob2, cont2, mem2⟩ := block_facts F2 hc₀ ht
  set D := codeD v η h S S' with hD
  set R := Rf (cR B D g₁ g₂) with hRdef
  set μ := mu (p₁ t).meas (p₂ t).meas B (cR B D g₁ g₂) with hμ
  have B0 := H.pos
  have sm : ContDiff ℝ ∞ R := contDiff_Rf _
  have small : ∀ z, |R z| ≤ 1 / 2 := fun z => by
    have := hR 0 z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans K0
  obtain ⟨prob, mem⟩ := prob_mu ok1 ok2 D₁ D₂ small mem1 mem2
  rw [← hμ] at prob mem
  have meas : (CodeArr.toPTwo μ).meas = μ := CodeArr.meas_toPTwo prob mem
  have pos1 : ∀ x, 0 < r₁ t x := F1.pos t ht
  have pos2 : ∀ x, 0 < r₂ t x := F2.pos t ht
  have gpos : ∀ H, 0 < gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ H := fun H =>
    gaussianPDFReal_pos _ _ _ (var_ne B0)
  have bpos : ∀ z, 0 < base (r₁ t) (r₂ t) B z := fun z => mul_pos (mul_pos (pos1 _) (pos2 _)) (gpos _)
  have onepos : ∀ z, 0 < 1 + R z := fun z => by have := (abs_le.1 (small z)).1; linarith
  have dmap : ∀ (W : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → ℝ), Measurable W → (∀ z, 0 ≤ W z) →
      ((nu (p₁ t).meas (p₂ t).meas B).withDensity fun w => ENNReal.ofReal (W (Jm w))).map Jm
        = volume.withDensity fun z => ENNReal.ofReal (W z * base (r₁ t) (r₂ t) B z) := fun W mW W0 =>
    density_map B0 cont1.measurable cont2.measurable pos1 pos2 (F1.density t ht) (F2.density t ht) W mW W0
  have dens : μ = volume.withDensity fun z => ENNReal.ofReal ((1 + R z) * base (r₁ t) (r₂ t) B z) :=
    dmap (fun z => 1 + R z) (measurable_const.add sm.continuous.measurable) fun z => (onepos z).le
  -- integrals against `p_t`
  have left : ∀ {F : Blk J e → ℝ} {G : Blk J e' → ℝ} {f : ℝ → ℝ}, Measurable F → Measurable G → Measurable f →
      Integrable F (p₁ t).meas → Integrable G (p₂ t).meas → Integrable f (lineGaussian B) →
      ((∀ a, ∫ x, F x * (pol (g₁ a) x * wt x) ∂(p₁ t).meas = 0) ∨
        (∀ a, ∫ y, G y * (pol (g₂ a) y * wt y) ∂(p₂ t).meas = 0) ∨ ∫ H, f H * hb H ∂lineGaussian B = 0) →
      ∫ z, F (blockOne z) * G (blockTwo z) * f (lastCoord z) ∂μ
        = (∫ x, F x ∂(p₁ t).meas) * (∫ y, G y ∂(p₂ t).meas) * (∫ H, f H ∂lineGaussian B) :=
    fun mF mG mf iF iG iff z => master_left ok1 ok2 D₁ D₂ small mF mG mf iF iG iff z
  have one1 : ∀ a, ∫ x, (1 : ℝ) * (pol (g₁ a) x * wt x) ∂(p₁ t).meas = 0 := fun a => by
    simp only [one_mul]; exact pair_one D₁ small a
  have one2 : ∀ a, ∫ y, (1 : ℝ) * (pol (g₂ a) y * wt y) ∂(p₂ t).meas = 0 := fun a => by
    have := (D₂ a).pair_mon 0 (by simp)
    simp only [mon, Pi.zero_apply, pow_zero, prod_const_one, one_mul] at this ⊢
    rw [this, if_neg]
    intro h0
    have := congrArg (fun f => ∑ s, f s) h0
    simp only [Pi.zero_apply, sum_const_zero] at this
    rw [deg_a24] at this
    exact absurd this (by norm_num)
  have oddline : ∫ H, (1 : ℝ) * hb H ∂lineGaussian B = 0 := by
    simp only [one_mul]; exact integral_odd_line hb_neg
  have m3 : Measurable (lastCoord : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → ℝ) :=
    (L3 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous.measurable
  have finμ : IsFiniteMeasure μ := by have := prob; infer_instance
  have lastm : μ.map lastCoord = lineGaussian B := by
    refine Measure.ext fun s hs => ?_
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    have mi : Measurable (s.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hs
    have := left (F := fun _ => 1) (G := fun _ => 1) (f := s.indicator fun _ => 1) measurable_const
      measurable_const mi (integrable_const _) (integrable_const _) ((integrable_const _).indicator hs)
      (.inl one1)
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_one] at this
    rw [show (fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') => s.indicator (fun _ => (1 : ℝ))
        (lastCoord z)) = (lastCoord ⁻¹' s).indicator fun _ => 1 from rfl,
      integral_indicator_const _ (m3 hs), smul_eq_mul, mul_one] at this
    rw [Measure.map_apply m3 hs]
    exact this
  have m1 : Measurable (blockOne : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → Blk J e) :=
    (L1 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous.measurable
  -- the conditional moments given `H`
  have cond : ∀ (f : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → ℝ) (k : ℝ), Integrable f μ →
      (∀ T : Set ℝ, MeasurableSet T → ∫ z in lastCoord ⁻¹' T, f z ∂μ = k * (lineGaussian B).real T) →
      μ[f | MeasurableSpace.comap lastCoord inferInstance] =ᵐ[μ] fun _ => k := by
    intro f k hf val
    have hm : MeasurableSpace.comap lastCoord (inferInstance : MeasurableSpace ℝ)
        ≤ (inferInstance : MeasurableSpace (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))) := m3.comap_le
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ => integrableOn_const (measure_ne_top _ _))
      (fun s hs _ => ?_) aestronglyMeasurable_const).symm
    obtain ⟨T, hT, rfl⟩ := hs
    rw [val T hT, setIntegral_const, smul_eq_mul, mul_comm, ← lastm, measureReal_def, measureReal_def,
      Measure.map_apply m3 hT]
  have setI : ∀ (f : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → ℝ) (T : Set ℝ), MeasurableSet T →
      ∫ z in lastCoord ⁻¹' T, f z ∂μ = ∫ z, f z * T.indicator (fun _ => (1 : ℝ)) (lastCoord z) ∂μ := by
    intro f T hT
    rw [← integral_indicator (m3 hT)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : lastCoord z ∈ T <;> simp [hz]
  -- integrability of a product of block functions and `1_T(H)` against `p_t`
  have intT : ∀ (F : Blk J e → ℝ) (G : Blk J e' → ℝ) (T : Set ℝ), MeasurableSet T → Measurable F → Measurable G →
      Integrable F (p₁ t).meas → Integrable G (p₂ t).meas →
      Integrable (fun z => F (blockOne z) * G (blockTwo z) * T.indicator (fun _ => (1 : ℝ)) (lastCoord z)) μ := by
    intro F G T hT mF mG iF iG
    have i := integrable_three (B := B) iF iG ((integrable_const (1 : ℝ)).indicator hT)
    have mm : Measurable fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') =>
        F (blockOne z) * G (blockTwo z) * T.indicator (fun _ => (1 : ℝ)) (lastCoord z) :=
      ((mF.comp L1.continuous.measurable).mul (mG.comp L2.continuous.measurable)).mul
        ((measurable_const.indicator hT).comp m3)
    have mJ : Measurable (Jm : _ → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) :=
      (preserving_Jm (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).measurable
    have base' : Integrable (fun z => F (blockOne z) * G (blockTwo z) * T.indicator (fun _ => (1 : ℝ)) (lastCoord z))
        ((nu (p₁ t).meas (p₂ t).meas B).map Jm) :=
      (integrable_map_measure mm.aestronglyMeasurable mJ.aemeasurable).2 i
    exact (base'.smul_measure ENNReal.ofReal_ne_top).mono_measure (mu_le small)
  have mlin : ∀ {σ : Type} [Fintype σ] (u : EuclideanSpace ℝ σ), Measurable fun x : EuclideanSpace ℝ σ => ⟪x, u⟫ :=
    fun u => (continuous_id.inner continuous_const).measurable
  have mlin2 : ∀ {σ : Type} [Fintype σ] (u w : EuclideanSpace ℝ σ),
      Measurable fun x : EuclideanSpace ℝ σ => ⟪x, u⟫ * ⟪x, w⟫ := fun u w => (mlin u).mul (mlin w)
  -- the parts of a direction
  have dirs : ∀ u : EuclideanSpace ℝ ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')),
      ∃ (u1 : Blk J e) (u2 : Blk J e'), (∀ z, ⟪blocks z, u⟫ = ⟪blockOne z, u1⟫ + ⟪blockTwo z, u2⟫) ∧
        ∀ w : EuclideanSpace ℝ ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')),
          ⟪u, w⟫ = ⟪u1, WithLp.toLp 2 fun i => w (.inl i)⟫ + ⟪u2, WithLp.toLp 2 fun i => w (.inr i)⟫ := by
    intro u
    refine ⟨WithLp.toLp 2 fun i => u (.inl i), WithLp.toLp 2 fun i => u (.inr i), fun z => ?_, fun w => ?_⟩
    · simp only [PiLp.inner_apply, Fintype.sum_sum_type]
      rfl
    · simp only [PiLp.inner_apply, Fintype.sum_sum_type]
  have dirs' : ∀ u w : EuclideanSpace ℝ ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')),
      ∃ (u1 w1 : Blk J e) (u2 w2 : Blk J e'), (∀ z, ⟪blocks z, u⟫ = ⟪blockOne z, u1⟫ + ⟪blockTwo z, u2⟫) ∧
        (∀ z, ⟪blocks z, w⟫ = ⟪blockOne z, w1⟫ + ⟪blockTwo z, w2⟫) ∧ ⟪u, w⟫ = ⟪u1, w1⟫ + ⟪u2, w2⟫ := by
    intro u w
    refine ⟨WithLp.toLp 2 fun i => u (.inl i), WithLp.toLp 2 fun i => w (.inl i),
      WithLp.toLp 2 fun i => u (.inr i), WithLp.toLp 2 fun i => w (.inr i), fun z => ?_, fun z => ?_, ?_⟩
    all_goals simp only [PiLp.inner_apply, Fintype.sum_sum_type]
    all_goals rfl
  have l1 : ∀ u : Blk J e, Integrable (fun x => ⟪x, u⟫) (p₁ t).meas ∧ ∀ a, ∫ x, ⟪x, u⟫ * (pol (g₁ a) x * wt x)
      ∂(p₁ t).meas = 0 := fun u => ⟨integrable_lin ok1.int u, fun a => pair_lin (D₁ a) ok1.int (deg_a24 _ _) u⟩
  have l2 : ∀ u : Blk J e', Integrable (fun x => ⟪x, u⟫) (p₂ t).meas ∧ ∀ a, ∫ x, ⟪x, u⟫ * (pol (g₂ a) x * wt x)
      ∂(p₂ t).meas = 0 := fun u => ⟨integrable_lin ok2.int u, fun a => pair_lin (D₂ a) ok2.int (deg_a24 _ _) u⟩
  have mean1 : ∀ u : Blk J e, ∫ x, ⟪x, u⟫ ∂(p₁ t).meas = 0 := fun u => ok1.odd _ fun x => inner_neg_left _ _
  have mean2 : ∀ u : Blk J e', ∫ x, ⟪x, u⟫ ∂(p₂ t).meas = 0 := fun u => ok2.odd _ fun x => inner_neg_left _ _
  have intμ : ∀ (F : Blk J e → ℝ) (G : Blk J e' → ℝ), Measurable F → Measurable G → Integrable F (p₁ t).meas →
      Integrable G (p₂ t).meas → Integrable (fun z => F (blockOne z) * G (blockTwo z)) μ := by
    intro F G mF mG iF iG
    have := intT F G univ .univ mF mG iF iG
    simpa using this
  have T1 : ∀ T : Set ℝ, MeasurableSet T → Measurable (T.indicator fun _ => (1 : ℝ)) ∧
      Integrable (T.indicator fun _ => (1 : ℝ)) (lineGaussian B) := fun T hT =>
    ⟨measurable_const.indicator hT, (integrable_const _).indicator hT⟩
  have γT : ∀ T : Set ℝ, MeasurableSet T → ∫ H, T.indicator (fun _ => (1 : ℝ)) H ∂lineGaussian B
      = (lineGaussian B).real T := fun T hT => by rw [integral_indicator_const _ hT, smul_eq_mul, mul_one]
  have c1 : Measurable fun _ : Blk J e => (1 : ℝ) := measurable_const
  have c2 : Measurable fun _ : Blk J e' => (1 : ℝ) := measurable_const
  have i1 : Integrable (fun _ : Blk J e => (1 : ℝ)) (p₁ t).meas := integrable_const _
  have i2 : Integrable (fun _ : Blk J e' => (1 : ℝ)) (p₂ t).meas := integrable_const _
  have i12 : ∀ u w : Blk J e, Integrable (fun x => ⟪x, u⟫ * ⟪x, w⟫) (p₁ t).meas := fun u w =>
    (mem1.const_inner u).integrable_mul (mem1.const_inner w) |>.congr (.of_forall fun x => by
      simp only [Pi.mul_apply, id_eq, real_inner_comm])
  have i22 : ∀ u w : Blk J e', Integrable (fun x => ⟪x, u⟫ * ⟪x, w⟫) (p₂ t).meas := fun u w =>
    (mem2.const_inner u).integrable_mul (mem2.const_inner w) |>.congr (.of_forall fun x => by
      simp only [Pi.mul_apply, id_eq, real_inner_comm])
  -- the raw moments
  have baseI : ∀ α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ,
      rawMoment μ α - ∫ z, monomialAt α z * (r₁ t (blockOne z) * r₂ t (blockTwo z) *
        gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z))
      = ∑ p : Fin (J - 1) × Fin (J - 1), kap B * D p.1 p.2 * ((∫ x, mon (a1 α) x * (pol (g₁ p.1) x * wt x) ∂(p₁ t).meas)
          * (∫ y, mon (a2 α) y * (pol (g₂ p.2) y * wt y) ∂(p₂ t).meas)
          * ∫ H, H ^ a3 α * hb H ∂lineGaussian B) := by
    intro α
    have split : ∀ z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'),
        monomialAt α z = mon (a1 α) (blockOne z) * mon (a2 α) (blockTwo z) * lastCoord z ^ a3 α := monomial_split α
    have mm : Measurable fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') => monomialAt α z := by
      unfold monomialAt; fun_prop
    have m0 : ∫ z, monomialAt α z * base (r₁ t) (r₂ t) B z
        = (∫ x, mon (a1 α) x ∂(p₁ t).meas) * (∫ y, mon (a2 α) y ∂(p₂ t).meas) * ∫ H, H ^ a3 α ∂lineGaussian B := by
      have mb : Measurable (base (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e') (r₁ t) (r₂ t) B) := by
        unfold base
        exact ((cont1.measurable.comp m1).mul (cont2.measurable.comp
          (L2 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous.measurable)).mul
          ((measurable_gaussianPDFReal _ _).comp m3)
      have d1 := dmap (fun _ => 1) measurable_const (fun _ => zero_le_one)
      simp only [ENNReal.ofReal_one, one_mul] at d1
      rw [show (fun _ : (Blk J e × Blk J e') × ℝ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] at d1
      have w : ∫ z, monomialAt α z * base (r₁ t) (r₂ t) B z
          = ∫ z, monomialAt α z ∂(volume.withDensity fun z => ENNReal.ofReal (base (r₁ t) (r₂ t) B z)) := by
        rw [integral_withDensity_eq_integral_toReal_smul mb.ennreal_ofReal
          (.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (.of_forall fun z => ?_)
        change monomialAt α z * base (r₁ t) (r₂ t) B z
          = (ENNReal.ofReal (base (r₁ t) (r₂ t) B z)).toReal • monomialAt α z
        rw [ENNReal.toReal_ofReal (bpos z).le, smul_eq_mul, mul_comm]
      have mJ : Measurable (Jm : _ → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) :=
        (preserving_Jm (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).measurable
      rw [w, ← d1, integral_map mJ.aemeasurable mm.aestronglyMeasurable]
      rw [← integral_three (fun x => mon (a1 α) x) (fun y => mon (a2 α) y) fun H => H ^ a3 α]
      exact integral_congr_ae (.of_forall fun w => split (Jm w))
    have m1' : rawMoment μ α = ∫ z, mon (a1 α) (blockOne z) * mon (a2 α) (blockTwo z) * lastCoord z ^ a3 α ∂μ :=
      integral_congr_ae (.of_forall split)
    have mz : rawMoment μ α = _ := m1'.trans (master_mon (D := D) ok1 ok2 small (a1 α) (a2 α)
      (h := fun H => H ^ a3 α) (measurable_id.pow_const _) (integrable_pow_line B _))
    change rawMoment μ α - ∫ z, monomialAt α z * base (r₁ t) (r₂ t) B z = _
    rw [mz, m0, add_sub_cancel_left]
  refine ⟨CodeArr.toPTwo μ, fun z => (1 + R z) * base (r₁ t) (r₂ t) B z, ?_, meas⟩
  have ratio : ∀ z, (1 + R z) * base (r₁ t) (r₂ t) B z /
      (r₁ t (blockOne z) * r₂ t (blockTwo z) * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z)) = 1 + R z :=
    fun z => mul_div_cancel_right₀ _ (bpos z).ne'
  refine
    { density := ?_, pos := fun z => mul_pos (onepos z) (bpos z), analytic := ?_, hessian := ?_,
      log_ratio := ?_, ratio_lower := ?_, ratio_deriv := ?_, last_marginal := ?_, block_marginal := ?_,
      cond_mean := ?_, cond_cov := ?_, special := ?_, other := ?_, reverse := ?_ }
  · rw [meas]; exact dens
  · have g : AnalyticOnNhd ℝ (gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩) univ := by
      intro x _
      unfold gaussianPDFReal
      refine analyticAt_const.mul (AnalyticAt.rexp ?_)
      exact ((analyticAt_id.sub analyticAt_const).pow 2).neg.div_const
    refine (analyticOnNhd_const.add (analytic_Rf _)).mul (((?_ : AnalyticOnNhd ℝ _ univ).mul ?_).mul ?_)
    · exact (F1.analytic t ht).comp ((L1 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).analyticOnNhd univ) (mapsTo_univ _ _)
    · exact (F2.analytic t ht).comp ((L2 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).analyticOnNhd univ) (mapsTo_univ _ _)
    · exact g.comp ((L3 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).analyticOnNhd univ)
        (mapsTo_univ _ _)
  · intro z u u0
    have d1 : ∀ z, ‖fderiv ℝ R z‖ ≤ η ^ 2 * K 1 := fun z => by
      rw [← norm_iteratedFDeriv_one]; exact hR 1 z
    have d2 : ∀ z, ‖fderiv ℝ (fderiv ℝ R) z‖ ≤ η ^ 2 * K 2 := fun z => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hR 2 z
    have E : 2 * (η ^ 2 * K 2) + 4 * (η ^ 2 * K 1) ^ 2 ≤ 0.01 := by
      have q : (η ^ 2) ^ 2 ≤ η ^ 2 := by
        have := sq_nonneg η
        nlinarith
      have := mul_le_mul_of_nonneg_right q (sq_nonneg (K 1))
      nlinarith
    exact hess_target (F1.analytic t ht) (F2.analytic t ht) pos1 pos2 (F1.hessian t ht).1 (F1.hessian t ht).2
      (F2.hessian t ht).1 (F2.hessian t ht).2 δle B0 H.gt H.lt sm small d1 d2 E z u u0
  · intro k hk z
    simp only [ratio]
    have bnd := log_bounds sm small (b := fun k => η ^ 2 * K k) hR z k hk
    refine bnd.trans ?_
    have q : (η ^ 2) ^ 2 ≤ η ^ 2 := by
      have := sq_nonneg η
      nlinarith
    have := mul_le_mul_of_nonneg_right q (sq_nonneg (K 1))
    rw [hC]
    nlinarith
  · intro z
    rw [ratio]
    have := (abs_le.1 (small z)).1
    linarith
  · intro k z
    simp only [ratio]
    refine (ratio_bounds small sm (b := fun k => η ^ 2 * K k) hR k z).trans ?_
    have := mul_le_mul_of_nonneg_right η1 (K_nn k)
    linarith
  · rw [meas]; exact lastm
  · rw [meas]
    change μ.map (fun z => (blockOne z, blockTwo z))
      = volume.withDensity fun y => ENNReal.ofReal (r₁ t y.1 * r₂ t y.2)
    have m12 : Measurable fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') => (blockOne z, blockTwo z) :=
      (L1.continuous.measurable).prodMk L2.continuous.measurable
    have prodm : (p₁ t).meas.prod (p₂ t).meas = μ.map fun z => (blockOne z, blockTwo z) := by
      have := prob1
      have := prob2
      refine Measure.prod_eq fun s u hs hu => ?_
      rw [Measure.map_apply m12 (hs.prod hu)]
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 ?_
      have ms : Measurable (s.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hs
      have mu' : Measurable (u.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hu
      have := left (F := s.indicator fun _ => 1) (G := u.indicator fun _ => 1) (f := fun _ => 1) ms mu'
        measurable_const ((integrable_const _).indicator hs) ((integrable_const _).indicator hu)
        (integrable_const _) (.inr (.inr oddline))
      rw [integral_indicator_const _ hs, integral_indicator_const _ hu] at this
      simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
      have ind : (fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') =>
            s.indicator (fun _ => (1 : ℝ)) (blockOne z) * u.indicator (fun _ => (1 : ℝ)) (blockTwo z))
          = ((fun z => (blockOne z, blockTwo z)) ⁻¹' (s ×ˢ u)).indicator fun _ => 1 := by
        classical
        funext z
        simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_prod]
        by_cases a : blockOne z ∈ s <;> by_cases b : blockTwo z ∈ u <;> simp [a, b]
      rw [ind, integral_indicator_const _ (m12 (hs.prod hu)), smul_eq_mul, mul_one] at this
      rw [ENNReal.toReal_mul]
      exact this
    rw [← prodm, show (p₁ t).meas = _ from F1.density t ht, show (p₂ t).meas = _ from F2.density t ht,
      prod_withDensity cont1.measurable.ennreal_ofReal cont2.measurable.ennreal_ofReal]
    exact congrArg _ (funext fun y => (ENNReal.ofReal_mul (pos1 y.1).le).symm)
  · intro u
    obtain ⟨u1, u2, du, -⟩ := dirs u
    rw [meas]
    have a1 := intμ (fun x => ⟪x, u1⟫) (fun _ => 1) (mlin u1) c2 (l1 u1).1 i2
    have a2 := intμ (fun _ => 1) (fun x => ⟪x, u2⟫) c1 (mlin u2) i1 (l2 u2).1
    simp only [mul_one, one_mul] at a1 a2
    have e : (fun z => ⟪blocks z, u⟫) = fun z => ⟪blockOne z, u1⟫ + ⟪blockTwo z, u2⟫ := funext du
    refine cond _ 0 (e ▸ a1.add a2) fun T hT => ?_
    rw [zero_mul, setI _ T hT]
    simp only [du, add_mul]
    have b1 := intT (fun x => ⟪x, u1⟫) (fun _ => 1) T hT (mlin u1) c2 (l1 u1).1 i2
    have b2 := intT (fun _ => 1) (fun x => ⟪x, u2⟫) T hT c1 (mlin u2) i1 (l2 u2).1
    simp only [mul_one, one_mul] at b1 b2
    have v1 := left (F := fun x => ⟪x, u1⟫) (G := fun _ => 1) (f := T.indicator fun _ => 1) (mlin u1) c2 (T1 T hT).1
      (l1 u1).1 i2 (T1 T hT).2 (.inr (.inl one2))
    have v2 := left (F := fun _ => 1) (G := fun x => ⟪x, u2⟫) (f := T.indicator fun _ => 1) c1 (mlin u2) (T1 T hT).1
      i1 (l2 u2).1 (T1 T hT).2 (.inl one1)
    simp only [mul_one, one_mul, mean1, mean2, zero_mul, mul_zero] at v1 v2
    rw [integral_add b1 b2, v1, v2, add_zero]
  · intro u w
    obtain ⟨u1, w1, u2, w2, du, dw, duw⟩ := dirs' u w
    rw [meas]
    have e : (fun z => ⟪blocks z, u⟫ * ⟪blocks z, w⟫) = fun z =>
        ⟪blockOne z, u1⟫ * ⟪blockOne z, w1⟫ + ⟪blockOne z, u1⟫ * ⟪blockTwo z, w2⟫
          + ⟪blockOne z, w1⟫ * ⟪blockTwo z, u2⟫ + ⟪blockTwo z, u2⟫ * ⟪blockTwo z, w2⟫ :=
      funext fun z => by rw [du, dw]; ring
    have a1 := intμ (fun x => ⟪x, u1⟫ * ⟪x, w1⟫) (fun _ => 1) (mlin2 u1 w1) c2 (i12 u1 w1) i2
    have a2 := intμ (fun x => ⟪x, u1⟫) (fun x => ⟪x, w2⟫) (mlin u1) (mlin w2) (l1 u1).1 (l2 w2).1
    have a3 := intμ (fun x => ⟪x, w1⟫) (fun x => ⟪x, u2⟫) (mlin w1) (mlin u2) (l1 w1).1 (l2 u2).1
    have a4 := intμ (fun _ => 1) (fun x => ⟪x, u2⟫ * ⟪x, w2⟫) c1 (mlin2 u2 w2) i1 (i22 u2 w2)
    simp only [mul_one, one_mul] at a1 a4
    refine cond _ _ (e ▸ ((a1.add a2).add a3).add a4) fun T hT => ?_
    have b1 := intT (fun x => ⟪x, u1⟫ * ⟪x, w1⟫) (fun _ => 1) T hT (mlin2 u1 w1) c2 (i12 u1 w1) i2
    have b2 := intT (fun x => ⟪x, u1⟫) (fun x => ⟪x, w2⟫) T hT (mlin u1) (mlin w2) (l1 u1).1 (l2 w2).1
    have b3 := intT (fun x => ⟪x, w1⟫) (fun x => ⟪x, u2⟫) T hT (mlin w1) (mlin u2) (l1 w1).1 (l2 u2).1
    have b4 := intT (fun _ => 1) (fun x => ⟪x, u2⟫ * ⟪x, w2⟫) T hT c1 (mlin2 u2 w2) i1 (i22 u2 w2)
    simp only [mul_one, one_mul] at b1 b4
    have v1 := left (F := fun x => ⟪x, u1⟫ * ⟪x, w1⟫) (G := fun _ => 1) (f := T.indicator fun _ => 1) (mlin2 u1 w1)
      c2 (T1 T hT).1 (i12 u1 w1) i2 (T1 T hT).2 (.inr (.inl one2))
    have v2 := left (F := fun x => ⟪x, u1⟫) (G := fun x => ⟪x, w2⟫) (f := T.indicator fun _ => 1) (mlin u1) (mlin w2)
      (T1 T hT).1 (l1 u1).1 (l2 w2).1 (T1 T hT).2 (.inl (l1 u1).2)
    have v3 := left (F := fun x => ⟪x, w1⟫) (G := fun x => ⟪x, u2⟫) (f := T.indicator fun _ => 1) (mlin w1) (mlin u2)
      (T1 T hT).1 (l1 w1).1 (l2 u2).1 (T1 T hT).2 (.inl (l1 w1).2)
    have v4 := left (F := fun _ => 1) (G := fun x => ⟪x, u2⟫ * ⟪x, w2⟫) (f := T.indicator fun _ => 1) c1
      (mlin2 u2 w2) (T1 T hT).1 i1 (i22 u2 w2) (T1 T hT).2 (.inl one1)
    simp only [mul_one, one_mul, mean1, mean2, zero_mul, mul_zero, integral_const, probReal_univ,
      smul_eq_mul] at v1 v2 v3 v4
    have split : ∫ z in lastCoord ⁻¹' T, ⟪blocks z, u⟫ * ⟪blocks z, w⟫ ∂μ
        = ∫ z, ⟪blockOne z, u1⟫ * ⟪blockOne z, w1⟫ * T.indicator (fun _ => (1 : ℝ)) (lastCoord z)
          + ⟪blockOne z, u1⟫ * ⟪blockTwo z, w2⟫ * T.indicator (fun _ => (1 : ℝ)) (lastCoord z)
          + ⟪blockOne z, w1⟫ * ⟪blockTwo z, u2⟫ * T.indicator (fun _ => (1 : ℝ)) (lastCoord z)
          + ⟪blockTwo z, u2⟫ * ⟪blockTwo z, w2⟫ * T.indicator (fun _ => (1 : ℝ)) (lastCoord z) ∂μ := by
      rw [setI _ T hT]
      exact integral_congr_ae (.of_forall fun z => by
        simp only [du, dw]; ring)
    have s12 := b1.add b2
    have s123 := s12.add b3
    have sum : ∫ z, ⟪blockOne z, u1⟫ * ⟪blockOne z, w1⟫ * T.indicator (fun _ => (1 : ℝ)) (lastCoord z)
          + ⟪blockOne z, u1⟫ * ⟪blockTwo z, w2⟫ * T.indicator (fun _ => (1 : ℝ)) (lastCoord z)
          + ⟪blockOne z, w1⟫ * ⟪blockTwo z, u2⟫ * T.indicator (fun _ => (1 : ℝ)) (lastCoord z)
          + ⟪blockTwo z, u2⟫ * ⟪blockTwo z, w2⟫ * T.indicator (fun _ => (1 : ℝ)) (lastCoord z) ∂μ
        = (∫ x, ⟪x, u1⟫ * ⟪x, w1⟫ ∂(p₁ t).meas) * (lineGaussian B).real T + 0 + 0
          + (∫ x, ⟪x, u2⟫ * ⟪x, w2⟫ ∂(p₂ t).meas) * (lineGaussian B).real T := by
      rw [γT T hT] at v1 v4
      refine (integral_add s123 b4).trans ?_
      refine congrArg₂ (· + ·) ((integral_add s12 b3).trans ?_) v4
      exact congrArg₂ (· + ·) ((integral_add b1 b2).trans (congrArg₂ (· + ·) v1 v2)) v3
    rw [split, sum, block_cov F1 hc₀ ht, block_cov F2 hc₀ ht, duw]
    ring
  · intro a b
    change rawMoment (CodeArr.toPTwo μ).meas (specialIndex e e' a b) - _ = _
    rw [meas]
    refine (baseI (specialIndex e e' a b)).trans ?_
    have e1 : ⇑(a1 (specialIndex e e' a b)) = ex (a24 e a) := by
      classical
      funext s
      rw [ex_a24]
      change (specialIndex e e' a b) (.inl (.inl s)) = _
      simp [specialIndex, Finsupp.single_apply, eq_comm]
    have e2 : ⇑(a2 (specialIndex e e' a b)) = ex (a24 e' b) := by
      classical
      funext s
      rw [ex_a24]
      change (specialIndex e e' a b) (.inl (.inr s)) = _
      simp [specialIndex, Finsupp.single_apply, eq_comm]
    have e3 : a3 (specialIndex e e' a b) = 1 := by
      classical
      change (specialIndex e e' a b) (.inr ()) = 1
      simp [specialIndex, Finsupp.single_apply]
    rw [e1, e2, e3]
    have inj : ∀ (f : ℕ) (x y : Fin (J - 1)), (a24 f x : Ex (Fin (J - 1) ⊕ Fin f)) = a24 f y → x = y := by
      intro f x y h0
      have := congrFun (congrArg ex h0) (.inl x)
      rw [ex_a24, ex_a24] at this
      simp only [if_true] at this
      by_contra ne
      rw [if_neg fun h1 => ne (Sum.inl.inj h1)] at this
      exact absurd this (by norm_num)
    have I1 : ∀ x, ∫ z, mon (ex (a24 e a)) z * (pol (g₁ x) z * wt z) ∂(p₁ t).meas
        = if x = a then 1 else 0 := fun x => by
      rw [(D₁ x).pair]
      exact if_congr ⟨fun h0 => (inj _ _ _ h0).symm, fun h0 => by rw [h0]⟩ rfl rfl
    have I2 : ∀ x, ∫ z, mon (ex (a24 e' b)) z * (pol (g₂ x) z * wt z) ∂(p₂ t).meas
        = if x = b then 1 else 0 := fun x => by
      rw [(D₂ x).pair]
      exact if_congr ⟨fun h0 => (inj _ _ _ h0).symm, fun h0 => by rw [h0]⟩ rfl rfl
    simp only [I1, I2]
    rw [sum_eq_single (a, b)]
    · simp only [if_true, mul_one]
      change kap B * D a b * ((1 : ℝ) * ∫ H, H ^ 1 * hb H ∂lineGaussian B) = _
      rw [one_mul, show (∫ H, H ^ 1 * hb H ∂lineGaussian B) = Nb B from rfl, kap]
      have := (Nb_pos B0).ne'
      rw [hD]; field_simp
    · rintro ⟨x, y⟩ _ ne
      by_cases hx : x = a
      · have hy : y ≠ b := fun h0 => ne (by rw [hx, h0])
        simp only [if_neg hy, mul_zero, zero_mul]
      · simp only [if_neg hx, zero_mul, mul_zero]
    · exact fun h0 => absurd (Finset.mem_univ _) h0
  · intro α deg ne
    change rawMoment (CodeArr.toPTwo μ).meas α - _ = 0
    rw [meas]
    refine (baseI α).trans (sum_eq_zero fun q _ => ?_)
    obtain ⟨x, y⟩ := q
    have tot := degree_parts α
    rw [Finsupp.degree_eq_sum (a1 α), Finsupp.degree_eq_sum (a2 α)] at tot
    rcases Nat.even_or_odd (a3 α) with ev | od
    · rw [line_even _ ev]; ring
    have l1' : 1 ≤ a3 α := od.pos
    have v1 : ∑ s, (a1 α) s ≤ 24 → ⇑(a1 α) ≠ ex (a24 e x) →
        ∫ z, mon (a1 α) z * (pol (g₁ x) z * wt z) ∂(p₁ t).meas = 0 := fun le h0 => by
      rw [(D₁ x).pair_mon _ le, if_neg h0]
    have v2 : ∑ s, (a2 α) s ≤ 24 → ⇑(a2 α) ≠ ex (a24 e' y) →
        ∫ z, mon (a2 α) z * (pol (g₂ y) z * wt z) ∂(p₂ t).meas = 0 := fun le h0 => by
      rw [(D₂ y).pair_mon _ le, if_neg h0]
    have key : (∫ z, mon (a1 α) z * (pol (g₁ x) z * wt z) ∂(p₁ t).meas) = 0 ∨
        (∫ z, mon (a2 α) z * (pol (g₂ y) z * wt z) ∂(p₂ t).meas) = 0 := by
      have d1 : ⇑(a1 α) = ex (a24 e x) → ∑ s, (a1 α) s = 24 := fun h0 => by
        rw [h0, deg_a24]
      have d2 : ⇑(a2 α) = ex (a24 e' y) → ∑ s, (a2 α) s = 24 := fun h0 => by
        rw [h0, deg_a24]
      by_cases big1 : ∑ s, (a1 α) s ≤ 24
      · by_cases h1 : ⇑(a1 α) = ex (a24 e x)
        swap
        · exact .inl (v1 big1 h1)
        have q1 := d1 h1
        have le2 : ∑ s, (a2 α) s ≤ 24 := by omega
        refine .inr (v2 le2 fun h2 => ?_)
        have q2 := d2 h2
        have l3 : a3 α = 1 := by omega
        refine ne x y (Finsupp.ext fun s => ?_)
        classical
        rcases s with (s | s) | u
        · have := congrFun h1 s
          rw [ex_a24] at this
          change α (.inl (.inl s)) = _ at this
          rw [this]; simp [specialIndex, Finsupp.single_apply, eq_comm]
        · have := congrFun h2 s
          rw [ex_a24] at this
          change α (.inl (.inr s)) = _ at this
          rw [this]; simp [specialIndex, Finsupp.single_apply, eq_comm]
        · change a3 α = _
          rw [l3]; simp [specialIndex, Finsupp.single_apply]
      · have le2 : ∑ s, (a2 α) s ≤ 24 := by omega
        refine .inr (v2 le2 fun h2 => ?_)
        have q2 := d2 h2
        obtain ⟨k, hk⟩ := od
        omega
    rcases key with z | z <;> rw [z] <;> ring
  · intro x y H0
    have Rev : ∀ (x' : Blk J e) (y' : Blk J e'), (∀ a, pol (g₁ a) x' * wt x' = pol (g₁ a) x * wt x) →
        (∀ a, pol (g₂ a) y' * wt y' = pol (g₂ a) y * wt y) → R (joint x' y' H0) = R (joint x y H0) := by
      intro x' y' q1 q2
      rw [hRdef, Rf_eq, Rf_eq]
      refine sum_congr rfl fun q _ => ?_
      simp only [blockOne_joint, blockTwo_joint, lastCoord_joint, q1, q2]
    have n1 : ∀ a, pol (g₁ a) (-x) * wt (-x) = pol (g₁ a) x * wt x := fun a => by
      rw [pol_neg (D₁ a).odd, show wt (-x) = wt x by simp [wt]]
    have n2 : ∀ a, pol (g₂ a) (-y) * wt (-y) = pol (g₂ a) y * wt y := fun a => by
      rw [pol_neg (D₂ a).odd, show wt (-y) = wt y by simp [wt]]
    refine ⟨?_, ?_⟩
    · simp only [base, blockOne_joint, blockTwo_joint, lastCoord_joint]
      rw [Rev (-x) y n1 fun _ => rfl, F1.even t ht]
    · simp only [base, blockOne_joint, blockTwo_joint, lastCoord_joint]
      rw [Rev x (-y) (fun _ => rfl) n2, F2.even t ht]

end core

end SGF.Target
