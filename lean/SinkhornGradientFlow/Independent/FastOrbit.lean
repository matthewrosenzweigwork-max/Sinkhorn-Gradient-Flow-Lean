module

public import SinkhornGradientFlow.Independent.FastBack
public import SinkhornGradientFlow.Independent.FastField

/-! # Lemma `ng:lem:fast` (C.9, line 16749): the fast orbit -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF.Fast

variable {J e : ℕ} [NeZero J] {S : SiteArray J e} {v : ZMod J → E (J - 1)} {η : ℝ}

/-- the orbit for one array -/
theorem orbit_block (hS : S.IsCode v η) {δ θ₀ t₁ c₀ : ℝ} (ht₁ : 0 < t₁) (hc₀ : 0 < c₀) {Ck : ℕ → ℝ}
    {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ} (hp : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) :
    ∃ (C t₀ : ℝ), 0 ≤ C ∧ 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ → t < t₁ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∃ Z : ℝ → Fin S.n → Blk J e, IsSiteOrbit ε (p t) S.a Z ∧ (¬ ∃ z, ∀ τ, Z τ = z) ∧
        (∀ τ, ∑ i, S.a i • Z τ i = 0) ∧ (∀ τ i, Z τ (S.opp i) = -Z τ i) ∧
        (∀ T ≥ 0, ∀ i, ‖Z (-T) i‖ ≤ C * Real.exp (-0.98 * T) ∧ ‖Z T i - S.x i‖ ≤ C * Real.exp (-1.85 * T)) := by
  have R00 : 0 ≤ radius hS := add_nonneg (norm_nonneg _) zero_le_two
  obtain ⟨C, L0, C0, L00, orbit⟩ := site_orbit hS
  obtain ⟨tf, K, tf0, -, K0, lip⟩ := field_lip_odd hS hp hc₀ ht₁ R00
  set Ms := ∑ j : Fin S.n, (√(S.a j))⁻¹ with hMs
  have Ms0 : 0 ≤ Ms := sum_nonneg fun _ _ => inv_nonneg.2 (Real.sqrt_nonneg _)
  refine ⟨Ms * C, min tf (L0 / (K + 1)), mul_nonneg Ms0 C0, lt_min tf0 (div_pos L00 (by linarith)),
    fun t t0 tt tt1 ε hε => ?_⟩
  have ti : t ∈ Ioo 0 t₁ := ⟨t0, tt1⟩
  have ev : (p t).meas.map Neg.neg = (p t).meas := target_even hp ti
  have Kt : K * t ≤ L0 := by
    have h := (le_div_iff₀ (by linarith : 0 < K + 1)).1 (tt.le.trans (min_le_right _ _))
    nlinarith
  obtain ⟨U, Ud, Ub⟩ := orbit (Ft hS (p t) ev ε) (Ft_zero hS (p t) ev ε) (Ft_site hS hp ti ev ε hε)
    (K * t) (mul_nonneg K0 t0.le) Kt
    (fun U U' hU hU' => lip t t0 (tt.trans_le (min_le_left _ _)) tt1 ε hε ev U U' hU hU')
  set Z : ℝ → Fin S.n → Blk J e := fun τ i => Zp i (U τ : Tup S) with hZ
  have nb : ∀ (W : Odd S) (i : Fin S.n), ‖Zp i (W : Tup S)‖ ≤ Ms * ‖W‖ := fun W i => sum_norm_le (W : Tup S) i
  have bounds : ∀ T ≥ 0, ∀ i, ‖Z (-T) i‖ ≤ Ms * C * Real.exp (-0.98 * T) ∧
      ‖Z T i - S.x i‖ ≤ Ms * C * Real.exp (-1.85 * T) := by
    intro T T0 i
    obtain ⟨a, b⟩ := Ub T T0
    constructor
    · rw [mul_assoc]
      exact (nb _ i).trans (mul_le_mul_of_nonneg_left a Ms0)
    · have e : Z T i - S.x i = Zp i ((U T - site hS : Odd S) : Tup S) := by
        rw [hZ, ← Zp_site hS i]
        exact (map_sub (Zp i) _ _).symm
      rw [e, mul_assoc]
      exact (nb _ i).trans (mul_le_mul_of_nonneg_left b Ms0)
  refine ⟨Z, ⟨fun τ => qU (U τ : Tup S), fun τ => ?_, fun τ i => ?_⟩, ?_, fun τ => ?_, fun τ i => ?_, bounds⟩
  · rw [qU_meas hS]
    rfl
  · set L : Odd S →L[ℝ] Blk J e := (√(S.a i))⁻¹ • comp i with hL
    have d : HasDerivAt (fun s => L (U s)) (L (Ft hS (p t) ev ε (U τ))) τ := L.hasFDerivAt.comp_hasDerivAt τ (Ud τ)
    have e : L (Ft hS (p t) ev ε (U τ)) = ε.1 • velocity ε (qU (U τ : Tup S)) (p t) (Z τ i) := by
      rw [hL, smul_apply, comp_Ft, inv_smul_smul₀ (sqrt_pos hS i).ne']
    rw [e] at d
    exact d
  · rintro ⟨z, hz⟩
    have ne : Nonempty (Fin S.n) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hS.sum_one
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact zero_ne_one this
    obtain ⟨i⟩ := ne
    have lim : ∀ c : ℝ, 0 < c → Tendsto (fun T => Ms * C * Real.exp (-c * T)) atTop (𝓝 0) := fun c c0 => by
      have h : Tendsto (fun T => Real.exp (-c * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 c0))
      simpa using h.const_mul (Ms * C)
    have z0 : ‖z i‖ ≤ 0 := by
      refine ge_of_tendsto (lim 0.98 (by norm_num)) ?_
      filter_upwards [eventually_ge_atTop 0] with T T0
      have := (bounds T T0 i).1
      rwa [hz] at this
    have zx : ‖z i - S.x i‖ ≤ 0 := by
      refine ge_of_tendsto (lim 1.85 (by norm_num)) ?_
      filter_upwards [eventually_ge_atTop 0] with T T0
      have := (bounds T T0 i).2
      rwa [hz] at this
    have zi : z i = 0 := norm_le_zero_iff.1 z0
    have xi : S.x i = 0 := by
      have := norm_le_zero_iff.1 zx
      rw [zi, zero_sub, neg_eq_zero] at this
      exact this
    have o := (hS.opposite i)
    refine o.1 (hS.injective ?_)
    rw [o.2.1, xi, neg_zero]
  · have c := cen_odd hS (U τ)
    unfold Cen at c
    rw [← c]
    refine sum_congr rfl fun i _ => ?_
    change S.a i • (√(S.a i))⁻¹ • (U τ : Tup S) i = √(S.a i) • (U τ : Tup S) i
    rw [smul_smul]
    congr 1
    have p := (sqrt_pos hS i).ne'
    field_simp
    exact (Real.sq_sqrt (hS.pos i).le).symm
  · exact Zp_opp hS i (U τ)

/-! ### products of orbits -/

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- a shortcut: instance search for this does not finish in time otherwise -/
instance instContinuousSMulProdE : ContinuousSMul ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
  IsBoundedSMul.continuousSMul

/-- `joinE` as a continuous linear map -/
def joinL : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ (ι ⊕ κ) where
  toFun z := joinE z.1 z.2
  map_add' a b := PiLp.ext fun i => by rcases i with i | i <;> rfl
  map_smul' c a := PiLp.ext fun i => by rcases i with i | i <;> rfl
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    rcases i with i | i
    · exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
    · exact (PiLp.continuous_apply 2 _ i).comp continuous_snd

lemma joinL_apply (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : joinL (x, y) = joinE x y := rfl

lemma joinE_sub (a c : EuclideanSpace ℝ ι) (b d : EuclideanSpace ℝ κ) :
    joinE a b - joinE c d = joinE (a - c) (b - d) := PiLp.ext fun i => by rcases i with i | i <;> rfl

lemma norm_joinE_le (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : ‖joinE x y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_joinE, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, add_sq]
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

/-- a finite weighted family of points as a law in `P_2` -/
lemma exists_law {A : Type*} [Fintype A] (w : A → ℝ) (w0 : ∀ a, 0 ≤ w a) (w1 : ∑ a, w a = 1)
    (z : A → EuclideanSpace ℝ ι) :
    ∃ q : PTwo (EuclideanSpace ℝ ι), q.meas = ∑ a, ENNReal.ofReal (w a) • Measure.dirac (z a) := by
  set μ := ∑ a, ENNReal.ofReal (w a) • Measure.dirac (z a) with hμ
  have prob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => w0 a, w1, ENNReal.ofReal_one]
  have mem : MemLp id 2 μ := by
    refine MemLp.of_bound aestronglyMeasurable_id (∑ a, ‖z a‖) ?_
    have key : ∀ᵐ y ∂μ, y ∈ Set.range z := by
      have m : MeasurableSet (Set.range z)ᶜ := (Set.finite_range z).measurableSet.compl
      rw [ae_iff]
      change μ (Set.range z)ᶜ = 0
      rw [hμ, Measure.finsetSum_apply]
      refine sum_eq_zero fun a _ => ?_
      rw [Measure.smul_apply, Measure.dirac_apply' _ m, Set.indicator_of_notMem (by simp), smul_zero]
    filter_upwards [key] with y hy
    obtain ⟨a, rfl⟩ := hy
    exact single_le_sum (f := fun a => ‖z a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  exact ⟨CodeArr.toPTwo μ, CodeArr.meas_toPTwo prob mem⟩

/-- the law of an independent pair of two finite families -/
lemma prodLaw_sum {A B : Type*} [Fintype A] [Fintype B] (w : A → ℝ) (w' : B → ℝ) (w0 : ∀ a, 0 ≤ w a)
    (z : A → EuclideanSpace ℝ ι) (z' : B → EuclideanSpace ℝ κ) :
    prodLaw (∑ a, ENNReal.ofReal (w a) • Measure.dirac (z a)) (∑ b, ENNReal.ofReal (w' b) • Measure.dirac (z' b))
      = ∑ ab : A × B, ENNReal.ofReal (w ab.1 * w' ab.2) • Measure.dirac (joinE (z ab.1) (z' ab.2)) := by
  have m : Measurable fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => joinE y.1 y.2 := measurable_joinE'
  have fin : ∀ b, IsFiniteMeasure (ENNReal.ofReal (w' b) • Measure.dirac (z' b)) := fun b =>
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine Measure.ext fun s hs => ?_
  rw [prodLaw, Measure.map_apply m hs, Measure.prod_apply (m hs), Measure.finsetSum_apply,
    lintegral_finsetSum_measure, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Measure.finsetSum_apply, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurable_prodMk_left (m hs)), ENNReal.ofReal_mul (w0 a), mul_assoc]
  rfl

end SGF.Fast

namespace SGF

open SGF.Fast

theorem fast_orbit {J e : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {η : ℝ} {S : SiteArray J e} (hv : IsCodeFrame J v)
    (hS : S.IsCode v η) {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hθ : 0 < θ₀) (ht₁ : 0 < t₁)
    (hc₀ : 0 < c₀) {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ} (hp : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) :
    ∃ (C t₀ : ℝ), 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ → t < t₁ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∃ Z : ℝ → Fin S.n → Blk J e, IsSiteOrbit ε (p t) S.a Z ∧ (¬ ∃ z, ∀ τ, Z τ = z) ∧
        (∀ τ, ∑ i, S.a i • Z τ i = 0) ∧ (∀ τ i, Z τ (S.opp i) = -Z τ i) ∧
        (∀ T ≥ 0, ∀ i, ‖Z (-T) i‖ ≤ C * Real.exp (-0.98 * T) ∧ ‖Z T i - S.x i‖ ≤ C * Real.exp (-1.85 * T)) ∧
        ∀ (e' : ℕ) (S' : SiteArray J e') (p' : PTwo (Blk J e')) (pp : PTwo (EuclideanSpace ℝ _))
          (Z' : ℝ → Fin S'.n → Blk J e'), (∀ j, 0 < S'.a j) → ∑ j, S'.a j = 1 → HasGaussianMoment p'.meas →
          IsSiteOrbit ε p' S'.a Z' → pp.meas = prodLaw (p t).meas p'.meas →
          IsSiteOrbit ε pp (fun ij : Fin S.n × Fin S'.n => S.a ij.1 * S'.a ij.2)
            (fun τ ij => joinE (Z τ ij.1) (Z' τ ij.2)) ∧
          ∀ C' : ℝ, (∀ T ≥ 0, ∀ j, ‖Z' (-T) j‖ ≤ C' * Real.exp (-0.98 * T) ∧
              ‖Z' T j - S'.x j‖ ≤ C' * Real.exp (-1.85 * T)) →
            ∀ T ≥ 0, ∀ i j, ‖joinE (Z (-T) i) (Z' (-T) j)‖ ≤ (C + C') * Real.exp (-0.98 * T) ∧
              ‖joinE (Z T i) (Z' T j) - joinE (S.x i) (S'.x j)‖ ≤ (C + C') * Real.exp (-1.85 * T) := by
  obtain ⟨C, t₀, C0, t00, main⟩ := orbit_block hS ht₁ hc₀ hp
  refine ⟨C, t₀, t00, fun t t0 tt tt1 ε hε => ?_⟩
  obtain ⟨Z, orb, nc, cen, odd, bounds⟩ := main t t0 tt tt1 ε hε
  refine ⟨Z, orb, nc, cen, odd, bounds, fun e' S' p' pp Z' pos' sum' gm' orb' hpp => ⟨?_, ?_⟩⟩
  · obtain ⟨q, qm, qd⟩ := orb
    obtain ⟨q', qm', qd'⟩ := orb'
    have gm : HasGaussianMoment (p t).meas := by
      obtain ⟨a, C₁, a0, mom⟩ := target_moments hp
      exact ⟨a, a0, (mom t ⟨t0, tt1⟩).1⟩
    have joint : ∀ τ, ∃ qq : PTwo (EuclideanSpace ℝ ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e'))),
        qq.meas = prodLaw (q τ).meas (q' τ).meas ∧ qq.meas = ∑ ij : Fin S.n × Fin S'.n,
          ENNReal.ofReal (S.a ij.1 * S'.a ij.2) • Measure.dirac (joinE (Z τ ij.1) (Z' τ ij.2)) := by
      intro τ
      have w1 : ∑ ij : Fin S.n × Fin S'.n, S.a ij.1 * S'.a ij.2 = 1 := by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum, sum', mul_one, hS.sum_one]
      obtain ⟨qq, h⟩ := exists_law (fun ij : Fin S.n × Fin S'.n => S.a ij.1 * S'.a ij.2)
        (fun ij => mul_nonneg (hS.pos _).le (pos' _).le) w1 (fun ij => joinE (Z τ ij.1) (Z' τ ij.2))
      refine ⟨qq, ?_, h⟩
      rw [h, qm, qm', prodLaw_sum S.a S'.a (fun i => (hS.pos i).le)]
    choose qq qp qs using joint
    refine ⟨qq, qs, fun τ ij => ?_⟩
    have d := (joinL (ι := Fin (J - 1) ⊕ Fin e) (κ := Fin (J - 1) ⊕ Fin e')).hasFDerivAt.comp_hasDerivAt τ
      ((qd τ ij.1).prodMk (qd' τ ij.2))
    have vel : velocity ε (qq τ) pp (joinE (Z τ ij.1) (Z' τ ij.2))
        = joinE (velocity ε (q τ) (p t) (Z τ ij.1)) (velocity ε (q' τ) p' (Z' τ ij.2)) := by
      unfold velocity
      rw [condMean_prod ε (qp τ) hpp (Or.inl gm) (Or.inl gm'),
        condMean_prod ε (qp τ) (qp τ) (Or.inr rfl) (Or.inr rfl), joinE_sub]
    have sm : ε.1 • velocity ε (qq τ) pp (joinE (Z τ ij.1) (Z' τ ij.2))
        = joinL (ε.1 • velocity ε (q τ) (p t) (Z τ ij.1), ε.1 • velocity ε (q' τ) p' (Z' τ ij.2)) := by
      rw [vel, ← Prod.smul_mk, map_smul]
      rfl
    rw [sm]
    exact d
  · intro C' h' T T0 i j
    obtain ⟨a, b⟩ := bounds T T0 i
    obtain ⟨c, d⟩ := h' T T0 j
    constructor
    · rw [add_mul]
      exact (norm_joinE_le _ _).trans (add_le_add a c)
    · rw [joinE_sub, add_mul]
      exact (norm_joinE_le _ _).trans (add_le_add b d)

end SGF
