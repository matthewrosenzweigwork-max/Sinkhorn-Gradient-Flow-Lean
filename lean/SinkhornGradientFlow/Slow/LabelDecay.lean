module

public import SinkhornGradientFlow.Slow.Speed
public import SinkhornGradientFlow.Slow.DriftDecay
public import SinkhornGradientFlow.Slow.OldJ
public import SinkhornGradientFlow.Slow.DecayKernel

/-! # Proposition C.11: the decay of the block deviation and the bound for the blocks (l. 17976–18004) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

theorem force_split {t r A B : ℝ} (ht : 0 < t ^ 48) {v g F S G : Jt J e e'} (h : g = F + S + t ^ 48 • G) (h1 : ‖v + (t ^ 48)⁻¹ • g‖ ≤ r) (h2 : ‖S‖ ≤ t ^ 48 * A) (h3 : ‖G‖ ≤ B) :
    ‖v + (t ^ 48)⁻¹ • F‖ ≤ r + A + B := by
  have e1 : v + (t ^ 48)⁻¹ • F = (v + (t ^ 48)⁻¹ • g) - (t ^ 48)⁻¹ • S - G := by
    rw [h, smul_add, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]; abel
  rw [e1]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 ?_)) h3)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), inv_mul_le_iff₀ ht]
  exact h2

theorem drift_bound {t c B : ℝ} (ht : 0 < t) {F v : Jt J e e'} {ζ : EuclideanSpace ℝ (Bx J e e')} (h : ‖v + (t ^ 48)⁻¹ • F‖ ≤ B)
    (h1 : c * t ^ 31 * ‖ζ‖ ^ 2 ≤ ⟪blocks F, ζ⟫) : ⟪ζ, blocks v⟫ ≤ -(c * (t ^ 17)⁻¹) * ‖ζ‖ ^ 2 + B * ‖ζ‖ := by
  have p : 0 < t ^ 48 := pow_pos ht 48
  have e1 : blocks v = blocks (v + (t ^ 48)⁻¹ • F) - (t ^ 48)⁻¹ • blocks F := by rw [blocks_add, blocks_smul, add_sub_cancel_right]
  have h2 : ⟪ζ, blocks (v + (t ^ 48)⁻¹ • F)⟫ ≤ B * ‖ζ‖ := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_blocks_le _).trans h) (norm_nonneg _)
  rw [e1, inner_sub_right, real_inner_smul_right, show ⟪ζ, blocks F⟫ = ⟪blocks F, ζ⟫ from real_inner_comm _ _]
  have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 p.le)
  have e2 : (t ^ 48)⁻¹ * (c * t ^ 31 * ‖ζ‖ ^ 2) = c * (t ^ 17)⁻¹ * ‖ζ‖ ^ 2 := by
    rw [show (48 : ℕ) = 31 + 17 from rfl, pow_add]; field_simp
  rw [e2] at h3
  linarith

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- **l. 17985–17988** at one time: the velocity up to the force from `J₀` -/
theorem label_force (Ccut K₀ : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), 0 ≤ cP Ccut t C ∧ (Z.en ≤ K₀ →
    ∀ᵐ w ∂Λ.P, ‖Z.V w + (t ^ 48)⁻¹ • gradient (D.J0 Z.ε t) (Z.X w)‖ ≤ cP Ccut t C * (t ^ 4)⁻¹ * (1 + Z.v)) := by
  obtain ⟨C₁, t₁, t10, h1⟩ := gradient_flow s hcs Ccut
  obtain ⟨t₂, t20, t21, h2⟩ := state_ball (s := s) hcs.1 Ccut
  obtain ⟨M, t₃, t30, h3⟩ := state_moments s hcs Ccut
  obtain ⟨M', hM'⟩ := top_bounded (D := D) M
  obtain ⟨C₂, C₂1, N, hN⟩ := monomial_bounds (orders J e e' 1 49)
  obtain ⟨C₃, C₃1, N', hN'⟩ := bas_bounds s (orders J e e' 1 48)
  obtain ⟨C₄, t₄, t40, h4⟩ := sharp s hcs Ccut K₀
  set n : ℝ := √((orders J e e' 1 48).card : ℝ) with hn
  have n0 : 0 ≤ n := Real.sqrt_nonneg _
  have pa : ∀ C, Pl Ccut fun t => |cP Ccut t C| := fun C => (Pl.self C).mono fun t _ => (abs_abs _).le
  obtain ⟨C, -, hC⟩ : Pl Ccut fun t => |cP Ccut t C₁| + C₃ * (3 * EndText.cutL Ccut t) ^ N' * (n * (2 * |cP Ccut t C₄|)) + (orders J e e' 1 49).card * (|M'| * (C₂ * (3 * EndText.cutL Ccut t) ^ N)) :=
    ((pa C₁).add (Pl.mul (by pl) ((Pl.const _).mul ((Pl.const _).mul (pa C₄))))).add (by pl)
  refine ⟨C, min (min t₁ t₂) (min t₃ t₄), lt_min (lt_min t10 t20) (lt_min t30 t40), fun t ht ht₁ => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, ⟨g1, g2⟩, g3, g4⟩ := ht
  intro Λ Z
  obtain ⟨L1, ball⟩ := h2 t ⟨t0, g2⟩ Λ Z
  have hL : 0 ≤ EndText.cutL Ccut t := by linarith
  have hc := hC t hL
  refine ⟨(abs_nonneg _).trans hc, fun hen => ?_⟩
  have t1 : t ≤ 1 := (g2.trans_le t21).le
  have p := pow_pos t0 48
  have m := (h3 t ⟨t0, g3⟩ ht₁ Λ Z).1
  have b := (hM' t ⟨t0, ht₁⟩ _ m).2
  obtain ⟨-, -, sR, sA⟩ := h4 t ⟨t0, g4⟩ ht₁ Λ Z hen
  have v0 := Z.v_nonneg
  have S1 : ∑ γ ∈ orders J e e' 1 48, |Z.lam γ| ≤ t ^ 48 * (n * (2 * |cP Ccut t C₄|) * ((t ^ 4)⁻¹ * (1 + Z.v))) := by
    have q1 : √(∑ γ ∈ orders J e e' 1 48, Z.lam γ ^ 2) ≤ Z.ln s.idxA + Z.ln s.idxR := by
      refine Real.sqrt_le_iff.2 ⟨add_nonneg (Z.ln_nonneg _) (Z.ln_nonneg _), ?_⟩
      rw [sum_AR s, Finset.sum_coe_sort s.idxA fun γ => Z.lam γ ^ 2, Finset.sum_coe_sort s.idxR fun γ => Z.lam γ ^ 2, ← Z.ln_sq, ← Z.ln_sq]
      nlinarith [mul_nonneg (Z.ln_nonneg s.idxA) (Z.ln_nonneg s.idxR)]
    have t44 : t ^ 48 * (t ^ 4)⁻¹ = t ^ 44 := by rw [show (48 : ℕ) = 44 + 4 from rfl, pow_add, mul_inv_cancel_right₀ (pow_pos t0 4).ne']
    have q2 : Z.ln s.idxA ≤ |cP Ccut t C₄| * (t ^ 44 * (1 + Z.v)) := sA.trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have q3 : Z.ln s.idxR ≤ |cP Ccut t C₄| * (t ^ 44 * (1 + Z.v)) := sR.trans (by
      rw [mul_assoc]
      exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0.le t1 (by norm_num)) (by linarith)) (by positivity) (abs_nonneg _))
    calc _ ≤ n * √(∑ γ ∈ orders J e e' 1 48, Z.lam γ ^ 2) := sum_abs_le_card _ _
      _ ≤ n * (2 * (|cP Ccut t C₄| * (t ^ 44 * (1 + Z.v)))) := mul_le_mul_of_nonneg_left (by linarith) n0
      _ = _ := by rw [← t44]; ring
  obtain ⟨k, hk⟩ : ∃ k, k = (t ^ 4)⁻¹ * (1 + Z.v) := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by
    rw [hk]
    exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ (pow_pos t0 4)).2 (pow_le_one₀ t0.le t1)) (by linarith)
  rw [← hk] at S1
  obtain ⟨B₁, hB₁⟩ : ∃ B, B = C₃ * (3 * EndText.cutL Ccut t) ^ N' := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B, B = ((orders J e e' 1 49).card : ℝ) * (|M'| * (C₂ * (3 * EndText.cutL Ccut t) ^ N)) := ⟨_, rfl⟩
  have B₁0 : 0 ≤ B₁ := by rw [hB₁]; positivity
  have B₂0 : 0 ≤ B₂ := by rw [hB₂]; positivity
  dsimp only at hc
  rw [← hB₁, ← hB₂] at hc
  filter_upwards [h1 t ⟨t0, g1⟩ ht₁ Λ Z, ball] with w hw hb
  have hG : ‖∑ α ∈ orders J e e' 1 49, D.bregD t 49 α (Λ.dRaw Z.X) • gradient (monomialAt α) (Z.X w)‖ ≤ B₂ := by
    rw [hB₂, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (((b α hα).1).trans (le_abs_self _)) ((hN α hα).grad _ (by linarith) _ hb.1) (norm_nonneg _) (abs_nonneg _)
  have hS : ‖∑ γ ∈ orders J e e' 1 48, Z.lam γ • gradient (s.bas γ) (Z.X w)‖ ≤ t ^ 48 * (B₁ * (n * (2 * |cP Ccut t C₄|)) * k) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ γ ∈ orders J e e' 1 48, |Z.lam γ| * B₁ := Finset.sum_le_sum fun γ hγ => by
          rw [norm_smul, Real.norm_eq_abs, hB₁]
          exact mul_le_mul_of_nonneg_left ((hN' γ hγ).grad _ (by linarith) _ hb.1) (abs_nonneg _)
      _ = (∑ γ ∈ orders J e e' 1 48, |Z.lam γ|) * B₁ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right S1 B₁0).trans (le_of_eq (by ring))
  have := force_split p (show Λ.gradE Z.ε t Z.X w = _ from by rw [Space.gradE, Z.sum_lam]) hw hS hG
  refine this.trans ?_
  rw [show cP Ccut t C * (t ^ 4)⁻¹ * (1 + Z.v) = cP Ccut t C * k from by rw [hk]; ring]
  have x1 : cP Ccut t C₁ * t ≤ |cP Ccut t C₁| * k := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self _) t0.le).trans (mul_le_mul_of_nonneg_left (t1.trans k1) (abs_nonneg _))
  have x2 : B₂ ≤ B₂ * k := le_mul_of_one_le_right B₂0 k1
  have x3 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc) (zero_le_one.trans k1)
  linarith

/-- the drift of the block deviation at one time -/
theorem label_drift (Ccut K₀ : ℝ) : ∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), 0 ≤ cP Ccut t C ∧ (Z.en ≤ K₀ →
    ∀ᵐ w ∂Λ.P, ⟪Z.zeta w, blocks (Z.V w)⟫ ≤ -(c * (t ^ 17)⁻¹) * ‖Z.zeta w‖ ^ 2 + cP Ccut t C * (t ^ 4)⁻¹ * (1 + Z.v) * ‖Z.zeta w‖) := by
  obtain ⟨C, t₁, t10, h1⟩ := label_force s hcs Ccut K₀
  obtain ⟨r₀, c, _, t₂, r0, c0, t20, h2⟩ := old_J (D := D)
  obtain ⟨t₃, t30, ht₃⟩ : ∃ t₃ : ℝ, 0 < t₃ ∧ ∀ t ∈ Ioo 0 t₃, t ^ (17 / 4 : ℝ) ≤ r₀ := by
    have h : Tendsto (fun t : ℝ => t ^ (17 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const (0 : ℝ) (17 / 4) (.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t₃, h3, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually (ge_mem_nhds r0))
    exact ⟨t₃, h3, fun t ht => h4 ht⟩
  refine ⟨c, C, min t₁ (min t₂ t₃), c0, lt_min t10 (lt_min t20 t30), fun t ht ht₁ => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, g1, g2, g3⟩ := ht
  intro Λ Z
  obtain ⟨p, h1⟩ := h1 t ⟨t0, g1⟩ ht₁ Λ Z
  refine ⟨p, fun hen => ?_⟩
  filter_upwards [h1 hen, Z.block] with w a1 a2
  exact drift_bound t0 a1 ((h2 t ⟨t0, g2⟩ ht₁ Z.ε Z.coeff (Λ.lab w).1).2 (Z.X w) (a2.trans (ht₃ t ⟨t0, g3⟩))).2.2.2.1

omit hcs in
theorem Run.measurable_v {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T) : Measurable fun u => (R.st u).v := by
  have h1 : Measurable fun u => ∫ w, ‖(R.st u).V w‖ ^ 2 ∂Λ.P := ((R.measV.norm.pow_const 2).stronglyMeasurable.integral_prod_right' (f := fun z : ℝ × Λ.Ω => ‖(R.st z.1).V z.2‖ ^ 2)).measurable
  exact h1.sqrt

omit hcs in
theorem Run.integrable_v {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T) (b c : ℝ) : IntervalIntegrable (fun u => (R.st u).v) volume b c := by
  obtain ⟨K, hK⟩ := speed_uniform D Ccut t
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc b c)) := isFiniteMeasure_restrict.2 (by simp [uIoc])
  refine Integrable.of_bound R.measurable_v.aestronglyMeasurable K (.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (R.st u).v_nonneg]
  exact (pow_le_pow_iff_left₀ (R.st u).v_nonneg K.2 two_ne_zero).1 ((R.st u).v_sq_le (hK s cs Λ _))

omit hcs in
/-- the block deviation as a curve with a measurable version of the site -/
theorem Run.zeta_eqn {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T) : ∀ᵐ w ∂Λ.P, IntervalIntegrable (fun u => blocks ((R.st u).V w)) volume 0 T ∧
    ∀ u ∈ Icc 0 T, (R.st u).zeta w = (R.st 0).zeta w + ∫ v in (0 : ℝ)..u, blocks ((R.st v).V w) := by
  let L : Jt J e e' →L[ℝ] EuclideanSpace ℝ (Bx J e e') := LinearMap.toContinuousLinearMap { toFun := blocks, map_add' := blocks_add, map_smul' := blocks_smul }
  have hL : ∀ x, L x = blocks x := fun _ => rfl
  filter_upwards [R.eqn' le_rfl R.time le_rfl] with w hw
  have i : IntervalIntegrable (fun u => blocks ((R.st u).V w)) volume 0 T := ⟨L.integrable_comp hw.1.1, L.integrable_comp hw.1.2⟩
  refine ⟨i, fun u hu => ?_⟩
  have iu : IntervalIntegrable (fun u => (R.st u).V w) volume 0 u := hw.1.mono_set (by rw [uIcc_of_le R.time, uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)
  have h1 := L.intervalIntegral_comp_comm iu
  simp only [hL] at h1
  rw [State.zeta, State.zeta, hw.2 u hu, blocks_add, h1]
  abel

omit hcs in
/-- an inequality at each time for almost every label holds for almost every label at almost every time -/
theorem Run.ae_swap {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T) {A B : ℝ}
    (h : ∀ u ∈ Icc 0 T, ∀ᵐ w ∂Λ.P, ⟪(R.st u).zeta w, blocks ((R.st u).V w)⟫ ≤ -A * ‖(R.st u).zeta w‖ ^ 2 + B * (1 + (R.st u).v) * ‖(R.st u).zeta w‖) :
    ∀ᵐ w ∂Λ.P, ∀ᵐ u, u ∈ Icc 0 T → ⟪(R.st u).zeta w, blocks ((R.st u).V w)⟫ ≤ -A * ‖(R.st u).zeta w‖ ^ 2 + B * (1 + (R.st u).v) * ‖(R.st u).zeta w‖ := by
  have as := Λ.aemeas_site D.site
  obtain ⟨z, mz, ez⟩ := as
  have mv := R.measurable_v
  have mζ : Measurable fun p : ℝ × Λ.Ω => blocks ((R.st p.1).X p.2) - z p.2 := (continuous_blocks.measurable.comp R.measX).sub (mz.comp measurable_snd)
  have mV : Measurable fun p : ℝ × Λ.Ω => blocks ((R.st p.1).V p.2) := continuous_blocks.measurable.comp R.measV
  have mS : MeasurableSet {p : ℝ × Λ.Ω | ⟪blocks ((R.st p.1).X p.2) - z p.2, blocks ((R.st p.1).V p.2)⟫ ≤ -A * ‖blocks ((R.st p.1).X p.2) - z p.2‖ ^ 2 + B * (1 + (R.st p.1).v) * ‖blocks ((R.st p.1).X p.2) - z p.2‖} :=
    measurableSet_le (mζ.inner mV) (((mζ.norm.pow_const 2).const_mul _).add ((((mv.comp measurable_fst).const_add 1).const_mul B).mul mζ.norm))
  have h1 : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ᵐ w ∂Λ.P, ⟪blocks ((R.st u).X w) - z w, blocks ((R.st u).V w)⟫ ≤ -A * ‖blocks ((R.st u).X w) - z w‖ ^ 2 + B * (1 + (R.st u).v) * ‖blocks ((R.st u).X w) - z w‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    filter_upwards [h u hu, ez] with w hw e1
    rw [← e1]; exact hw
  filter_upwards [(Measure.ae_ae_comm mS).1 h1, ez] with w hw e1
  rw [← e1] at hw
  exact (ae_restrict_iff' measurableSet_Icc).1 hw

/-- **l. 17976–17992**: the decay of the block deviation on almost every label -/
theorem label_decay : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ →
    ∀ (Λ : D.Space) (T : ℝ) (R : Run s cs Ccut t Λ T), ∀ᵐ w ∂Λ.P, ∀ r ∈ Icc 0 T, ‖(R.st r).zeta w‖ ≤
      Real.exp (-c * (t ^ 17)⁻¹ * r) * ‖(R.st 0).zeta w‖ +
        cP Ccut t C * (t ^ 4)⁻¹ * ∫ u in (0 : ℝ)..r, Real.exp (-c * (t ^ 17)⁻¹ * (r - u)) * (1 + (R.st u).v) := by
  obtain ⟨Cc, h0⟩ := speed s hcs
  refine ⟨Cc, fun Ccut hC => ?_⟩
  obtain ⟨K₀, _, t₁, t10, h1⟩ := h0 Ccut hC
  obtain ⟨c, C, t₂, c0, t20, h2⟩ := label_drift s hcs Ccut K₀
  refine ⟨c, C, min t₁ t₂, c0, lt_min t10 t20, fun t ht ht₁ Λ T R => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, g1, g2⟩ := ht
  have hen := (h1 t ⟨t0, g1⟩ ht₁ Λ T R).1
  have h2 := h2 t ⟨t0, g2⟩ ht₁ Λ
  have p := (h2 (R.st 0)).1
  set A := c * (t ^ 17)⁻¹ with hA
  have A0 : 0 ≤ A := by positivity
  set B := cP Ccut t C * (t ^ 4)⁻¹ with hB
  have B0 : 0 ≤ B := mul_nonneg p (by positivity)
  have iv : IntervalIntegrable (fun u => B * (1 + (R.st u).v)) volume 0 T := (intervalIntegrable_const.add (R.integrable_v 0 T)).const_mul B
  filter_upwards [R.ae_swap fun u hu => (h2 (R.st u)).2 (hen u hu), R.zeta_eqn] with w hw e1 r hr
  have := decay_of_drift R.time A0 e1.1 e1.2 iv (fun u => mul_nonneg B0 (add_nonneg zero_le_one (R.st u).v_nonneg)) hw r hr
  refine this.trans (le_of_eq ?_)
  have eA : ∀ x, -A * x = -c * (t ^ 17)⁻¹ * x := fun x => by rw [hA]; ring
  simp only [eA]
  rw [← intervalIntegral.integral_const_mul]
  refine congrArg₂ (fun a b : ℝ => a + b) rfl (intervalIntegral.integral_congr fun u _ => ?_)
  ring

/-- **l. 18001–18004, (ng:eq:supz)** -/
theorem block_confined : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ)
    (R : Run s cs Ccut t Λ T), t ^ 26 + cP Ccut t C * t ^ (9 / 2 : ℝ) < 1 / 2 * t ^ (17 / 4 : ℝ) ∧
      ∀ r ∈ Icc 0 T, ∀ᵐ w ∂Λ.P, ‖(R.st r).zeta w‖ ≤ t ^ 26 + cP Ccut t C * t ^ (9 / 2 : ℝ) := by
  obtain ⟨Cc, h0⟩ := label_decay s hcs
  obtain ⟨Cc', h0'⟩ := speed s hcs
  refine ⟨max Cc (max Cc' 1), fun Ccut hC => ?_⟩
  have C0 : 0 < Ccut := one_pos.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans hC))
  obtain ⟨c, C₁, t₁, c0, t10, h1⟩ := h0 Ccut ((le_max_left _ _).trans hC)
  obtain ⟨_, K, t₂, t20, h2⟩ := h0' Ccut ((le_max_left _ _).trans ((le_max_right _ _).trans hC))
  obtain ⟨C₂, h3⟩ := decay_kernel c0 K
  have pa : ∀ C, Pl Ccut fun t => |cP Ccut t C| := fun C => (Pl.self C).mono fun t _ => (abs_abs _).le
  obtain ⟨C, -, hP⟩ : Pl Ccut fun t => |cP Ccut t C₁| * |C₂| := (pa C₁).mul (Pl.const _)
  obtain ⟨t₃, t30, h4⟩ := (Pl.self (Ccut := Ccut) C).small (s := 1 / 4) (by norm_num) (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨t₄, t40, t41, h5⟩ := cut_large C0 0
  refine ⟨C, min (min t₁ t₂) (min t₃ (min t₄ (1 / 2))), lt_min (lt_min t10 t20) (lt_min t30 (lt_min t40 (by norm_num))), fun t ht ht₁ Λ T R => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, ⟨g1, g2⟩, g3, g4, g5⟩ := ht
  have hL := h5 t ⟨t0, g4⟩
  have t1 : t ≤ 1 := by linarith
  have hc := (le_abs_self _).trans (hP t hL)
  have h4 := h4 t ⟨t0, g3⟩ hL
  have p17 : 0 < t ^ (17 / 4 : ℝ) := Real.rpow_pos_of_pos t0 _
  have e1 : t ^ (9 / 2 : ℝ) = t ^ (1 / 4 : ℝ) * t ^ (17 / 4 : ℝ) := by rw [← Real.rpow_add t0]; norm_num
  have e2 : (t ^ 4)⁻¹ * t ^ (17 / 2 : ℝ) = t ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg t0.le, ← Real.rpow_add t0]; norm_num
  refine ⟨?_, fun r hr => ?_⟩
  · have a1 : cP Ccut t C * t ^ (9 / 2 : ℝ) ≤ 1 / 8 * t ^ (17 / 4 : ℝ) := by
      rw [e1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg t0.le _)).trans h4) p17.le
    have a2 : t ^ 26 ≤ 1 / 4 * t ^ (17 / 4 : ℝ) := by
      have b1 : t ^ 26 ≤ t ^ (2 : ℝ) * t ^ (17 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add t0]
        exact Real.rpow_le_rpow_of_exponent_ge t0 t1 (by norm_num)
      refine b1.trans (mul_le_mul_of_nonneg_right ?_ p17.le)
      rw [Real.rpow_two]; nlinarith
    linarith
  · filter_upwards [h1 t ⟨t0, g1⟩ ht₁ Λ T R, R.start] with w hw hs
    have k := h3 t ⟨t0, t1⟩ T (fun u => (R.st u).v) (fun u => (R.st u).v_nonneg) (R.integrable_v_sq 0 T) R.measurable_v (h2 t ⟨t0, g2⟩ ht₁ Λ T R).2 r hr
    have k0 : 0 ≤ ∫ u in (0 : ℝ)..r, Real.exp (-c * (t ^ 17)⁻¹ * (r - u)) * (1 + (R.st u).v) :=
      intervalIntegral.integral_nonneg hr.1 fun u _ => mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (R.st u).v_nonneg)
    have q0 : 0 ≤ (t ^ 4)⁻¹ := by positivity
    have q1 : 0 ≤ t ^ (17 / 2 : ℝ) := Real.rpow_nonneg t0.le _
    refine (hw r hr).trans (add_le_add ?_ ?_)
    · refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans hs.1
      have : 0 ≤ c * (t ^ 17)⁻¹ * r := mul_nonneg (by positivity) hr.1
      linarith
    · calc _ ≤ |cP Ccut t C₁| * (t ^ 4)⁻¹ * (|C₂| * t ^ (17 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) q0) (k.trans (mul_le_mul_of_nonneg_right (le_abs_self _) q1)) k0 (by positivity)
        _ = |cP Ccut t C₁| * |C₂| * ((t ^ 4)⁻¹ * t ^ (17 / 2 : ℝ)) := by ring
        _ ≤ _ := by rw [e2]; exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg t0.le _)

end SGF.SlowText.Data
