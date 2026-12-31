module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Strict.RowPotential
import SinkhornGradientFlow.Plans.ConditionalMeanSpec

/-! # Two-sided curvature of the block potential

For (ng:eq:old-J), manuscript l. 17676-17693, with `∇J = -V`
(l. 17674) and the formula for `J` at l. 15512. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν p : PTwo V}

/-- `∇w_{q,ν} = B_{q,ν}/ε` -/
theorem hasFDerivAt_mul_logPartition (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : V) :
    HasFDerivAt (fun x => ε.1 * logPartition ε q ν x) (innerSL ℝ (condMean ε q ν x)) x := by
  obtain ⟨f, g, h, hw⟩ := (existsUnique_logPartition ε q ν).choose_spec.1
  have hR := h.rowFinite hν
  have e : (fun x => ε.1 * logPartition ε q ν x) = fun x => rowPotential ε ν g x - rowPotential ε ν g 0 := by
    funext x
    have h1 := rowMass_pos x (hR x).1
    have h2 := rowMass_pos 0 (hR 0).1
    change ε.1 * logPartition ε q ν x = _
    rw [logPartition, hw x, Real.log_div h1.ne' h2.ne', mul_sub]
    rfl
  rw [e]
  exact (h.hasFDerivAt_rowPotential hν x).sub_const _

/-- `∇J = -V` -/
theorem hasFDerivAt_energyJ (hp : HasGaussianMoment p.meas) (x : V) :
    HasFDerivAt (energyJ ε q p) (innerSL ℝ (-velocity ε q p x)) x := by
  have h := (hasFDerivAt_mul_logPartition (ε := ε) (q := q) (ν := q) (Or.inr rfl) x).sub
    (hasFDerivAt_mul_logPartition (ε := ε) (q := q) (ν := p) (Or.inl hp) x)
  have e1 : energyJ ε q p = (fun x => ε.1 * logPartition ε q q x) - fun x => ε.1 * logPartition ε q p x := by
    funext x; exact mul_sub _ _ _
  rw [e1]
  convert h using 1
  rw [← map_sub, velocity, neg_sub]

theorem gradient_energyJ (hp : HasGaussianMoment p.meas) (x : V) : gradient (energyJ ε q p) x = -velocity ε q p x := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
  convert hasFDerivAt_energyJ (ε := ε) (q := q) hp x using 1
  ext v; simp

theorem contDiff_energyJ (hp : HasGaussianMoment p.meas) : ContDiff ℝ 2 (energyJ ε q p) := by
  have hV : ContDiff ℝ 1 (velocity ε q p) := contDiffOn_univ.1 ((analyticOnNhd_velocity ε q hp).contDiffOn uniqueDiffOn_univ)
  refine contDiff_succ_iff_hasFDerivAt.2 ⟨fun x => innerSL ℝ (-velocity ε q p x), ?_, hasFDerivAt_energyJ hp⟩
  exact (innerSL ℝ).contDiff.comp hV.neg

/-- `D²J = -DV` -/
theorem iteratedFDeriv_two_energyJ (hp : HasGaussianMoment p.meas) (x u : V) :
    iteratedFDeriv ℝ 2 (energyJ ε q p) x ![u, u] = -⟪fderiv ℝ (velocity ε q p) x u, u⟫ := by
  have hV : ContDiff ℝ 1 (velocity ε q p) := contDiffOn_univ.1 ((analyticOnNhd_velocity ε q hp).contDiffOn uniqueDiffOn_univ)
  have e : fderiv ℝ (energyJ ε q p) = fun x => innerSL ℝ (-velocity ε q p x) := funext fun x => (hasFDerivAt_energyJ hp x).fderiv
  have h1 : HasFDerivAt (fun x => innerSL ℝ (-velocity ε q p x)) ((innerSL ℝ).toContinuousLinearMap.comp (-fderiv ℝ (velocity ε q p) x)) x :=
    (innerSL ℝ).hasFDerivAt.comp x ((hV.differentiable one_ne_zero x).hasFDerivAt.neg)
  rw [iteratedFDeriv_two_apply, e, h1.fderiv]
  simp

end general

/-- the block targets have Gaussian moments -/
theorem IsBlockFamily.hasGaussianMoment {J e : ℕ} [NeZero J] {S : SiteArray J e} {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ}
    {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ} (h : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) {t : ℝ} (ht : t ∈ Ioo 0 t₁) :
    HasGaussianMoment (p t).meas := by
  have hr : Continuous (r t) := (h.analytic t ht).continuous
  have h0 : ∀ x, 0 < r t x := h.pos t ht
  have hup : ∀ x, r t x ≤ Ck 0 * gaussDensity x := fun x => by
    have hg : 0 < gaussDensity x := by unfold gaussDensity; positivity
    have h1 := h.upper t ht 0 x
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (div_nonneg (h0 x).le hg.le), div_le_iff₀ hg] at h1
    exact h1
  refine ⟨1 / 4, by norm_num, ?_⟩
  rw [h.density t ht, integrable_withDensity_iff_integrable_smul' hr.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hG : Integrable fun x : Blk J e => Real.exp (-(1 / 4) * ‖x‖ ^ 2) := by
    have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Blk J e) (b := 1 / 4) (by norm_num) 0 0).norm
    refine h1.congr (ae_of_all _ fun x => ?_)
    simp only [Complex.norm_exp, zero_mul, add_zero]
    congr 1
    rw [← Complex.ofReal_pow, show (-(1 / 4) : ℂ) = ((-(1 / 4) : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hI := hG.const_mul
    (Ck 0 * (√(2 * Real.pi))⁻¹ ^ Fintype.card (Fin (J - 1) ⊕ Fin e))
  refine hI.mono' ((hr.measurable.ennreal_ofReal.ennreal_toReal.smul (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [ENNReal.toReal_ofReal (h0 x).le, smul_eq_mul, norm_mul, Real.norm_of_nonneg (h0 x).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ Ck 0 * gaussDensity x * Real.exp (1 / 4 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_right (hup x) (Real.exp_pos _).le
    _ = _ := by
      rw [gaussDensity, mul_assoc, mul_assoc, ← Real.exp_add, ← mul_assoc]
      congr 2; ring

theorem block_curvature {J e : ℕ} [NeZero J] {S : SiteArray J e} {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ}
    {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ} (hθ : 0 < θ₀)
    (h : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) (hf : IsFlat S t₁ p) :
    ∃ R > 0, ∀ t ∈ Ioo 0 t₁, ∀ (ε : Coeff) (q : PTwo (Blk J e)), ε.1 = t⁻¹ → q.meas = S.law →
      ContDiff ℝ 2 (energyJ ε q (p t)) ∧ (∀ x, gradient (energyJ ε q (p t)) x = -velocity ε q (p t) x) ∧
      ∀ i, gradient (energyJ ε q (p t)) (S.x i) = 0 ∧ ∀ x, ‖x - S.x i‖ ≤ R → ∀ u,
        θ₀ / 2 * t ^ 31 * ‖u‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (energyJ ε q (p t)) x ![u, u] ∧
        iteratedFDeriv ℝ 2 (energyJ ε q (p t)) x ![u, u] ≤ 3 * θ₀ / 2 * t ^ 31 * ‖u‖ ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i, ‖S.x i‖ ≤ M := (Set.finite_range fun i => ‖S.x i‖).bddAbove.imp fun M hM i => hM ⟨i, rfl⟩
  obtain ⟨K, hK⟩ := hf (M + 1)
  have hK0 : 0 < max 1 K := lt_max_of_lt_left one_pos
  refine ⟨min 1 (θ₀ / (2 * max 1 K)), lt_min one_pos (by positivity), fun t ht ε q hε hq => ?_⟩
  have hp := h.hasGaussianMoment ht
  have ht31 : 0 < t ^ 31 := pow_pos ht.1 31
  refine ⟨contDiff_energyJ hp, gradient_energyJ hp, fun i => ⟨?_, fun x hx u => ?_⟩⟩
  · rw [gradient_energyJ hp, ((h.stationary t ht ε q hε hq).1 i).1, neg_zero]
  have hV : ContDiff ℝ 2 (velocity ε q (p t)) := contDiffOn_univ.1 ((analyticOnNhd_velocity ε q hp).contDiffOn uniqueDiffOn_univ)
  have hD : ContDiff ℝ 1 (fderiv ℝ (velocity ε q (p t))) := hV.fderiv_right (by norm_num)
  have hx1 : ‖x - S.x i‖ ≤ 1 := hx.trans (min_le_left _ _)
  have hx2 : ‖x - S.x i‖ * max 1 K ≤ θ₀ / 2 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hx.trans (min_le_right _ _))
    linarith
  have h2 : ‖fderiv ℝ (velocity ε q (p t)) x - fderiv ℝ (velocity ε q (p t)) (S.x i)‖ ≤ K * t ^ 31 * ‖x - S.x i‖ := by
    refine (convex_closedBall (0 : Blk J e) (M + 1)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y _ => hD.differentiable one_ne_zero y) (fun y hy => ?_) ?_ ?_
    · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hK t ht ε q hε hq 2 le_rfl y (mem_closedBall_zero_iff.1 hy)
    · exact mem_closedBall_zero_iff.2 ((hM i).trans (by linarith))
    · refine mem_closedBall_zero_iff.2 ?_
      have := norm_add_le (x - S.x i) (S.x i)
      rw [sub_add_cancel] at this
      linarith [hM i]
  have h3 : ‖fderiv ℝ (velocity ε q (p t)) x - fderiv ℝ (velocity ε q (p t)) (S.x i)‖ ≤ θ₀ / 2 * t ^ 31 := by
    refine h2.trans ?_
    calc _ ≤ max 1 K * t ^ 31 * ‖x - S.x i‖ := by gcongr; exact le_max_right _ _
      _ = ‖x - S.x i‖ * max 1 K * t ^ 31 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx2 ht31.le
  have h4 : |⟪(fderiv ℝ (velocity ε q (p t)) x - fderiv ℝ (velocity ε q (p t)) (S.x i)) u, u⟫| ≤ θ₀ / 2 * t ^ 31 * ‖u‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ θ₀ / 2 * t ^ 31 * ‖u‖ * ‖u‖ := by gcongr; exact ContinuousLinearMap.le_of_opNorm_le _ h3 u
      _ = _ := by ring
  rw [sub_apply, inner_sub_left, ((h.stationary t ht ε q hε hq).1 i).2 u, real_inner_smul_left, real_inner_self_eq_norm_sq] at h4
  rw [iteratedFDeriv_two_energyJ hp]
  obtain ⟨h5, h6⟩ := abs_le.1 h4
  constructor <;> nlinarith

end SGF
