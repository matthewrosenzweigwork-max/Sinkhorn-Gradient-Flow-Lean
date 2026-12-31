module
public import SinkhornGradientFlow.Linear.DirectionalLimit
public import SinkhornGradientFlow.Nested.LinearizedInverse

/-! # l. 5399–5455: the bound of the upper limit and the identification of the limit -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m L : ℝ} {ε : Coeff} {p : PTwo V} {U : V → ℝ} {f g : V → ℝ} {H J : V → V} {w₁ w₂ : V → ℝ}

/-- both conditional means of `r` under the self plan vanish -/
def IsCentred (ε : Coeff) (p : PTwo V) (f g : V → ℝ) (r : V × V → ℝ) : Prop :=
  (∀ᵐ x ∂p.meas, ∫ y, r (x, y) ∂(rowLaw ε p g x) = 0) ∧ ∀ᵐ y ∂p.meas, ∫ x, r (x, y) ∂(rowLaw ε p f y) = 0

/-- `Z = 𝖯 D`: the orthogonal projection of `D` in `L²(π)` onto the functions with vanishing conditional means -/
def IsProjection (ε : Coeff) (p : PTwo V) (f g : V → ℝ) (D Z : V × V → ℝ) : Prop :=
  MemLp Z 2 (optimalPlan ε p p) ∧ IsCentred ε p f g Z ∧
    ∀ r : V × V → ℝ, MemLp r 2 (optimalPlan ε p p) → IsCentred ε p f g r → ∫ z, (D z - Z z) * r z ∂(optimalPlan ε p p) = 0

/-- a function `D - a(X) - b(Y)` with vanishing conditional means is `𝖯 D` -/
theorem isProjection_centredPart (hm : 0 < m) (hU : IsPotential m L p U) (hfg : IsDualPair ε p p f g)
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) (h₁ : MemLp w₁ 2 p.meas) (h₂ : MemLp w₂ 2 p.meas)
    (e₁ : ∀ᵐ x ∂p.meas, w₁ x + avg ε p w₂ x = score U H x) (e₂ : ∀ᵐ x ∂p.meas, w₂ x + avg ε p w₁ x = score U J x) :
    IsProjection ε p f g (fun z => (ε.1)⁻¹ * (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫)) (centredPart ε p U H J w₁ w₂) := by
  have hG := hU.isStronglyLogConcave.hasGaussianMoment hm
  have hfst : MeasurePreserving Prod.fst (optimalPlan ε p p) p.meas := ⟨measurable_fst, (isCoupling_optimalPlan ε p p).fst_eq⟩
  have hsnd : MeasurePreserving Prod.snd (optimalPlan ε p p) p.meas := ⟨measurable_snd, (isCoupling_optimalPlan ε p p).snd_eq⟩
  have ma := memLp_sideTerm (ε := ε) hU hH hHc h₁
  have mb := memLp_sideTerm (ε := ε) hU hJ hJc h₂
  have hab : ∀ z : V × V, (ε.1)⁻¹ * (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫) - centredPart ε p U H J w₁ w₂ z = sideTerm ε p U H w₁ z.1 + sideTerm ε p U J w₂ z.2 :=
    fun z => by rw [centredPart]; ring
  have hrow : ∀ {k l : V → ℝ}, IsDualPair ε p p k l → ∀ (F : V → ℝ) x, ∫ y, F y ∂(rowLaw ε p l x) = ∫ y, kern ε p x y * F y ∂p.meas := fun h F x => by
    rw [h.rowLaw_eq (isDualPair_selfPot ε p) x, integral_rowLaw_selfPot]; rfl
  refine ⟨?_, ⟨?_, ?_⟩, fun r hr ⟨r1, r2⟩ => ?_⟩
  · have cH := hH.continuous
    have cJ := hJ.continuous
    obtain ⟨M, hM⟩ := hHc.exists_bound_of_continuous cH
    obtain ⟨N, hN⟩ := hJc.exists_bound_of_continuous cJ
    have k1 : MemLp (fun z : V × V => ⟪H z.1, z.2⟫) 2 (optimalPlan ε p p) := by
      refine (p.memLp_id.comp_measurePreserving hsnd).of_le_mul (c := M) (by fun_prop) (ae_of_all _ fun z => ?_)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    have k2 : MemLp (fun z : V × V => ⟪z.1, J z.2⟫) 2 (optimalPlan ε p p) := by
      refine (p.memLp_id.comp_measurePreserving hfst).of_le_mul (c := N) (by fun_prop) (ae_of_all _ fun z => ?_)
      exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hN _) (norm_nonneg _))).trans_eq (mul_comm _ _)
    exact (((k1.add k2).const_mul (ε.1)⁻¹).sub (ma.comp_measurePreserving hfst)).sub (mb.comp_measurePreserving hsnd)
  · simp only [hrow hfg]
    exact centredPart_centred hG hU hJ hJc h₂ e₁
  · simp only [centredPart_swap (ε := ε) (p := p) (U := U) H J w₁ w₂]
    simp only [hrow hfg.swap]
    exact centredPart_centred hG hU hH hHc h₁ e₂
  · simp only [hab, add_mul]
    obtain ⟨i1, z1⟩ := integral_fst_mul_eq_zero hfg hr ma r1
    have hsw := measurePreserving_swap_selfPlan ε p
    obtain ⟨i2, z2⟩ := integral_fst_mul_eq_zero hfg.swap (hr.comp_measurePreserving hsw) mb r2
    have i2' : Integrable (fun z : V × V => sideTerm ε p U J w₂ z.2 * r z) (optimalPlan ε p p) := by
      have := (hsw.integrable_comp i2.aestronglyMeasurable).2 i2
      refine this.congr (ae_of_all _ fun z => ?_)
      simp [Function.comp_apply]
    have z2' : ∫ z : V × V, sideTerm ε p U J w₂ z.2 * r z ∂(optimalPlan ε p p) = 0 := by
      rw [← z2, ← hsw.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
      exact integral_congr_ae (ae_of_all _ fun z => by simp [Function.comp_apply])
    rw [integral_add i1 i2', z1, z2', add_zero]

/-- the limit of the conditional means for a given solution of the marginal equations -/
theorem tendsto_displaced (hm : 0 < m) (hU : IsPotential m L p U) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) (h₁ : MemLp w₁ 2 p.meas) (h₂ : MemLp w₂ 2 p.meas)
    (h₁0 : ∫ x, w₁ x ∂p.meas = 0) (h₂0 : ∫ x, w₂ x ∂p.meas = 0) (e₁ : ∀ᵐ x ∂p.meas, w₁ x + avg ε p w₂ x = score U H x)
    (e₂ : ∀ᵐ x ∂p.meas, w₂ x + avg ε p w₁ x = score U J x) {q ν : ℝ → PTwo V} (hq : ∀ δ : ℝ, (q δ).meas = p.meas.map fun x => x + δ • H x)
    (hν : ∀ δ : ℝ, (ν δ).meas = p.meas.map fun x => x + δ • J x) :
    Tendsto (fun δ : ℝ => eLpNorm (fun x => δ⁻¹ • (condMean ε (q δ) (ν δ) (x + δ • H x) - condMean ε p p x) -
      (fderiv ℝ (condMean ε p p) x (H x) + ε.1 • gradient (avg ε p w₂) x)) 2 p.meas) (𝓝[≠] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  obtain ⟨η, hη, hηe⟩ := ofReal_bound he
  obtain ⟨δ₀, h0, D⟩ := exists_displaced_expansion (ε := ε) hm hU hH hHc hJ hJc h₁ h₂ h₁0 h₂0 e₁ e₂ hη
  have hnear : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), |δ| ≤ δ₀ := nhdsWithin_le_nhds (by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) h0] with δ hδ
    rwa [Metric.mem_closedBall, dist_zero_right] at hδ)
  filter_upwards [hnear, self_mem_nhdsWithin] with δ hδ hδ0
  have h1 := D δ hδ (q δ) (ν δ) (hq δ) (hν δ)
  have e3 : (fun x => δ⁻¹ • (condMean ε (q δ) (ν δ) (x + δ • H x) - condMean ε p p x) -
      (fderiv ℝ (condMean ε p p) x (H x) + ε.1 • gradient (avg ε p w₂) x)) =
      δ⁻¹ • fun x => condMean ε (q δ) (ν δ) (x + δ • H x) - condMean ε p p x -
        δ • (fderiv ℝ (condMean ε p p) x (H x) + ε.1 • gradient (avg ε p w₂) x) := funext fun x => by
    rw [Pi.smul_apply]
    conv_rhs => rw [smul_sub, inv_smul_smul₀ hδ0]
  rw [e3, eLpNorm_const_smul]
  refine le_trans ?_ hηe
  refine (mul_le_mul_of_nonneg_left h1 zero_le).trans_eq ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv]
  congr 1
  have : |δ| ≠ 0 := abs_ne_zero.2 hδ0
  field_simp

/-- **the identification of the limit**, l. 5415–5455, for every smooth compactly supported field `H`, with `q_δ = (Id + δH)_# p`,
`D_X = H(X)·Y/ε`, `D_Y = X·H(Y)/ε` and `a = P (I - P²)⁻¹ f_H` -/
theorem limit_identification (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) (hU : IsPotential m L p U) (hfg : IsDualPair ε p p f g)
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) :
    ∃ (a b : V → ℝ) (ZX : V × V → ℝ), MemLp a 2 p.meas ∧ MemLp b 2 p.meas ∧ ∫ x, a x ∂p.meas = 0 ∧
      -- `ZX = 𝖯 D_X` and `𝖯 D_Y = D_Y - a(X) - b(Y)`
      IsProjection ε p f g (fun z => (ε.1)⁻¹ * ⟪H z.1, z.2⟫) ZX ∧
      IsProjection ε p f g (fun z => (ε.1)⁻¹ * ⟪z.1, H z.2⟫) (fun z => (ε.1)⁻¹ * ⟪z.1, H z.2⟫ - a z.1 - b z.2) ∧
      -- the two limits, and their difference
      (∀ q : ℝ → PTwo V, (∀ δ : ℝ, (q δ).meas = p.meas.map fun x => x + δ • H x) →
        Tendsto (fun δ : ℝ => eLpNorm (fun x => δ⁻¹ • (condMean ε (q δ) p (x + δ • H x) - condMean ε p p x) -
          ∫ y, ZX (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x)) 2 p.meas) (𝓝[≠] 0) (𝓝 0) ∧
        Tendsto (fun δ : ℝ => eLpNorm (fun x => δ⁻¹ • (condMean ε (q δ) (q δ) (x + δ • H x) - condMean ε p p x) -
          (∫ y, H y ∂(rowLaw ε p g x) +
            ∫ y, (ZX (x, y) + ((ε.1)⁻¹ * ⟪x, H y⟫ - a x - b y)) • (y - condMean ε p p x) ∂(rowLaw ε p g x))) 2 p.meas) (𝓝[≠] 0) (𝓝 0) ∧
        Tendsto (fun δ : ℝ => eLpNorm (fun x => δ⁻¹ • velocity ε (q δ) p (x + δ • H x) -
          (-(∫ y, H y ∂(rowLaw ε p g x)) - ∫ y, ((ε.1)⁻¹ * ⟪x, H y⟫ - a x - b y) • (y - condMean ε p p x) ∂(rowLaw ε p g x))) 2 p.meas)
          (𝓝[≠] 0) (𝓝 0)) ∧
      -- the marginal equations
      (∀ x, a x + rowAverage ε p g b x = (ε.1)⁻¹ * ⟪x, ∫ y, H y ∂(rowLaw ε p g x)⟫) ∧
      (∀ᵐ y ∂p.meas, b y + rowAverage ε p g a y = (ε.1)⁻¹ * ⟪condMean ε p p y, H y⟫) ∧
      -- `(I - P²) a = P f_H`
      (∀ x, a x - rowAverage ε p g (rowAverage ε p g a) x = rowAverage ε p g (score U H) x) ∧
      -- `ε ∇a = PH + E[(Y - B(X)) 𝖯 D_Y | X]`
      (∀ x, ε.1 • gradient a x = ∫ y, H y ∂(rowLaw ε p g x) +
        ∫ y, ((ε.1)⁻¹ * ⟪x, H y⟫ - a x - b y) • (y - condMean ε p p x) ∂(rowLaw ε p g x)) ∧
      -- `-ε ∇a = 𝒜 H`
      ∀ (A : GradientFields p →L[ℝ] GradientFields p) (φ : V → ℝ) (hφ : IsTest φ), IsLinearization ε p U A → H = gradient φ →
        (A (hφ.field p)).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient a x := by
  have hε := ε.2
  have hsl := hU.isStronglyLogConcave
  have hG := hsl.hasGaussianMoment hm
  obtain ⟨u, ⟨hu, hu0, hue⟩, huu⟩ := mean_zero_solution (ε := ε) hm hmL hp (memLp_score hU hH hHc) (integral_score hU hH hHc)
  have hr : ∀ v, rowAverage ε p g v = avg ε p v := fun v => rowAverage_eq_avg hfg v
  have hrowV : ∀ (F : V → V) x, ∫ y, F y ∂(rowLaw ε p g x) = ∫ y, kern ε p x y • F y ∂p.meas := fun F x => by
    rw [hfg.rowLaw_eq (isDualPair_selfPot ε p) x, integral_rowLaw_selfPot]
  set a : V → ℝ := avg ε p u with ha
  have ha2 : MemLp a 2 p.meas := (integral_avg_sq_add_le (ε := ε) hm hsl hG hu).1
  have ha0 : ∫ x, a x ∂p.meas = 0 := (integral_avg (hu.integrable (by norm_num))).2.trans hu0
  have iu := hu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have ia := ha2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hn2 : MemLp (fun x => -a x) 2 p.meas := ha2.neg
  have hn0 : ∫ x, -a x ∂p.meas = 0 := by rw [integral_neg, ha0, neg_zero]
  have hs2 : MemLp (fun x => u x - a x) 2 p.meas := hu.sub ha2
  have hs0 : ∫ x, (u x - a x) ∂p.meas = 0 := by rw [integral_sub iu ia, hu0, ha0, sub_zero]
  have an : avg ε p (fun x => -a x) = fun x => -avg ε p a x := funext fun x => by
    simp only [avg, mul_neg]; exact integral_neg _
  have as : avg ε p (fun x => u x - a x) = fun x => a x - avg ε p a x := funext fun x => by
    simp only [ha, avg, mul_sub]
    exact integral_sub (integrable_kern_mul hG hu x) (integrable_kern_mul hG ha2 x)
  -- the field zero
  have z1 : ContDiff ℝ ∞ (fun _ : V => (0 : V)) := contDiff_const
  have z2 : HasCompactSupport (fun _ : V => (0 : V)) := HasCompactSupport.zero
  -- the equations for the three pairs of displacements
  have E1 : ∀ᵐ x ∂p.meas, u x + avg ε p (fun x => -a x) x = score U H x := hue.mono fun x hx => by rw [an, ← hx]; ring
  have E2 : ∀ᵐ x ∂p.meas, -a x + avg ε p u x = score U (fun _ => 0) x := ae_of_all _ fun x => by rw [score_zero]; ring
  have E3 : ∀ᵐ x ∂p.meas, (u x - a x) + avg ε p (fun x => u x - a x) x = score U H x := hue.mono fun x hx => by rw [as, ← hx]; ring
  set b : V → ℝ := sideTerm ε p U H u with hb
  have hb2 : MemLp b 2 p.meas := memLp_sideTerm hU hH hHc hu
  set ZX : V × V → ℝ := centredPart ε p U H (fun _ => 0) u (fun x => -a x) with hZX
  have s0 : ∀ x, sideTerm ε p U (fun _ => 0) (fun x => -a x) x = a x := fun x => by rw [sideTerm, score_zero, inner_zero_right]; ring
  have hZY : ∀ z : V × V, centredPart ε p U (fun _ => 0) H (fun x => -a x) u z = (ε.1)⁻¹ * ⟪z.1, H z.2⟫ - a z.1 - b z.2 := fun z => by
    rw [centredPart, s0, inner_zero_left, zero_add]
  have hsum : ∀ z : V × V, ZX z + ((ε.1)⁻¹ * ⟪z.1, H z.2⟫ - a z.1 - b z.2) = centredPart ε p U H H (fun x => u x - a x) (fun x => u x - a x) z := fun z => by
    simp only [hZX, hb, centredPart, inner_zero_right, sideTerm, score_zero]; ring
  -- the limits in the two forms
  have L1 : ∀ x, ∫ y, ZX (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x) =
      fderiv ℝ (condMean ε p p) x (H x) + ε.1 • gradient (avg ε p fun x => -a x) x := fun x => by
    have h := limit_eq (ε := ε) (H := H) (w₁ := u) hG hU z1 z2 hn2 x
    rw [← h, hrowV]
    simp only [smul_zero, integral_zero, zero_add, hZX]
  have L2 : ∀ x, ∫ y, H y ∂(rowLaw ε p g x) + ∫ y, (ZX (x, y) + ((ε.1)⁻¹ * ⟪x, H y⟫ - a x - b y)) • (y - condMean ε p p x) ∂(rowLaw ε p g x) =
      fderiv ℝ (condMean ε p p) x (H x) + ε.1 • gradient (avg ε p fun x => u x - a x) x := fun x => by
    have h := limit_eq (ε := ε) (H := H) (w₁ := fun x => u x - a x) hG hU hH hHc hs2 x
    rw [← h, hrowV, hrowV]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [← hsum (x, y)])
  have L3 : ∀ x, ε.1 • gradient a x = ∫ y, H y ∂(rowLaw ε p g x) + ∫ y, ((ε.1)⁻¹ * ⟪x, H y⟫ - a x - b y) • (y - condMean ε p p x) ∂(rowLaw ε p g x) := fun x => by
    have h := limit_eq (ε := ε) (H := fun _ => 0) (w₁ := fun x => -a x) hG hU hH hHc hu x
    rw [map_zero, zero_add] at h
    rw [← ha] at h
    rw [← h, hrowV, hrowV]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [hZY (x, y)])
  have da : ∀ x, DifferentiableAt ℝ a x := fun x => ((contDiff_avg (ε := ε) hG hu).differentiable (by simp)) x
  have daa : ∀ x, DifferentiableAt ℝ (avg ε p a) x := fun x => ((contDiff_avg (ε := ε) hG ha2).differentiable (by simp)) x
  have G : ∀ x, gradient (avg ε p fun x => -a x) x - gradient (avg ε p fun x => u x - a x) x = -gradient a x := fun x => by
    rw [an, as]
    have g1 : HasGradientAt (fun x => -avg ε p a x) (-gradient (avg ε p a) x) x := by
      have := (daa x).hasGradientAt.hasFDerivAt.neg
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]; exact this
    have g2 : HasGradientAt (fun x => a x - avg ε p a x) (gradient a x - gradient (avg ε p a) x) x := by
      have := (da x).hasGradientAt.hasFDerivAt.sub (daa x).hasGradientAt.hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact this
    rw [g1.gradient, g2.gradient]; abel
  have P1 := isProjection_centredPart (ε := ε) hm hU hfg hH hHc z1 z2 hu hn2 E1 E2
  have P2 := isProjection_centredPart (ε := ε) hm hU hfg z1 z2 hH hHc hn2 hu E2 E1
  simp only [inner_zero_right, add_zero] at P1
  simp only [inner_zero_left, zero_add] at P2
  refine ⟨a, b, ZX, ha2, hb2, ha0, P1, ?_, fun q hq => ?_, fun x => ?_, ?_, fun x => ?_, L3, fun A φ hφ hA hHφ => ?_⟩
  · rwa [show centredPart ε p U (fun _ => 0) H (fun x => -a x) u = fun z => (ε.1)⁻¹ * ⟪z.1, H z.2⟫ - a z.1 - b z.2 from funext hZY] at P2
  · have T1 := tendsto_displaced (ε := ε) hm hU hH hHc z1 z2 hu hn2 hu0 hn0 E1 E2 hq (ν := fun _ => p) (fun δ => by simp)
    have T2 := tendsto_displaced (ε := ε) hm hU hH hHc hH hHc hs2 hs2 hs0 hs0 E3 E3 hq hq
    refine ⟨by simpa only [L1] using T1, by simpa only [L2] using T2, ?_⟩
    have T := T1.add T2
    rw [add_zero] at T
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T (fun _ => zero_le) fun δ => ?_
    have cD : Continuous fun x => fderiv ℝ (condMean ε p p) x (H x) :=
      ((contDiff_selfMean ε p).continuous_fderiv (by simp)).clm_apply hH.continuous
    have cG : ∀ {w : V → ℝ}, MemLp w 2 p.meas → Continuous (gradient (avg ε p w)) := fun hw =>
      continuous_gradient ((contDiff_avg (ε := ε) hG hw).of_le (by exact WithTop.coe_le_coe.2 le_top))
    have mφ : Measurable fun x => x + δ • H x := by have := hH.continuous; fun_prop
    have m0 := measurable_condMean ε p p
    have m1 := (measurable_condMean ε (q δ) p).comp mφ
    have m2 := (measurable_condMean ε (q δ) (q δ)).comp mφ
    have M1 : AEStronglyMeasurable (fun x => δ⁻¹ • (condMean ε (q δ) p (x + δ • H x) - condMean ε p p x) -
        (fderiv ℝ (condMean ε p p) x (H x) + ε.1 • gradient (avg ε p fun x => -a x) x)) p.meas :=
      (((m1.sub m0).const_smul δ⁻¹).sub (cD.add ((cG hn2).const_smul ε.1)).measurable).aestronglyMeasurable
    have M2 : AEStronglyMeasurable (fun x => δ⁻¹ • (condMean ε (q δ) (q δ) (x + δ • H x) - condMean ε p p x) -
        (fderiv ℝ (condMean ε p p) x (H x) + ε.1 • gradient (avg ε p fun x => u x - a x) x)) p.meas :=
      (((m2.sub m0).const_smul δ⁻¹).sub (cD.add ((cG hs2).const_smul ε.1)).measurable).aestronglyMeasurable
    refine le_trans (le_of_eq ?_) (eLpNorm_sub_le (by norm_num))
    refine congrArg (fun F => eLpNorm F 2 p.meas) (funext fun x => ?_)
    have h3 := L3 x
    have h4 : ε.1 • gradient (avg ε p fun x => -a x) x = ε.1 • gradient (avg ε p fun x => u x - a x) x - ε.1 • gradient a x := by
      rw [← smul_sub]; congr 1; have := G x; rw [sub_eq_iff_eq_add] at this; rw [this]; abel
    rw [Pi.sub_apply, h4, h3, velocity, smul_sub, smul_sub, smul_sub]
    abel
  · rw [hr, hb, avg_sideTerm (ε := ε) hG hU hH hHc hu x, hrowV]
    have cH := hH.continuous
    have ck := continuous_kern_right ε p x
    have i1 : Integrable (fun y => kern ε p x y • H y) p.meas := (ck.smul cH).integrable_of_hasCompactSupport hHc.smul_left
    rw [← integral_inner i1]
    simp only [real_inner_smul_right]
    ring
  · filter_upwards [hue] with y hy
    rw [hr, hb, sideTerm, ← hy]; ring
  · rw [hr, hr, hr, avg_congr (u' := fun x => u x - avg ε p (avg ε p u) x) (hue.mono fun x hx => hx.symm)]
    have k2 : MemLp (avg ε p a) 2 p.meas := (integral_avg_sq_add_le (ε := ε) hm hsl hG ha2).1
    simp only [ha, avg, mul_sub]
    exact (integral_sub (integrable_kern_mul hG hu x) (integrable_kern_mul hG k2 x)).symm
  · obtain ⟨u', h1, h2, h3, h4⟩ := hA φ hφ
    rw [← hHφ] at h3
    rw [ha, ← avg_congr (huu u' h1 h2 h3)]
    exact h4

/-- `𝖯 D` is unique -/
theorem IsProjection.unique {D Z Z' : V × V → ℝ} (hfg : IsDualPair ε p p f g) (hD : MemLp D 2 (optimalPlan ε p p))
    (h : IsProjection ε p f g D Z) (h' : IsProjection ε p f g D Z') : Z =ᵐ[optimalPlan ε p p] Z' := by
  have hW : MemLp (fun z => Z z - Z' z) 2 (optimalPlan ε p p) := h.1.sub h'.1
  have key : ∀ {k l : V → ℝ}, IsDualPair ε p p k l → ∀ {F : V × V → ℝ}, MemLp F 2 (optimalPlan ε p p) →
      ∀ᵐ x ∂p.meas, Integrable (fun y => F (x, y)) (rowLaw ε p l x) := fun {k l} hkl {F} hF => by
    have h1 := hF.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [hkl.optimalPlan_eq_compProd] at h1
    exact ((Measure.integrable_compProd_iff h1.aestronglyMeasurable).1 h1).1
  have hsw := measurePreserving_swap_selfPlan ε p
  have hc : IsCentred ε p f g fun z => Z z - Z' z := by
    refine ⟨?_, ?_⟩
    · filter_upwards [h.2.1.1, h'.2.1.1, key hfg h.1, key hfg h'.1] with x x1 x2 x3 x4
      rw [integral_sub x3 x4, x1, x2, sub_zero]
    · filter_upwards [h.2.1.2, h'.2.1.2, key hfg.swap (h.1.comp_measurePreserving hsw), key hfg.swap (h'.1.comp_measurePreserving hsw)] with x x1 x2 x3 x4
      simp only [Function.comp_apply, Prod.swap_prod_mk] at x3 x4
      rw [integral_sub x3 x4, x1, x2, sub_zero]
  have a1 := h.2.2 _ hW hc
  have a2 := h'.2.2 _ hW hc
  have i1 : Integrable (fun z => (D z - Z z) * (Z z - Z' z)) (optimalPlan ε p p) := (hD.sub h.1).integrable_mul hW
  have i2 : Integrable (fun z => (D z - Z' z) * (Z z - Z' z)) (optimalPlan ε p p) := (hD.sub h'.1).integrable_mul hW
  have a3 : ∫ z, (Z z - Z' z) ^ 2 ∂(optimalPlan ε p p) = 0 := by
    rw [← sub_eq_zero.2 (a2.trans a1.symm), ← integral_sub i2 i1]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hW.integrable_sq).1 a3] with z hz
  have : (Z z - Z' z) ^ 2 = 0 := hz
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem integrable_smul_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a : Ω → ℝ} {F : Ω → V} (ha : MemLp a 2 μ) (hF : MemLp F 2 μ) :
    Integrable (fun x => a x • F x) μ :=
  (ha.norm.integrable_mul hF.norm).mono' (ha.aestronglyMeasurable.smul hF.aestronglyMeasurable) (ae_of_all _ fun _ => (norm_smul _ _).le)

/-- the bound for one conditional law -/
theorem norm_integral_smul_sub_mean_sq_le {μ : Measure V} [IsProbabilityMeasure μ] (hm : 0 < m) {a : V → ℝ} (ha : MemLp a 2 μ)
    (hid : MemLp (fun y : V => y) 2 μ) (hv : ∀ v : V, variance (fun y => ⟪v, y⟫) μ ≤ ‖v‖ ^ 2 / m) :
    ‖∫ y, a y • (y - ∫ y', y' ∂μ) ∂μ‖ ^ 2 ≤ m⁻¹ * ∫ y, a y ^ 2 ∂μ := by
  set c := ∫ y', y' ∂μ with hc
  have hB : MemLp (fun y : V => y - c) 2 μ := hid.sub (memLp_const _)
  have hi := integrable_smul_of_memLp ha hB
  set w := ∫ y, a y • (y - c) ∂μ with hw
  have hwi : MemLp (fun y => ⟪w, y - c⟫) 2 μ := hB.const_inner w
  have e1 : ‖w‖ ^ 2 = ∫ y, a y * ⟪w, y - c⟫ ∂μ := by
    have h1 := integral_inner (𝕜 := ℝ) hi w
    rw [← hw, real_inner_self_eq_norm_sq] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun y => real_inner_smul_right _ _ _)
  have e2 : ∫ y, ⟪w, y - c⟫ ^ 2 ∂μ ≤ ‖w‖ ^ 2 / m := by
    refine le_trans (le_of_eq ?_) (hv w)
    rw [variance_eq_integral (hid.const_inner w).aestronglyMeasurable.aemeasurable]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [integral_inner (𝕜 := ℝ) (hid.integrable (by norm_num)), inner_sub_right]
  have e3 : ∫ y, a y * ⟪w, y - c⟫ ∂μ ≤ ∫ y, ((2 * m)⁻¹ * a y ^ 2 + m / 2 * ⟪w, y - c⟫ ^ 2) ∂μ := by
    refine integral_mono (ha.integrable_mul hwi) ((ha.integrable_sq.const_mul _).add (hwi.integrable_sq.const_mul _)) fun y => ?_
    have : (2 * m)⁻¹ * a y ^ 2 + m / 2 * ⟪w, y - c⟫ ^ 2 - a y * ⟪w, y - c⟫ = (2 * m)⁻¹ * (a y - m * ⟪w, y - c⟫) ^ 2 := by field_simp; ring
    have h0 : 0 ≤ (2 * m)⁻¹ * (a y - m * ⟪w, y - c⟫) ^ 2 := by positivity
    dsimp only; linarith
  rw [integral_add (ha.integrable_sq.const_mul _) (hwi.integrable_sq.const_mul _), integral_const_mul, integral_const_mul, ← e1] at e3
  have e4 : m / 2 * ∫ y, ⟪w, y - c⟫ ^ 2 ∂μ ≤ ‖w‖ ^ 2 / 2 := (mul_le_mul_of_nonneg_left e2 (by positivity)).trans_eq (by field_simp)
  have e5 : (2 * m)⁻¹ * ∫ y, a y ^ 2 ∂μ = m⁻¹ * (∫ y, a y ^ 2 ∂μ) / 2 := by field_simp
  linarith

theorem ae_memLp_row (hfg : IsDualPair ε p p f g) {r : V × V → ℝ} (hr : MemLp r 2 (optimalPlan ε p p)) :
    ∀ᵐ x ∂p.meas, MemLp (fun y => r (x, y)) 2 (rowLaw ε p g x) := by
  have hr1 := hr.aestronglyMeasurable
  have hr2 := hr.integrable_sq
  rw [hfg.optimalPlan_eq_compProd] at hr1 hr2
  filter_upwards [((Measure.integrable_compProd_iff hr2.aestronglyMeasurable).1 hr2).1, (AEStronglyMeasurable.ae_of_compProd (f := fun x y => r (x, y)) hr1)] with x x1 x2
  exact (memLp_two_iff_integrable_sq x2).2 x1

theorem eLpNorm_two_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → V} (hF : MemLp F 2 μ) :
    eLpNorm F 2 μ ^ 2 = ENNReal.ofReal (∫ x, ‖F x‖ ^ 2 ∂μ) := by
  rw [hF.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
  norm_num

/-- **l. 5407–5408**: `r ↦ E[Y r | X]` is bounded into `L²(p)`. The first two clauses hold for every `r ∈ L²(π)`, with `Y - B(X)` in place of `Y`; the
last one is the case of vanishing conditional means -/
theorem conditional_moment_bound (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hfg : IsDualPair ε p p f g) {r : V × V → ℝ}
    (hr : MemLp r 2 (optimalPlan ε p p)) :
    MemLp (fun x => ∫ y, r (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x)) 2 p.meas ∧
      ∫ x, ‖∫ y, r (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x)‖ ^ 2 ∂p.meas ≤ m⁻¹ * ∫ z, r z ^ 2 ∂(optimalPlan ε p p) ∧
      ((∀ᵐ x ∂p.meas, ∫ y, r (x, y) ∂(rowLaw ε p g x) = 0) →
        ∀ᵐ x ∂p.meas, ∫ y, r (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x) = ∫ y, r (x, y) • y ∂(rowLaw ε p g x)) := by
  have hr1 := hr.aestronglyMeasurable
  have hr2 := hr.integrable_sq
  rw [hfg.optimalPlan_eq_compProd] at hr1 hr2
  have hprob : ∀ x, IsProbabilityMeasure (rowLaw ε p g x) := hfg.isProbabilityMeasure_rowLaw_cross hp hm
  have sec := ae_memLp_row hfg hr
  have hid : ∀ x, MemLp (fun y : V => y) 2 (rowLaw ε p g x) := fun x => hfg.memLp_id_rowLaw_cross hp hm x
  set R : V → ℝ := fun x => ∫ y, r (x, y) ^ 2 ∂(rowLaw ε p g x) with hR
  have hRi : Integrable R p.meas := by
    have h1 := ((Measure.integrable_compProd_iff hr2.aestronglyMeasurable).1 hr2).2
    refine h1.congr (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
  have hRe : ∫ x, R x ∂p.meas = ∫ z, r z ^ 2 ∂(optimalPlan ε p p) := by
    rw [hfg.optimalPlan_eq_compProd, Measure.integral_compProd hr2]; rfl
  -- the bound for one conditional law
  have key : ∀ᵐ x ∂p.meas, ‖∫ y, r (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x)‖ ^ 2 ≤ m⁻¹ * R x := by
    filter_upwards [sec] with x hx
    have h := norm_integral_smul_sub_mean_sq_le hm hx (hid x) (hfg.variance_inner_rowLaw_cross_le hp hm x)
    rwa [← hfg.condMean_eq x] at h
  have hB0 := measurable_condMean ε p p
  have hms : AEStronglyMeasurable (fun x => ∫ y, r (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x)) p.meas := by
    have h1 : AEStronglyMeasurable (fun z : V × V => r z • (z.2 - condMean ε p p z.1)) (p.meas ⊗ₘ rowKernel ε p hfg.measurable_right) :=
      hr1.smul (measurable_snd.sub (hB0.comp measurable_fst)).aestronglyMeasurable
    exact h1.integral_kernel_compProd (κ := Kernel.const Unit p.meas) (η := Kernel.prodMkLeft Unit (rowKernel ε p hfg.measurable_right)) (a := ())
  have hsq : Integrable (fun x => ‖∫ y, r (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x)‖ ^ 2) p.meas :=
    (hRi.const_mul m⁻¹).mono' (hms.norm.pow 2) (key.mono fun x hx => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq_norm hms).2 hsq, ?_, fun h0 => ?_⟩
  · rw [← hRe, ← integral_const_mul]
    exact integral_mono_ae hsq (hRi.const_mul _) key
  · filter_upwards [sec, h0] with x x1 x2
    have i1 : Integrable (fun y => r (x, y) • y) (rowLaw ε p g x) := integrable_smul_of_memLp x1 (hid x)
    have i2 : Integrable (fun y => r (x, y) • condMean ε p p x) (rowLaw ε p g x) := (x1.integrable (by norm_num)).smul_const _
    simp only [smul_sub]
    rw [integral_sub i1 i2, integral_smul_const, x2, zero_smul, sub_zero]

/-- **l. 5399–5403**, without the middle member: `limsup ‖(T_δ - B)/δ - PJ - E[Y r | X]‖² ≤ (2/m) ‖r - 𝖯D‖²`, for every `r ∈ L²(π)` with vanishing
conditional means -/
theorem conditional_derivative_limsup (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) (hfg : IsDualPair ε p p f g)
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) {r Z : V × V → ℝ}
    (hr : MemLp r 2 (optimalPlan ε p p)) (hrc : IsCentred ε p f g r)
    (hZ : IsProjection ε p f g (fun z => (ε.1)⁻¹ * (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫)) Z)
    {q ν : ℝ → PTwo V} (hq : ∀ δ : ℝ, (q δ).meas = p.meas.map fun x => x + δ • H x) (hν : ∀ δ : ℝ, (ν δ).meas = p.meas.map fun x => x + δ • J x) :
    limsup (fun δ : ℝ => eLpNorm (fun x => δ⁻¹ • (condMean ε (q δ) (ν δ) (x + δ • H x) - condMean ε p p x) -
      ∫ y, J y ∂(rowLaw ε p g x) - ∫ y, r (x, y) • y ∂(rowLaw ε p g x)) 2 p.meas ^ 2) (𝓝[≠] 0) ≤
      ENNReal.ofReal (2 / m * ∫ z, (r z - Z z) ^ 2 ∂(optimalPlan ε p p)) := by
  obtain ⟨U, hU⟩ := exists_isPotential hm hp
  have hsl := hU.isStronglyLogConcave
  have hG := hsl.hasGaussianMoment hm
  obtain ⟨w₁, w₂, h₁, h₂, h₁0, h₂0, e₁, e₂⟩ := exists_marginal_solution (ε := ε) hm hmL hp (memLp_score hU hH hHc) (memLp_score hU hJ hJc)
    (integral_score hU hH hHc) (integral_score hU hJ hJc)
  set Z₀ := centredPart ε p U H J w₁ w₂ with hZ₀
  have hP := isProjection_centredPart (ε := ε) hm hU hfg hH hHc hJ hJc h₁ h₂ e₁ e₂
  have hab : ∀ z : V × V, (ε.1)⁻¹ * (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫) = Z₀ z + (sideTerm ε p U H w₁ z.1 + sideTerm ε p U J w₂ z.2) := fun z => by
    rw [hZ₀, centredPart]; ring
  have hfst : MeasurePreserving Prod.fst (optimalPlan ε p p) p.meas := ⟨measurable_fst, (isCoupling_optimalPlan ε p p).fst_eq⟩
  have hsnd : MeasurePreserving Prod.snd (optimalPlan ε p p) p.meas := ⟨measurable_snd, (isCoupling_optimalPlan ε p p).snd_eq⟩
  have hD : MemLp (fun z : V × V => (ε.1)⁻¹ * (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫)) 2 (optimalPlan ε p p) := by
    simp only [hab]
    exact hP.1.add (((memLp_sideTerm (ε := ε) hU hH hHc h₁).comp_measurePreserving hfst).add
      ((memLp_sideTerm (ε := ε) hU hJ hJc h₂).comp_measurePreserving hsnd))
  have hZZ : Z =ᵐ[optimalPlan ε p p] Z₀ := hZ.unique hfg hD hP
  have hk : MemLp (fun z => Z₀ z - r z) 2 (optimalPlan ε p p) := hP.1.sub hr
  obtain ⟨b1, b2, -⟩ := conditional_moment_bound hm hsl hfg hk
  obtain ⟨-, -, b3⟩ := conditional_moment_bound hm hsl hfg hr
  obtain ⟨-, -, b4⟩ := conditional_moment_bound hm hsl hfg hP.1
  set Q : ℝ := ∫ z, (r z - Z z) ^ 2 ∂(optimalPlan ε p p) with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun z => sq_nonneg _
  have hQe : ∫ z, (Z₀ z - r z) ^ 2 ∂(optimalPlan ε p p) = Q := integral_congr_ae (hZZ.mono fun z hz => by dsimp only; rw [hz]; ring)
  set K : V → V := fun x => ∫ y, (Z₀ (x, y) - r (x, y)) • (y - condMean ε p p x) ∂(rowLaw ε p g x) with hK
  have hκ : eLpNorm K 2 p.meas ^ 2 ≤ ENNReal.ofReal (2 / m * Q) := by
    rw [eLpNorm_two_sq b1]
    refine ENNReal.ofReal_le_ofReal (b2.trans ?_)
    rw [hQe, inv_eq_one_div]
    gcongr; norm_num
  have T := tendsto_displaced (ε := ε) hm hU hH hHc hJ hJc h₁ h₂ h₁0 h₂0 e₁ e₂ hq hν
  have T2 : Tendsto (fun δ : ℝ => (eLpNorm (fun x => δ⁻¹ • (condMean ε (q δ) (ν δ) (x + δ • H x) - condMean ε p p x) -
      (fderiv ℝ (condMean ε p p) x (H x) + ε.1 • gradient (avg ε p w₂) x)) 2 p.meas + eLpNorm K 2 p.meas) ^ 2) (𝓝[≠] 0) (𝓝 (eLpNorm K 2 p.meas ^ 2)) := by
    have h1 := T.add_const (eLpNorm K 2 p.meas)
    rw [zero_add] at h1
    exact ((ENNReal.continuous_pow 2).tendsto _).comp h1
  refine le_trans (le_trans (limsup_le_limsup (Eventually.of_forall fun δ => ?_)) T2.limsup_eq.le) hκ
  refine pow_le_pow_left₀ zero_le (le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_add_le (by norm_num))) 2
  have hrowV : ∀ (F : V → V) x, ∫ y, F y ∂(rowLaw ε p g x) = ∫ y, kern ε p x y • F y ∂p.meas := fun F x => by
    rw [hfg.rowLaw_eq (isDualPair_selfPot ε p) x, integral_rowLaw_selfPot]
  have hprob : ∀ x, IsProbabilityMeasure (rowLaw ε p g x) := hfg.isProbabilityMeasure_rowLaw_cross hsl hm
  filter_upwards [b3 hrc.1, ae_memLp_row hfg hr, ae_memLp_row hfg hP.1] with x x1 x2 x3
  have hB : MemLp (fun y : V => y - condMean ε p p x) 2 (rowLaw ε p g x) := (hfg.memLp_id_rowLaw_cross hsl hm x).sub (memLp_const _)
  have h5 := limit_eq (ε := ε) (H := H) (w₁ := w₁) hG hU hJ hJc h₂ x
  rw [Pi.add_apply, ← h5, hK]
  simp only [sub_smul]
  rw [integral_sub (integrable_smul_of_memLp x3 hB) (integrable_smul_of_memLp x2 hB), x1, ← hrowV, ← hrowV]
  abel

end SGF.Lin
