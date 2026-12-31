module
public import SinkhornGradientFlow.Strict.SubgaussianRows
public import SinkhornGradientFlow.Flow.ChangeTarget

/-! # The conditional mean is Lipschitz in both marginals at a pair with subgaussian conditional laws

If the conditional laws of the optimal plan of `(q, ν)` are subgaussian in both directions, then the conditional mean of any other pair
differs from that of `(q, ν)` by at most a constant times the distances of the marginals. In the proof of Theorem 2.5 this takes the place
of the change of the second marginal by a diffeomorphism (l. 5375–5400). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω}
  {l₁ : Measure Ω₁} {l₂ : Measure Ω₂} [IsProbabilityMeasure P] [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂]
  {ε : Coeff} {m : ℝ} {q ν q' ν' : PTwo V} {f g f' g' : V → ℝ} {s' : Ω₁ × Ω₂ → ℝ}

/-- the relative entropy bounds the change of the row means and of the pairing with a field of the first label -/
theorem row_estimate (h : IsDualPair ε q ν f g) (hν : HasSubgaussianRows ε ν m) (hm : 0 < m) {X : Ω₁ → V}
    (hX : MeasurePreserving X l₁ q.meas) {Y : Ω₂ → V} (hY : MeasurePreserving Y l₂ ν.meas) (hs' : Measurable s')
    (h' : IsCoupling (expPlan l₁ l₂ s') l₁ l₂) (hi : Integrable (fun z => s' z - labelExp ε f g X Y z) (expPlan l₁ l₂ s'))
    {K : ℝ} (hK : ∫ z, (s' z - labelExp ε f g X Y z) ∂(expPlan l₁ l₂ s') ≤ K) :
    eLpNorm (fun u => rowMean l₂ s' Y u - condMean ε q ν (X u)) 2 l₁ ≤ ENNReal.ofReal √(2 * K / m) ∧
      ∀ H : Lp V 2 l₁, |∫ z, ⟪H z.1, Y z.2⟫ ∂(expPlan l₁ l₂ s') - ∫ z, ⟪H z.1, Y z.2⟫ ∂(expPlan l₁ l₂ (labelExp ε f g X Y))| ≤
        ‖H‖ * √(2 * K / m) := by
  have b := (h.half_mul_integral_norm_rowMean_sub_sq_le_of_rows hν hm hX hY hs' h' hi).trans hK
  have hY2 : MemLp Y 2 l₂ := ν.memLp_id.comp_measurePreserving hY
  have mR : MemLp (rowMean l₂ s' Y) 2 l₁ := memLp_rowMean hs' h' hY.measurable hY2
  have mB : MemLp (fun u => condMean ε q ν (X u)) 2 l₁ := (memLp_condMean ε q ν).comp_measurePreserving hX
  have hL : MemLp (fun u => rowMean l₂ s' Y u - condMean ε q ν (X u)) 2 l₁ := mR.sub mB
  have hn : ‖hL.toLp _‖ ≤ √(2 * K / m) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sq_eq_integral, le_div_iff₀ hm]
    have : ∫ w, ‖hL.toLp _ w‖ ^ 2 ∂l₁ = ∫ u, ‖rowMean l₂ s' Y u - condMean ε q ν (X u)‖ ^ 2 ∂l₁ :=
      integral_congr_ae (hL.coeFn_toLp.mono fun w hw => by simp only [hw])
    rw [this]
    linarith
  refine ⟨?_, fun H => ?_⟩
  · rw [← eLpNorm_congr_ae hL.coeFn_toLp, eLpNorm_eq_ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hn
  · have e : ∫ z, ⟪H z.1, Y z.2⟫ ∂(expPlan l₁ l₂ s') - ∫ z, ⟪H z.1, Y z.2⟫ ∂(expPlan l₁ l₂ (labelExp ε f g X Y)) = ⟪H, hL.toLp _⟫ := by
      rw [(integral_inner_expPlan hs' h' (Lp.memLp H) hY.measurable hY2).2, (h.integral_inner_label hX hY (Lp.memLp H)).2,
        ← integral_sub (integrable_inner_of_memLp_two (Lp.memLp H) mR) (integrable_inner_of_memLp_two (Lp.memLp H) mB), SGF.inner_eq_integral]
      refine integral_congr_ae (hL.coeFn_toLp.mono fun w hw => ?_)
      simp only [hw, inner_sub_right]
    rw [e]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

/-- the plan with the labels exchanged -/
theorem measurePreserving_swap_expPlan {s : Ω₁ × Ω₂ → ℝ} (hs : Measurable s) :
    MeasurePreserving Prod.swap (expPlan l₂ l₁ fun z => s z.swap) (expPlan l₁ l₂ s) := by
  refine ⟨measurable_swap, ?_⟩
  ext t ht
  have h1 : Measurable fun z => ENNReal.ofReal (Real.exp (s z)) := by fun_prop
  rw [Measure.map_apply measurable_swap ht, expPlan, expPlan, withDensity_apply _ (measurable_swap ht), withDensity_apply _ ht,
    ← Measure.prod_swap (μ := l₂) (ν := l₁), setLIntegral_map ht h1 measurable_swap]

/-- the constant of the next theorem -/
def planLip (ε : Coeff) (m : ℝ) : ℝ := 1 + √(2 / m) * (√(2 / m) / ε.1 + √(1 / ε.1))

theorem planLip_nonneg (ε : Coeff) (m : ℝ) : 0 ≤ planLip ε m := by have := ε.2; unfold planLip; positivity

/-- **stability of the conditional mean in both marginals** -/
theorem norm_condMeanLp_sub_le_both (hm : 0 < m) (X X' : Lp V 2 P) (hν : HasSubgaussianRows ε ν m)
    (hq : HasSubgaussianRows ε (lawOf X) m) (ν' : PTwo V) :
    ‖condMeanLp ε ν' X' - condMeanLp ε ν X‖ ≤ planLip ε m * (‖X' - X‖ + dist ν' ν) := by
  have hε := ε.2
  obtain ⟨π, hP, Y', Y, -, -, -, hYp', hYp, hd⟩ := exists_isCoupling_norm_eq_dist ν' ν
  set β := dist ν' ν
  set α := ‖X' - X‖
  have hβ : 0 ≤ β := dist_nonneg
  have hα : 0 ≤ α := norm_nonneg _
  obtain ⟨f, g, h⟩ := exists_isDualPair ε (lawOf X) ν
  obtain ⟨f', g', h'⟩ := exists_isDualPair ε (lawOf X') ν'
  have hX := measurePreserving_lawOf X
  have hX' := measurePreserving_lawOf X'
  have hY : MeasurePreserving Y π ν.meas := hYp ▸ measurePreserving_lawOf Y
  have hY' : MeasurePreserving Y' π ν'.meas := hYp' ▸ measurePreserving_lawOf Y'
  have hs := h.measurable_label hX.measurable hY.measurable
  have hs' := h'.measurable_label hX'.measurable hY'.measurable
  have hc := h.isCoupling_label hX hY
  have hc' := h'.isCoupling_label hX' hY'
  -- the difference of the exponents
  have inn {γ : Measure (Ω × (V × V))} (hγ : IsCoupling γ P π) :
      Integrable (fun z : Ω × (V × V) => ⟪X' z.1, Y' z.2⟫ / ε.1 - ⟪X z.1, Y z.2⟫ / ε.1) γ ∧
      ∫ z, (⟪X' z.1, Y' z.2⟫ / ε.1 - ⟪X z.1, Y z.2⟫ / ε.1) ∂γ = (∫ z, ⟪(X' - X : Lp V 2 P) z.1, Y z.2⟫ ∂γ +
        ∫ z, ⟪X z.1, (Y' - Y : Lp V 2 π) z.2⟫ ∂γ + ∫ z, ⟪(X' - X : Lp V 2 P) z.1, (Y' - Y : Lp V 2 π) z.2⟫ ∂γ) / ε.1 := by
    have w (H : Lp V 2 P) (W : Lp V 2 π) : Integrable (fun z : Ω × (V × V) => ⟪H z.1, W z.2⟫) γ :=
      integrable_inner_of_memLp_two ((Lp.memLp H).comp_measurePreserving hγ.measurePreserving_fst)
        ((Lp.memLp W).comp_measurePreserving hγ.measurePreserving_snd)
    refine ⟨((w X' Y').div_const _).sub ((w X Y).div_const _), ?_⟩
    rw [← integral_add (w _ _) (w _ _), ← integral_add ((w _ _).fun_add (w _ _)) (w _ _), ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hγ.measurePreserving_snd.quasiMeasurePreserving.ae (Lp.coeFn_sub Y' Y),
      hγ.measurePreserving_fst.quasiMeasurePreserving.ae (Lp.coeFn_sub X' X)] with z hz hz'
    rw [hz, hz', Pi.sub_apply, Pi.sub_apply]
    simp only [inner_sub_right, inner_sub_left]
    ring
  obtain ⟨j1, j2, j3⟩ := h'.label_transfer h hX' hY' hX hY (fun z => rfl) (inn hc').1 (inn hc).1
  set K := ∫ z, (labelExp ε f' g' X' Y' z - labelExp ε f g X Y z) ∂(expPlan P π (labelExp ε f' g' X' Y')) with hK
  have K0 : 0 ≤ K := integral_sub_nonneg_of_isCoupling hs' hc' hs hc j1
  have b0 := integral_sub_nonneg_of_isCoupling hs hc hs' hc' (j2.neg.congr (ae_of_all _ fun z => by simp))
  have d2 : ∫ z, (labelExp ε f g X Y z - labelExp ε f' g' X' Y' z) ∂(expPlan P π (labelExp ε f g X Y)) =
      -∫ z, (labelExp ε f' g' X' Y' z - labelExp ε f g X Y z) ∂(expPlan P π (labelExp ε f g X Y)) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun z => by simp)
  rw [d2] at b0
  rw [(inn hc).2, (inn hc').2] at j3
  -- the three pairings
  obtain ⟨r1, r2⟩ := row_estimate h hν hm hX hY hs' hc' j1 le_rfl
  have r3 := r2 (X' - X)
  have hswap := measurePreserving_swap_expPlan (l₁ := P) (l₂ := π) hs'
  have hswap0 := measurePreserving_swap_expPlan (l₁ := P) (l₂ := π) hs
  have es : (fun z : (V × V) × Ω => labelExp ε f g X Y z.swap) = labelExp ε g f Y X := by
    funext z; simp only [labelExp, Prod.fst_swap, Prod.snd_swap, real_inner_comm]; ring
  have es' : (fun z : (V × V) × Ω => labelExp ε f' g' X' Y' z.swap) = labelExp ε g' f' Y' X' := by
    funext z; simp only [labelExp, Prod.fst_swap, Prod.snd_swap, real_inner_comm]; ring
  rw [es'] at hswap
  rw [es] at hswap0
  have j1' : Integrable (fun z => labelExp ε g' f' Y' X' z - labelExp ε g f Y X z) (expPlan π P (labelExp ε g' f' Y' X')) := by
    refine (hswap.integrable_comp_of_integrable j1).congr (ae_of_all _ fun z => ?_)
    simp only [← es, ← es', Function.comp_apply]
  have hK' : ∫ z, (labelExp ε g' f' Y' X' z - labelExp ε g f Y X z) ∂(expPlan π P (labelExp ε g' f' Y' X')) = K := by
    have hsub : Measurable fun z => labelExp ε f' g' X' Y' z - labelExp ε f g X Y z := hs'.sub hs
    rw [hK, ← hswap.map_eq, integral_map hswap.measurable.aemeasurable hsub.aestronglyMeasurable]
    simp only [← es, ← es']
  obtain ⟨-, r4⟩ := row_estimate h.swap hq hm hY hX (h'.swap.measurable_label hY'.measurable hX'.measurable)
    (h'.swap.isCoupling_label hY' hX') j1' hK'.le
  have r5 := r4 (Y' - Y)
  have mXY : Measurable fun z : Ω × (V × V) => ⟪X z.1, (Y' - Y : Lp V 2 π) z.2⟫ := by
    have h1 := hX.measurable
    have h2 := (Lp.stronglyMeasurable (Y' - Y : Lp V 2 π)).measurable
    exact (h1.comp measurable_fst).inner (h2.comp measurable_snd)
  have e1 : ∫ z, ⟪(Y' - Y : Lp V 2 π) z.1, X z.2⟫ ∂(expPlan π P (labelExp ε g' f' Y' X')) =
      ∫ z, ⟪X z.1, (Y' - Y : Lp V 2 π) z.2⟫ ∂(expPlan P π (labelExp ε f' g' X' Y')) := by
    rw [← hswap.map_eq, integral_map hswap.measurable.aemeasurable mXY.aestronglyMeasurable]
    simp only [Prod.fst_swap, Prod.snd_swap, real_inner_comm]
  have e2 : ∫ z, ⟪(Y' - Y : Lp V 2 π) z.1, X z.2⟫ ∂(expPlan π P (labelExp ε g f Y X)) =
      ∫ z, ⟪X z.1, (Y' - Y : Lp V 2 π) z.2⟫ ∂(expPlan P π (labelExp ε f g X Y)) := by
    rw [← hswap0.map_eq, integral_map hswap0.measurable.aemeasurable mXY.aestronglyMeasurable]
    simp only [Prod.fst_swap, Prod.snd_swap, real_inner_comm]
  rw [e1, e2, hd] at r5
  have r6 := abs_integral_inner_coupling_le hc (X' - X) (Y' - Y)
  have r7 := abs_integral_inner_coupling_le hc' (X' - X) (Y' - Y)
  rw [hd] at r6 r7
  change _ ≤ α * _ at r3 r6 r7
  -- the entropy is quadratic in the distances
  have key : ε.1 * K ≤ (α + β) * √(2 * K / m) + 2 * (α * β) := by
    rw [← sub_div, eq_div_iff hε.ne'] at j3
    have a1 := abs_le.1 r3
    have a2 := abs_le.1 r5
    have a3 := abs_le.1 r6
    have a4 := abs_le.1 r7
    nlinarith [mul_nonneg hε.le b0]
  have key2 : √K ≤ (√(2 / m) / ε.1 + √(1 / ε.1)) * (α + β) := by
    have t0 := Real.sqrt_nonneg K
    have t1 : √(2 * K / m) = √(2 / m) * √K := by rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [t1] at key
    have t2 := Real.sq_sqrt K0
    have t3 : √(1 / ε.1) ^ 2 = 1 / ε.1 := Real.sq_sqrt (by positivity)
    have t4 : 0 ≤ √(2 / m) / ε.1 := by positivity
    have t5 := Real.sqrt_nonneg (1 / ε.1)
    have t6 : √K ^ 2 ≤ √(2 / m) / ε.1 * (α + β) * √K + √(1 / ε.1) ^ 2 * (α + β) ^ 2 := by
      rw [t3, t2]
      have : √(2 / m) / ε.1 * (α + β) * √K + 1 / ε.1 * (α + β) ^ 2 = ((α + β) * (√(2 / m) * √K) + (α + β) ^ 2) / ε.1 := by
        field_simp
      rw [this, le_div_iff₀ hε]
      nlinarith [sq_nonneg (α - β)]
    by_contra hc
    push Not at hc
    have t7 : 0 ≤ (α + β) := by positivity
    nlinarith [mul_nonneg t5 t7, mul_nonneg t4 t7, mul_nonneg (mul_nonneg t4 t7) (mul_nonneg t5 t7),
      mul_lt_mul_of_pos_right hc (lt_of_le_of_lt (by positivity) hc : 0 < √K), mul_nonneg (mul_nonneg t5 t7) (sub_nonneg.2 hc.le)]
  -- the two parts of the difference of the conditional means
  have hYm := hY.measurable
  have hYm' := hY'.measurable
  have n2 : eLpNorm (rowMean π (labelExp ε f' g' X' Y') (Y' - Y : Lp V 2 π)) 2 P ≤ ENNReal.ofReal β := by
    refine (eLpNorm_rowMean_le hs' hc' (Lp.stronglyMeasurable _).measurable).trans ?_
    rw [eLpNorm_eq_ofReal_norm, hd]
  have split : (condMeanLp ε ν' X' - condMeanLp ε ν X : Lp V 2 P) =ᵐ[P]
      rowMean π (labelExp ε f' g' X' Y') (Y' - Y : Lp V 2 π) +
        fun u => rowMean π (labelExp ε f' g' X' Y') Y u - condMean ε (lawOf X) ν (X u) := by
    filter_upwards [h'.rowMean_label hX' hY', ae_integrable_row hs' hc' hYm ((Lp.memLp Y).integrable (by norm_num)),
      ae_integrable_row hs' hc' hYm' ((Lp.memLp Y').integrable (by norm_num)), Lp.coeFn_sub (condMeanLp ε ν' X') (condMeanLp ε ν X),
      coeFn_condMeanLp ε ν' X', coeFn_condMeanLp ε ν X] with u w1 w2 w3 w4 w5 w6
    have : rowMean π (labelExp ε f' g' X' Y') (Y' - Y : Lp V 2 π) u =
        rowMean π (labelExp ε f' g' X' Y') Y' u - rowMean π (labelExp ε f' g' X' Y') Y u := by
      rw [rowMean, rowMean, rowMean, ← integral_sub w3 w2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub Y' Y] with v hv
      rw [hv, Pi.sub_apply, smul_sub]
    rw [Pi.add_apply, this, w1, w4, Pi.sub_apply, w5, w6]
    abel
  have fin : ENNReal.ofReal ‖condMeanLp ε ν' X' - condMeanLp ε ν X‖ ≤ ENNReal.ofReal (β + √(2 * K / m)) := by
    rw [← eLpNorm_eq_ofReal_norm, eLpNorm_congr_ae split, ENNReal.ofReal_add hβ (Real.sqrt_nonneg _)]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add n2 r1)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at fin
  refine fin.trans ?_
  have t1 : √(2 * K / m) = √(2 / m) * √K := by rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [t1, planLip]
  nlinarith [mul_le_mul_of_nonneg_left key2 (Real.sqrt_nonneg (2 / m))]

end SGF.Lin
