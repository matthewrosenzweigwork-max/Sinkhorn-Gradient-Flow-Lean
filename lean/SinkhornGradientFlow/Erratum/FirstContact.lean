module
public import SinkhornGradientFlow.Flow.EndSetupExists
import SinkhornGradientFlow.Flow.Field
import SinkhornGradientFlow.Flow.Wellposed
import SinkhornGradientFlow.Flow.LabelPlan

/-! # Proposition C.11: why its last sentence needs one more hypothesis

Manuscript, l. 17573–17586. The proposition assumes that the positions are locally bounded in `L^∞`, and says that the conclusion holds "even
when the error bound is only assumed up to first contact with the stated boundaries". Without a local bound of the error there may be no first
contact: the bounds can fail immediately after time 0. `SGF.slow_confinement` therefore assumes in addition that the error is locally bounded
in `L^∞`, by any constant. This file is not used by the rest of the library. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace SGF

/-- The statement of `SGF.slow_confinement` without the hypothesis that the error is locally bounded -/
def FirstContactAsPrinted : Prop :=
  ∀ {J e e' : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ}
    {S : SiteArray J e} {S' : SiteArray J e'} (H : IsCodePair v B η h S S') {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 0.01) (hθ : 0 < θ₀) (ht₁ : 0 < t₁) (hc₀ : 0 < c₀)
    {p₁ : ℝ → PTwo (Blk J e)} {r₁ : ℝ → Blk J e → ℝ} {p₂ : ℝ → PTwo (Blk J e')} {r₂ : ℝ → Blk J e' → ℝ}
    (h₁ : IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁) (h₂ : IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂)
    (hf₁ : IsFlat S t₁ p₁) (hf₂ : IsFlat S' t₁ p₂)
    {C c₁ : ℝ} {Ck' : ℕ → ℝ} (hc₁ : 0 < c₁)
    {p : ℝ → PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))} {r : ℝ → _ → ℝ}
    (hp : ∀ t ∈ Ioo 0 t₁, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C c₁ Ck' (p t) (r t)),
    ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ t₀ > 0, ∀ t L : ℝ, 0 < t → t < t₀ → t < t₁ → L = Ccut * √(Real.log (1 / t)) →
      ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (lab : Ω → (Fin S.n × Fin S'.n) × ℝ), HasLaw lab (labelMeasure B S S') P →
      ∀ (T : ℝ) (X err : ℝ → Ω → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) (q : ℝ → PTwo (Joint _ _)),
        Measurable (Function.uncurry X) → Measurable (Function.uncurry err) →
        (∀ u ∈ Ico 0 T, (q u).meas = P.map (X u) ∧ ∃ M : ℝ≥0, ∀ s ∈ Icc 0 u, eLpNorm (X s) ⊤ P ≤ M) →
        (∀ᵐ w ∂P, ∀ u ∈ Ico 0 T,
          IntervalIntegrable (fun s => velocity ε (q s) (p t) (X s w) + err s w) volume 0 u ∧
          X u w = X 0 w + ∫ s in (0 : ℝ)..u, (velocity ε (q s) (p t) (X s w) + err s w)) →
        let ζ (u : ℝ) (w : Ω) := blocks (X u w) - joinE (S.x (lab w).1.1) (S'.x (lab w).1.2)
        let Inside (u : ℝ) : Prop := eLpNorm (ζ u) ⊤ P < ENNReal.ofReal (t ^ (17 / 4 : ℝ)) ∧
          eLpNorm (fun w => lastCoord (X u w)) ⊤ P < ENNReal.ofReal (2 * L)
        eLpNorm (ζ 0) ⊤ P + eLpNorm (fun w => lastCoord (X 0 w) - max (-L) (min (lab w).2 L)) ⊤ P ≤
          ENNReal.ofReal (t ^ 26) →
        (∀ u ∈ Ico 0 T, (∀ s ∈ Icc 0 u, Inside s) → eLpNorm (err u) ⊤ P ≤ ENNReal.ofReal (t ^ 50)) →
        ∀ u ∈ Ico 0 T, Inside u

private theorem velocity_cont {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : Coeff) (Y : ℝ → Lp W 2 P) (hY : Continuous Y) (p : PTwo W) (hp : HasGaussianMoment p.meas) :
    Continuous (Function.uncurry fun u => velocity ε (lawOf (Y u)) p) :=
  continuous_uncurry_velocity (ε := fun _ : ℝ => ε) (q := fun u => lawOf (Y u)) continuous_const (continuous_lawOf.comp hY) hp

/-- The last sentence of Proposition C.11, read literally, is false: the error bound is asked only as long as the positions are inside the
boundaries, and positions that are locally bounded in `L^∞` can leave at once. The label space is enlarged by a uniform variable `y`, and a
label moves with speed `1 / y` during the time `y`. -/
theorem not_firstContactAsPrinted : ¬ FirstContactAsPrinted := by
  intro Hst
  -- data satisfying the hypotheses
  obtain ⟨d, hd⟩ := (EndText.exists_setup).exists
  obtain ⟨J, e, e', hJn, D, -, hdim, -⟩ := hd (1 / 1000) (by norm_num) (by norm_num)
  have hne : Nonempty (Fin (J - 1) ⊕ Fin e) := by
    rcases Nat.eq_zero_or_pos (J - 1) with h0 | h0
    · exact ⟨.inr ⟨0, by omega⟩⟩
    · exact ⟨.inl ⟨0, h0⟩⟩
  obtain ⟨i₀⟩ := hne
  obtain ⟨Cc, hC⟩ := @Hst J e e' hJn D.v D.B D.η D.h D.S D.S' D.pair D.δ D.θ₀ D.t₁ D.c₀ D.Ck
    D.delta_pos D.delta_le D.theta_pos D.time_pos D.c₀_pos D.p₁ D.r₁ D.p₂ D.r₂ D.block₁ D.block₂ D.flat₁ D.flat₂
    D.C D.c₁ D.Ck' D.c₁_pos D.p D.r D.target
  set Ccut := max Cc 1 with hCcut
  obtain ⟨t₀, ht₀, H⟩ := hC Ccut (le_max_left _ _)
  set t : ℝ := min (min t₀ D.t₁) 1 / 2 with htdef
  have htpos : 0 < t := by
    have := D.time_pos
    have : 0 < min (min t₀ D.t₁) 1 := lt_min (lt_min ht₀ this) one_pos
    positivity
  have htm : 0 < min (min t₀ D.t₁) 1 := by have := D.time_pos; exact lt_min (lt_min ht₀ this) one_pos
  have htt₀ : t < t₀ := by
    have := (min_le_left (min t₀ D.t₁) 1).trans (min_le_left _ _); rw [htdef]; linarith
  have htt₁ : t < D.t₁ := by
    have := (min_le_left (min t₀ D.t₁) 1).trans (min_le_right _ _); rw [htdef]; linarith
  have ht1 : t < 1 := by
    have := min_le_right (min t₀ D.t₁) 1; rw [htdef]; linarith
  set L : ℝ := Ccut * √(Real.log (1 / t)) with hL
  have hLpos : 0 < L := by
    have h1 : 1 < 1 / t := by rw [lt_div_iff₀ htpos]; linarith
    have := Real.log_pos h1
    have : 0 < Ccut := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  set ε : Coeff := ⟨t⁻¹, inv_pos.2 htpos⟩ with hε
  -- the label space, enlarged by a uniform variable
  have hlg : IsProbabilityMeasure (lineGaussian D.B) := by
    unfold lineGaussian; exact instIsProbabilityMeasureGaussianReal _ _
  have hlab : IsProbabilityMeasure (labelMeasure D.B D.S D.S') := by
    refine ⟨?_⟩
    unfold labelMeasure
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := lineGaussian D.B), mul_one]
    have h2 : ∀ i j, ENNReal.ofReal (D.S.a i * D.S'.a j) = ENNReal.ofReal (D.S.a i) * ENNReal.ofReal (D.S'.a j) :=
      fun i j => ENNReal.ofReal_mul (D.pair.code.pos i).le
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, h2,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (D.pair.code.pos i).le,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ => (D.pair.code'.pos i).le, D.pair.code.sum_one, D.pair.code'.sum_one]
    simp
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  have hνp : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  set P : Measure (((Fin D.S.n × Fin D.S'.n) × ℝ) × ℝ) := (labelMeasure D.B D.S D.S').prod ν with hP
  have hPp : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have hlaw : HasLaw (Prod.fst : ((Fin D.S.n × Fin D.S'.n) × ℝ) × ℝ → _) (labelMeasure D.B D.S D.S') P :=
    ⟨measurable_fst.aemeasurable, by rw [hP]; exact Measure.fst_prod⟩
  -- the curve
  set base : (Fin D.S.n × Fin D.S'.n) × ℝ → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') :=
    fun l => joint (D.S.x l.1.1) (D.S'.x l.1.2) (max (-L) (min l.2 L)) with hbase
  set v₀ : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') := joint (EuclideanSpace.single i₀ 1) 0 0 with hv₀
  set f : ℝ → ℝ → ℝ := fun u y => min 1 (max u 0 / y) with hf
  set X : ℝ → ((Fin D.S.n × Fin D.S'.n) × ℝ) × ℝ → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') :=
    fun u w => base w.1 + f u w.2 • v₀ with hX
  have hfm : Measurable (Function.uncurry f) := by
    simp only [hf, Function.uncurry_def]; fun_prop
  have hjc : Continuous fun z : (Blk J e × Blk J e') × ℝ => joint z.1.1 z.1.2 z.2 := by
    unfold joint
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    rcases k with (k | k) | k
    · change Continuous fun z : (Blk J e × Blk J e') × ℝ => z.1.1 k; fun_prop
    · change Continuous fun z : (Blk J e × Blk J e') × ℝ => z.1.2 k; fun_prop
    · change Continuous fun z : (Blk J e × Blk J e') × ℝ => z.2; fun_prop
  have hbm : Measurable base := by
    have h1 : Measurable fun ij : Fin D.S.n × Fin D.S'.n => (D.S.x ij.1, D.S'.x ij.2) := measurable_of_countable _
    exact hjc.measurable.comp ((h1.comp measurable_fst).prodMk (by fun_prop : Measurable fun l : (Fin D.S.n × Fin D.S'.n) × ℝ => max (-L) (min l.2 L)))
  have hXm : Measurable (Function.uncurry X) := by
    have h1 : Measurable fun z : ℝ × (((Fin D.S.n × Fin D.S'.n) × ℝ) × ℝ) => base z.2.1 :=
      hbm.comp (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun z : ℝ × (((Fin D.S.n × Fin D.S'.n) × ℝ) × ℝ) => f z.1 z.2.2 :=
      hfm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact h1.add (h2.smul_const v₀)
  -- bounds
  have hf01 : ∀ u y, 0 < y → 0 ≤ f u y ∧ f u y ≤ 1 := fun u y hy =>
    ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) hy.le), min_le_left _ _⟩
  have hy : ∀ᵐ w ∂P, w.2 ∈ Ioc (0 : ℝ) 1 := by
    rw [hP]
    exact (Measure.quasiMeasurePreserving_snd (μ := labelMeasure D.B D.S D.S') (ν := ν)).ae
      (ae_restrict_mem measurableSet_Ioc)
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ, ∀ l, ‖base l‖ ≤ Mb := by
    have h2 : Continuous fun z : (Fin D.S.n × Fin D.S'.n) × ℝ => joint (D.S.x z.1.1) (D.S'.x z.1.2) z.2 := by
      refine continuous_prod_of_discrete_left.2 fun ij => ?_
      exact hjc.comp ((continuous_const (y := (D.S.x ij.1, D.S'.x ij.2))).prodMk continuous_id)
    obtain ⟨Mb, hMb⟩ := ((isCompact_univ (X := Fin D.S.n × Fin D.S'.n)).prod (isCompact_Icc (a := -L) (b := L))).exists_bound_of_continuousOn h2.continuousOn
    refine ⟨Mb, fun l => hMb (l.1, max (-L) (min l.2 L)) ⟨mem_univ _, le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩⟩
  have hXb : ∀ u, ∀ᵐ w ∂P, ‖X u w‖ ≤ Mb + ‖v₀‖ := fun u => by
    filter_upwards [hy] with w hw
    refine (norm_add_le _ _).trans (add_le_add (hMb _) ?_)
    rw [norm_smul, Real.norm_of_nonneg (hf01 u _ hw.1).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf01 u _ hw.1).2
  have hXsm : ∀ u, AEStronglyMeasurable (X u) P := fun u =>
    (hXm.comp measurable_prodMk_left).aestronglyMeasurable
  have hXL : ∀ u, MemLp (X u) 2 P := fun u => MemLp.of_bound (hXsm u) _ (hXb u)
  obtain ⟨q, hq⟩ : ∃ q : ℝ → PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')), q = fun u => lawOf ((hXL u).toLp (X u)) := ⟨_, rfl⟩
  -- continuity of the curve in L² and so of the laws
  have hcL : Continuous fun u => (hXL u).toLp (X u) := by
    refine continuous_iff_continuousAt.2 fun u₀ => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun u => ∫ w, ‖X u w - X u₀ w‖ ^ 2 ∂P) (𝓝 u₀) (𝓝 0) := by
      have h2 : Tendsto (fun u => ∫ w, ‖X u w - X u₀ w‖ ^ 2 ∂P) (𝓝 u₀) (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => ((Mb + ‖v₀‖) + (Mb + ‖v₀‖)) ^ 2)
          (.of_forall fun u => (((hXsm u).sub (hXsm u₀)).norm.pow 2)) (.of_forall fun u => ?_) (integrable_const _) ?_
        · filter_upwards [hXb u, hXb u₀] with w h3 h4
          rw [norm_pow, norm_norm]
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add h3 h4)
        · refine ae_of_all _ fun w => ?_
          have h3 : Continuous fun u => X u w := by simp only [hX, hf]; fun_prop
          have h4 : Tendsto (fun u => ‖X u w - X u₀ w‖ ^ 2) (𝓝 u₀) (𝓝 (‖X u₀ w - X u₀ w‖ ^ 2)) :=
            ((h3.sub (continuous_const (y := X u₀ w))).norm.pow 2).tendsto u₀
          simpa using h4
      simpa using h2
    have h5 : ∀ u, dist ((hXL u).toLp (X u)) ((hXL u₀).toLp (X u₀)) = √(∫ w, ‖X u w - X u₀ w‖ ^ 2 ∂P) := fun u => by
      rw [dist_eq_norm, ← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1
      simp only [real_inner_self_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp ((hXL u).sub (hXL u₀))] with w hw
      rw [hw]; rfl
    simp only [h5]
    simpa using h1.sqrt
  have hqmeas : ∀ u, (q u).meas = P.map (X u) := fun u => by
    rw [hq]
    exact (lawOf_meas _).trans (Measure.map_congr (MemLp.coeFn_toLp (hXL u)))
  -- the target has a Gaussian moment
  have hpG : HasGaussianMoment (D.p t).meas := by
    have T := D.target t ⟨htpos, htt₁⟩
    have hrc : Continuous (D.r t) := T.analytic.continuous
    have hsm : ContDiff ℝ 2 fun z => -Real.log (D.r t z) :=
      ((contDiffOn_univ.1 (T.analytic.analyticOn.contDiffOn uniqueDiffOn_univ)).log fun z => (T.pos z).ne').neg
    have hHess : HessianGE 0.93 fun z => -Real.log (D.r t z) := fun x u => by
      rcases eq_or_ne u 0 with h | h
      · subst h
        have : iteratedFDeriv ℝ 2 (fun z => -Real.log (D.r t z)) x ![0, 0] = 0 :=
          (iteratedFDeriv ℝ 2 (fun z => -Real.log (D.r t z)) x).map_coord_zero 0 rfl
        rw [this]; simp
      · exact (T.hessian x u h).1.le
    refine IsStronglyLogConcave.hasGaussianMoment (m := 0.93) (by norm_num) ⟨_, hsm, hHess, ?_⟩
    have h1 : ∫ z, D.r t z = 1 := by
      have h2 : ∫⁻ z, ENNReal.ofReal (D.r t z) = 1 := by
        have h3 : (D.p t).meas univ = 1 := measure_univ
        rw [T.density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h3
        exact h3
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (T.pos z).le) hrc.aestronglyMeasurable, h2]
      simp
    have h4 : (fun z => Real.exp (-(-Real.log (D.r t z)))) = D.r t := funext fun z => by
      rw [neg_neg, Real.exp_log (T.pos z)]
    have h5 : ∀ z, Real.exp (-(-Real.log (D.r t z))) = D.r t z := fun z => congrFun h4 z
    unfold HasPotential Measure.tilted
    simp only [h5, h1, div_one]
    exact T.density
  have hvc : Continuous (Function.uncurry fun u => velocity ε (q u) (D.p t)) := by
    rw [hq]
    exact velocity_cont ε (fun u => (hXL u).toLp (X u)) hcL (D.p t) hpG
  -- the error
  set err : ℝ → ((Fin D.S.n × Fin D.S'.n) × ℝ) × ℝ → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') :=
    fun u w => if 0 < u then (if u ≤ w.2 then w.2⁻¹ • v₀ else 0) - velocity ε (q u) (D.p t) (X u w) else 0 with herr
  have herrm : Measurable (Function.uncurry err) := by
    have h1 : Measurable fun z : ℝ × (((Fin D.S.n × Fin D.S'.n) × ℝ) × ℝ) => velocity ε (q z.1) (D.p t) (X z.1 z.2) :=
      hvc.measurable.comp (measurable_fst.prodMk hXm)
    have h2 : Measurable fun z : ℝ × (((Fin D.S.n × Fin D.S'.n) × ℝ) × ℝ) =>
        if z.1 ≤ z.2.2 then z.2.2⁻¹ • v₀ else (0 : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) :=
      Measurable.ite (measurableSet_le measurable_fst (measurable_snd.comp measurable_snd))
        ((measurable_snd.comp measurable_snd).inv.smul_const v₀) measurable_const
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (h2.sub h1) measurable_const
  -- third hypothesis
  have hbdd : ∀ u ∈ Ico (0 : ℝ) 1, (q u).meas = P.map (X u) ∧ ∃ M : ℝ≥0, ∀ s ∈ Icc 0 u, eLpNorm (X s) ⊤ P ≤ M := by
    intro u _
    refine ⟨hqmeas u, (Mb + ‖v₀‖).toNNReal, fun s _ => ?_⟩
    rw [eLpNorm_exponent_top (f := X s) (hXsm s)]
    exact eLpNormEssSup_le_of_ae_bound (hXb s)
  -- the integral equation
  have hint : ∀ᵐ w ∂P, ∀ u ∈ Ico (0 : ℝ) 1,
      IntervalIntegrable (fun s => velocity ε (q s) (D.p t) (X s w) + err s w) volume 0 u ∧
      X u w = X 0 w + ∫ s in (0 : ℝ)..u, (velocity ε (q s) (D.p t) (X s w) + err s w) := by
    filter_upwards [hy] with w hw u hu
    have hy0 : 0 < w.2 := hw.1
    set g : ℝ → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') := (Iic w.2).indicator fun _ => w.2⁻¹ • v₀ with hg
    have hae : ∀ᵐ s : ℝ, s ∈ uIoc 0 u → g s = velocity ε (q s) (D.p t) (X s w) + err s w := by
      refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le hu.1] at hs
      simp only [herr, if_pos hs.1, hg, indicator_apply, mem_Iic]
      abel
    have hgi : IntervalIntegrable g volume 0 u := by
      refine intervalIntegrable_iff.2 (Integrable.indicator ?_ measurableSet_Iic)
      exact intervalIntegrable_iff.1 intervalIntegrable_const
    refine ⟨hgi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hae), ?_⟩
    rw [← intervalIntegral.integral_congr_ae hae]
    have h1 : ∫ s in (0 : ℝ)..u, g s = (min u w.2) • (w.2⁻¹ • v₀) := by
      rw [intervalIntegral.integral_of_le hu.1, hg, setIntegral_indicator measurableSet_Iic]
      have : Ioc 0 u ∩ Iic w.2 = Ioc 0 (min u w.2) := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff]; tauto
      rw [this, setIntegral_const, Real.volume_real_Ioc_of_le (le_min hu.1 hy0.le), sub_zero]
    rw [h1, smul_smul]
    have h2 : f u w.2 = min u w.2 * w.2⁻¹ := by
      simp only [hf, max_eq_left hu.1]
      rcases le_total u w.2 with h | h
      · rw [min_eq_left h, min_eq_right ((div_le_one hy0).2 h), div_eq_mul_inv]
      · rw [min_eq_right h, min_eq_left ((one_le_div hy0).2 h), mul_inv_cancel₀ hy0.ne']
    have h3 : f 0 w.2 = 0 := by simp [hf]
    simp only [hX, h2, h3, zero_smul, add_zero]
  -- facts on the coordinates
  have hbl : ∀ u w, blocks (X u w) - joinE (D.S.x w.1.1.1) (D.S'.x w.1.1.2) = f u w.2 • blocks v₀ := by
    intro u w
    have h1 : blocks (X u w) = blocks (base w.1) + f u w.2 • blocks v₀ := by
      simp only [hX]; ext k; simp [blocks]
    have h2 : blocks (base w.1) = joinE (D.S.x w.1.1.1) (D.S'.x w.1.1.2) := by
      ext k; simp [hbase, blocks, joint, joinE]
    rw [h1, h2]; abel
  have hlc : ∀ u w, lastCoord (X u w) = max (-L) (min w.1.2 L) := by
    intro u w
    simp [hX, hbase, hv₀, lastCoord, joint, joinE]
  have hnv : ‖blocks v₀‖ = 1 := by
    have h1 : blocks v₀ = joinE (EuclideanSpace.single i₀ 1) 0 := by
      ext k; simp [hv₀, blocks, joint, joinE]
    have h2 : joinE (EuclideanSpace.single i₀ (1 : ℝ)) (0 : Blk J e') = EuclideanSpace.single (Sum.inl i₀) 1 := by
      classical
      ext k
      rcases k with k | k <;> simp [joinE, Pi.single_apply]
    rw [h1, h2]; simp
  -- apply the statement
  have concl := H t L htpos htt₀ htt₁ hL ε rfl (((Fin D.S.n × Fin D.S'.n) × ℝ) × ℝ) P Prod.fst hlaw
    1 X err q hXm herrm hbdd hint
  simp only at concl
  have hζ0 : ∀ w : ((Fin D.S.n × Fin D.S'.n) × ℝ) × ℝ, blocks (X 0 w) - joinE (D.S.x w.1.1.1) (D.S'.x w.1.1.2) = 0 := fun w => by
    rw [hbl]; simp [hf]
  have hlcm : ∀ u, AEStronglyMeasurable (fun w => lastCoord (X u w)) P := fun u => by
    have : (fun w => lastCoord (X u w)) = fun w => max (-L) (min w.1.2 L) := funext (hlc u)
    rw [this]
    exact (by fun_prop : Measurable fun w : ((Fin D.S.n × Fin D.S'.n) × ℝ) × ℝ => max (-L) (min w.1.2 L)).aestronglyMeasurable
  have hζm : ∀ u, AEStronglyMeasurable (fun w => blocks (X u w) - joinE (D.S.x w.1.1.1) (D.S'.x w.1.1.2)) P := fun u => by
    have : (fun w => blocks (X u w) - joinE (D.S.x w.1.1.1) (D.S'.x w.1.1.2)) = fun w => f u w.2 • blocks v₀ := funext (hbl u)
    rw [this]
    exact ((hfm.comp (measurable_const.prodMk measurable_snd)).smul_const (blocks v₀)).aestronglyMeasurable
  have hlast : ∀ u, eLpNorm (fun w => lastCoord (X u w)) ⊤ P < ENNReal.ofReal (2 * L) := fun u => by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.2 (by linarith : L < 2 * L))
    rw [eLpNorm_exponent_top (f := fun w => lastCoord (X u w)) (hlcm u)]
    refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun w => ?_)
    rw [hlc, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hin : eLpNorm (fun w => blocks (X 0 w) - joinE (D.S.x w.1.1.1) (D.S'.x w.1.1.2)) ⊤ P +
      eLpNorm (fun w => lastCoord (X 0 w) - max (-L) (min w.1.2 L)) ⊤ P ≤ ENNReal.ofReal (t ^ 26) := by
    have h1 : (fun w => blocks (X 0 w) - joinE (D.S.x w.1.1.1) (D.S'.x w.1.1.2)) = 0 := funext hζ0
    have h2 : (fun w => lastCoord (X 0 w) - max (-L) (min w.1.2 L)) = 0 := funext fun w => by rw [hlc]; simp
    rw [h1, h2]; simp
  -- after time 0 the region is left at once
  have hout : ∀ u : ℝ, 0 < u → u < 1 → ¬ eLpNorm (fun w => blocks (X u w) - joinE (D.S.x w.1.1.1) (D.S'.x w.1.1.2)) ⊤ P
      < ENNReal.ofReal (t ^ (17 / 4 : ℝ)) := by
    intro u hu0 hu1 hlt
    have h1 : ENNReal.ofReal (t ^ (17 / 4 : ℝ)) < 1 :=
      ENNReal.ofReal_lt_one.2 (Real.rpow_lt_one htpos.le ht1 (by norm_num))
    have h2 : ∀ᵐ w ∂P, ‖f u w.2‖ < 1 := by
      have := ae_le_eLpNormEssSup (f := fun w => blocks (X u w) - joinE (D.S.x w.1.1.1) (D.S'.x w.1.1.2)) (μ := P)
      filter_upwards [this] with w hw
      have h3 := lt_of_le_of_lt hw (lt_of_eq_of_lt (eLpNorm_exponent_top (f := fun w => blocks (X u w) - joinE (D.S.x w.1.1.1) (D.S'.x w.1.1.2)) (hζm u)).symm (hlt.trans h1))
      rw [hbl, enorm_smul] at h3
      have h4 : ‖blocks v₀‖ₑ = 1 := by rw [← ofReal_norm, hnv, ENNReal.ofReal_one]
      rw [h4, mul_one, ← ofReal_norm, ENNReal.ofReal_lt_one] at h3
      exact h3
    have h5 : ∀ᵐ w ∂P, u < w.2 := by
      filter_upwards [h2, hy] with w hw hw'
      by_contra h
      rw [not_lt] at h
      have h6 : f u w.2 = 1 := by
        simp only [hf, max_eq_left hu0.le]
        exact min_eq_left ((one_le_div hw'.1).2 h)
      rw [h6, norm_one] at hw
      exact lt_irrefl _ hw
    have h7 : P {w | ¬ u < w.2} = 0 := ae_iff.1 h5
    have h8 : {w : ((Fin D.S.n × Fin D.S'.n) × ℝ) × ℝ | ¬ u < w.2} = univ ×ˢ Iic u := by
      ext w; simp [not_lt]
    rw [h8, hP, Measure.prod_prod, measure_univ, one_mul, hν, Measure.restrict_apply measurableSet_Iic] at h7
    have h9 : Iic u ∩ Ioc (0 : ℝ) 1 = Ioc 0 u := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hu1.le⟩
    rw [h9, Real.volume_Ioc, sub_zero, ENNReal.ofReal_eq_zero] at h7
    linarith
  have herrh : ∀ u ∈ Ico (0 : ℝ) 1, (∀ s ∈ Icc 0 u,
      eLpNorm (fun w => blocks (X s w) - joinE (D.S.x w.1.1.1) (D.S'.x w.1.1.2)) ⊤ P < ENNReal.ofReal (t ^ (17 / 4 : ℝ)) ∧
        eLpNorm (fun w => lastCoord (X s w)) ⊤ P < ENNReal.ofReal (2 * L)) →
      eLpNorm (err u) ⊤ P ≤ ENNReal.ofReal (t ^ 50) := by
    intro u hu hin'
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst h
      have : err 0 = 0 := funext fun w => by simp [herr]
      rw [this]; simp
    · exact absurd (hin' u ⟨hu.1, le_rfl⟩).1 (hout u h hu.2)
  have := concl hin herrh (1 / 2) ⟨by norm_num, by norm_num⟩
  exact hout (1 / 2) (by norm_num) (by norm_num) this.1

end SGF
