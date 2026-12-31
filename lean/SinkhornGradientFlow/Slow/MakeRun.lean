module

public import SinkhornGradientFlow.Slow.Force
public import SinkhornGradientFlow.Flow.Field
public import SinkhornGradientFlow.Flow.Realize
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness

/-! # Proposition C.11: from the evolution in physical time to a `Run` before first contact (l. 17573–17626) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

section moves
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the velocity is bounded on a ball, uniformly over the laws carried by that ball -/
theorem bounded_field (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ q : PTwo V,
    (∀ᵐ x ∂q.meas, ‖x‖ ≤ R) → ∀ x : V, ‖x‖ ≤ R → ‖velocity ε q p x‖ ≤ K := by
  have hS : IsCompact (closure {q : PTwo V | ∀ᵐ x ∂q.meas, ‖x‖ ≤ R}) := by
    refine (WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le (p := 2) ENNReal.ofNat_ne_top (0 : V)).2
      fun η _ => ⟨(R + 1).toNNReal, fun μ hμ => ?_⟩
    have h0 : ((μ : ProbabilityMeasure V) : Measure V) {y : V | (R + 1).toNNReal ≤ nnDist (0 : V) y} = 0 := by
      refine measure_mono_null (fun y hy => ?_) (show ((μ : ProbabilityMeasure V) : Measure V) {x : V | ¬ ‖x‖ ≤ R} = 0 from ae_iff.1 hμ)
      have h1 : R + 1 ≤ (nnDist (0 : V) y : ℝ) := Real.toNNReal_le_iff_le_coe.1 hy
      rw [coe_nnDist, dist_zero_left] at h1
      simp only [mem_ofPred_eq, not_le]; linarith
    rw [setLIntegral_measure_zero _ _ h0]; exact zero_le
  have hc : Continuous (Function.uncurry fun q : PTwo V => velocity ε q p) :=
    continuous_uncurry_velocity (T := PTwo V) (ε := fun _ => ε) (q := id) continuous_const continuous_id hp
  obtain ⟨K, hK⟩ := ((hS.prod (isCompact_closedBall (0 : V) R)).image hc.norm).bddAbove
  refine ⟨max K 0, le_max_right _ _, fun q hq x hx => le_max_of_le_left (hK ⟨(q, x), ⟨subset_closure hq, by simpa using hx⟩, rfl⟩)⟩

/-- the corrected hypothesis makes the positions Lipschitz in the supremum norm on every `[0,u]`, `u < T`. This excludes the
example against the printed statement, where the positions jump by one in this norm at the time zero -/
theorem moves (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} {X err : ℝ → Ω → V} {q : ℝ → PTwo V} (hX : Measurable (Function.uncurry X))
    (he : Measurable (Function.uncurry err))
    (hq : ∀ u ∈ Ico 0 T, (q u).meas = P.map (X u) ∧ ∃ M : ℝ≥0, ∀ s ∈ Icc 0 u, eLpNorm (X s) ⊤ P ≤ M ∧ eLpNorm (err s) ⊤ P ≤ M)
    (heq : ∀ᵐ w ∂P, ∀ u ∈ Ico 0 T, IntervalIntegrable (fun s => velocity ε (q s) p (X s w) + err s w) volume 0 u ∧
      X u w = X 0 w + ∫ s in (0 : ℝ)..u, (velocity ε (q s) p (X s w) + err s w)) :
    ∀ u ∈ Ico 0 T, ∃ K : ℝ, ∀ s ∈ Icc 0 u, ∀ s' ∈ Icc 0 u, eLpNorm (fun w => X s w - X s' w) ⊤ P ≤ ENNReal.ofReal (K * |s - s'|) := by
  intro u hu
  obtain ⟨M, hM⟩ := (hq u hu).2
  obtain ⟨K, hK0, hK⟩ := bounded_field ε hp M
  have ae1 (F : ℝ → Ω → V) (hF : Measurable (Function.uncurry F)) (s : ℝ) (h : eLpNorm (F s) ⊤ P ≤ M) : ∀ᵐ w ∂P, ‖F s w‖ ≤ M := by
    have mF' : AEStronglyMeasurable (F s) P := (hF.comp measurable_prodMk_left).aestronglyMeasurable
    rw [eLpNorm_exponent_top mF'] at h
    filter_upwards [ae_le_eLpNormEssSup (f := F s) (μ := P)] with w hw
    have := hw.trans h
    rw [eNorm_eq_nnNorm] at this; exact_mod_cast this
  have key : ∀ᵐ w ∂P, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) u)), ‖X s w‖ ≤ M ∧ ‖err s w‖ ≤ M := by
    have hm : MeasurableSet {z : ℝ × Ω | ‖X z.1 z.2‖ ≤ M ∧ ‖err z.1 z.2‖ ≤ M} :=
      (measurableSet_le hX.norm measurable_const).inter (measurableSet_le he.norm measurable_const)
    have h1 : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) u)), ∀ᵐ w ∂P, ‖X s w‖ ≤ M ∧ ‖err s w‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (ae1 X hX s (hM s hs).1).and (ae1 err he s (hM s hs).2)
    exact Measure.ae_ae_comm hm |>.1 h1
  have law : ∀ s ∈ Icc (0 : ℝ) u, ∀ᵐ x ∂(q s).meas, ‖x‖ ≤ M := fun s hs => by
    rw [(hq s ⟨hs.1, hs.2.trans_lt hu.2⟩).1]
    have mX : Measurable (X s) := hX.comp measurable_prodMk_left
    exact (ae_map_iff mX.aemeasurable (measurableSet_le measurable_norm measurable_const)).2 (ae1 X hX s (hM s hs).1)
  have main : ∀ s ∈ Icc (0 : ℝ) u, ∀ s' ∈ Icc (0 : ℝ) u, ∀ᵐ w ∂P, ‖X s w - X s' w‖ ≤ (K + M) * |s - s'| := fun s hs s' hs' => by
    filter_upwards [heq, key] with w hw hb
    obtain ⟨i1, e1⟩ := hw s ⟨hs.1, hs.2.trans_lt hu.2⟩
    obtain ⟨i2, e2⟩ := hw s' ⟨hs'.1, hs'.2.trans_lt hu.2⟩
    rw [e1, e2, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left i1 i2]
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    have h2 := (ae_restrict_iff' (measurableSet_Icc (a := (0 : ℝ)) (b := u))).1 hb
    filter_upwards [h2] with r hr hr'
    have hr0 : r ∈ Icc (0 : ℝ) u := by
      have := uIoc_subset_uIcc hr'
      exact (uIcc_subset_Icc hs' hs) this
    obtain ⟨a1, a2⟩ := hr hr0
    exact (norm_add_le _ _).trans (add_le_add (hK _ (law r hr0) _ a1) a2)
  refine ⟨K + M, fun s hs s' hs' => ?_⟩
  exact eLpNorm_le_of_ae_bound ((hX.comp measurable_prodMk_left).sub (hX.comp measurable_prodMk_left)).aestronglyMeasurable (main s hs s' hs') |>.trans (by simp)

/-- a bound for the supremum norm holds almost everywhere -/
theorem ae_le_of_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → V} (hf : AEStronglyMeasurable f P) {r : ℝ} (hr : 0 ≤ r)
    (h : eLpNorm f ⊤ P ≤ ENNReal.ofReal r) : ∀ᵐ w ∂P, ‖f w‖ ≤ r := by
  rw [eLpNorm_exponent_top hf] at h
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := P)] with w hw
  have := hw.trans h
  rw [← ofReal_norm] at this
  exact (ENNReal.ofReal_le_ofReal_iff hr).1 this

/-- the laws move continuously, because the positions do so in the supremum norm -/
theorem continuousOn_law {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {X : ℝ → Ω → V} {q : ℝ → PTwo V} {u K : ℝ} (hq : ∀ s ∈ Icc 0 u, (q s).meas = P.map (X s))
    (hb : ∀ s ∈ Icc 0 u, eLpNorm (X s) ⊤ P < ⊤)
    (hK : ∀ s ∈ Icc 0 u, ∀ s' ∈ Icc 0 u, eLpNorm (fun w => X s w - X s' w) ⊤ P ≤ ENNReal.ofReal (K * |s - s'|)) : ContinuousOn q (Icc 0 u) := by
  have m : ∀ s ∈ Icc 0 u, MemLp (X s) 2 P := fun s hs => ((memLp_iff_eLpNorm_of_ne_zero (by simp)).2 (hb s hs)).mono_exponent le_top
  have d : ∀ s ∈ Icc 0 u, ∀ s' ∈ Icc 0 u, dist (q s) (q s') ≤ |K| * |s - s'| := fun s hs s' hs' => by
    have e : ∀ r (hr : r ∈ Icc 0 u), q r = lawOf ((m r hr).toLp (X r)) := fun r hr => PTwo.ext_meas (by
      rw [lawOf_meas, hq r hr]; exact (Measure.map_congr (m r hr).coeFn_toLp).symm)
    rw [e s hs, e s' hs']
    refine (dist_lawOf_le _ _).trans ?_
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have h1 : eLpNorm (X s - X s') 2 P ≤ eLpNorm (X s - X s') ⊤ P := eLpNorm_le_eLpNorm_of_exponent_le le_top
    exact h1.trans ((hK s hs s' hs').trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))))
  refine (LipschitzOnWith.of_dist_le_mul (K := |K|.toNNReal) fun s hs s' hs' => ?_).continuousOn
  rw [Real.coe_toNNReal _ (abs_nonneg _), Real.dist_eq]
  exact d s hs s' hs'

/-- induction along an interval: a property that holds at the left end, passes to the next times and to the limit of
earlier times, holds everywhere -/
theorem time_induction {A : ℝ → Prop} {b : ℝ} (h0 : A 0) (right : ∀ u ∈ Ico 0 b, (∀ r ∈ Icc 0 u, A r) → ∀ᶠ r in 𝓝[>] u, A r)
    (left : ∀ u ∈ Ioc 0 b, (∀ r ∈ Ico 0 u, A r) → A u) : ∀ u ∈ Icc 0 b, A u := by
  intro u hu
  by_contra hA
  have ne : {r | r ∈ Icc 0 b ∧ ¬ A r}.Nonempty := ⟨u, hu, hA⟩
  have bd : BddBelow {r | r ∈ Icc 0 b ∧ ¬ A r} := ⟨0, fun r hr => hr.1.1⟩
  set z := sInf {r | r ∈ Icc 0 b ∧ ¬ A r} with hz
  have z0 : 0 ≤ z := le_csInf ne fun r hr => hr.1.1
  have zb : z ≤ b := (csInf_le bd ⟨hu, hA⟩).trans hu.2
  have below : ∀ r ∈ Ico 0 z, A r := fun r hr => by
    by_contra h
    exact absurd (csInf_le bd ⟨⟨hr.1, hr.2.le.trans zb⟩, h⟩) (not_le.2 hr.2)
  have Az : A z := by
    rcases z0.eq_or_lt with h | h
    · rwa [← h]
    · exact left z ⟨h, zb⟩ below
  have up : ∀ r ∈ Icc 0 z, A r := fun r hr => by
    rcases hr.2.eq_or_lt with h | h
    · rwa [h]
    · exact below r ⟨hr.1, h⟩
  have zlt : z < b := by
    refine lt_of_le_of_ne zb fun h => hA (up u ⟨hu.1, hu.2.trans h.ge⟩)
  obtain ⟨y, hy, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (right z ⟨z0, zlt⟩ up)
  obtain ⟨r, hr, hr'⟩ := exists_lt_of_csInf_lt ne (show z < y from hy)
  rcases (csInf_le bd hr).eq_or_lt with h1 | h1
  · exact hr.2 (h1 ▸ Az)
  · exact hr.2 (h ⟨h1, hr'⟩)

end moves

namespace Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

theorem gaussian_target (D : Data J e e') {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) : HasGaussianMoment (D.p t).meas := by
  obtain ⟨a, C₁, a0, -, hexp⟩ := D.exp_moments
  exact ⟨a, a0, (gaussianMoment_real a0 (hexp t ht).2.2.2.gaussianMomentLE).1⟩

/-- the evolution of the proposition on `[0,u]`, in the time `s = t^48 u`, as long as the region holds -/
theorem exists_run {s : D.Selection} {cs Ccut t : ℝ} (ht : t ∈ Ioo 0 D.t₁) (Λ : D.Space) {ε : Coeff} (hε : ε.1 = t⁻¹) {T : ℝ}
    {X err : ℝ → Λ.Ω → Jt J e e'} {q : ℝ → PTwo (Jt J e e')} (mX : Measurable (Function.uncurry X)) (me : Measurable (Function.uncurry err))
    (hq : ∀ u ∈ Ico 0 T, (q u).meas = Λ.P.map (X u) ∧ ∃ M : ℝ≥0, ∀ s ∈ Icc 0 u, eLpNorm (X s) ⊤ Λ.P ≤ M ∧ eLpNorm (err s) ⊤ Λ.P ≤ M)
    (heq : ∀ᵐ w ∂Λ.P, ∀ u ∈ Ico 0 T, IntervalIntegrable (fun s => velocity ε (q s) (D.p t) (X s w) + err s w) volume 0 u ∧
      X u w = X 0 w + ∫ s in (0 : ℝ)..u, (velocity ε (q s) (D.p t) (X s w) + err s w))
    (start : ∀ᵐ w ∂Λ.P, ‖blocks (X 0 w) - D.site (Λ.lab w).1‖ ≤ t ^ 26 ∧ |lastCoord (X 0 w) - EndText.clip (D.L Ccut t) (Λ.lab w).2| ≤ t ^ 26)
    {u : ℝ} (hu : u ∈ Ico 0 T) (region : ∀ r ∈ Icc 0 u, (∀ᵐ w ∂Λ.P, ‖blocks (X r w) - D.site (Λ.lab w).1‖ ≤ t ^ (17 / 4 : ℝ)) ∧
      IsLast Λ s cs Ccut t (fun w => lastCoord (X r w)) ∧ ∀ᵐ w ∂Λ.P, ‖err r w‖ ≤ t ^ 50) :
    ∃ R : Run s cs Ccut t Λ (t ^ 48 * u), ∀ r ∈ Icc 0 u, (R.st (t ^ 48 * r)).X = X r := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = t ^ 48 := ⟨_, rfl⟩
  have p : 0 < b := by rw [hb]; exact pow_pos ht.1 48
  rw [← hb]
  obtain ⟨M, hM⟩ := (hq u hu).2
  obtain ⟨K, hK⟩ := moves ε (D.gaussian_target ht) Λ.P mX me hq heq u hu
  have mXs : ∀ s, Measurable (X s) := fun s => mX.comp measurable_prodMk_left
  have mes : ∀ s, Measurable (err s) := fun s => me.comp measurable_prodMk_left
  have sub : ∀ r ∈ Icc 0 u, r ∈ Ico 0 T := fun r hr => ⟨hr.1, hr.2.trans_lt hu.2⟩
  have cq : ContinuousOn q (Icc 0 u) := continuousOn_law Λ.P (fun r hr => (hq r (sub r hr)).1) (fun r hr => (hM r hr).1.trans_lt ENNReal.coe_lt_top) hK
  -- the clamped time
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun s => max 0 (min u (b⁻¹ * s)) := ⟨_, rfl⟩
  have cc : Continuous c := by rw [hc]; fun_prop
  have cm : ∀ s, c s ∈ Icc 0 u := fun s => by rw [hc]; exact ⟨le_max_left _ _, max_le hu.1 (min_le_left _ _)⟩
  have ce : ∀ s ∈ Icc 0 (b * u), c s = b⁻¹ * s := fun s hs => by
    have h1 : 0 ≤ b⁻¹ * s := mul_nonneg (inv_nonneg.2 p.le) hs.1
    have h2 : b⁻¹ * s ≤ u := by
      have := mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.2 p.le)
      rwa [inv_mul_cancel_left₀ p.ne'] at this
    simp only [hc]; rw [min_eq_right h2, max_eq_right h1]
  have cqc : Continuous fun s => q (c s) := cq.comp_continuous cc cm
  have cv : Continuous (Function.uncurry fun s x => velocity ε (q (c s)) (D.p t) x) :=
    continuous_uncurry_velocity (T := ℝ) (ε := fun _ => ε) (q := fun s => q (c s)) continuous_const cqc (D.gaussian_target ht)
  have mXc : Measurable (Function.uncurry fun s w => X (c s) w) := mX.comp ((cc.measurable.comp measurable_fst).prodMk measurable_snd)
  have mec : Measurable (Function.uncurry fun s w => err (c s) w) := me.comp ((cc.measurable.comp measurable_fst).prodMk measurable_snd)
  have mV : Measurable (Function.uncurry fun s w => b⁻¹ • (velocity ε (q (c s)) (D.p t) (X (c s) w) + err (c s) w)) :=
    ((cv.measurable.comp (measurable_fst.prodMk mXc)).add mec).const_smul b⁻¹
  have dv : ∀ (r : ℝ) (w : Λ.Ω), ‖err r w‖ ≤ t ^ 50 → ‖b⁻¹ • (velocity ε (q r) (D.p t) (X r w) + err r w) - b⁻¹ • velocity ε (q r) (D.p t) (X r w)‖ ≤ t ^ 2 := fun r w hw => by
    have e50 : t ^ 50 = b * t ^ 2 := by rw [hb, ← pow_add]
    rw [smul_add, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 p.le)]
    refine (mul_le_mul_of_nonneg_left hw (inv_nonneg.2 p.le)).trans (le_of_eq ?_)
    rw [e50, inv_mul_cancel_left₀ p.ne']
  have mVr : ∀ r, Measurable fun w => b⁻¹ • (velocity ε (q (c r)) (D.p t) (X (c r) w) + err (c r) w) := fun r => by
    have cvr : Continuous (velocity ε (q (c r)) (D.p t)) := cv.comp (Continuous.prodMk_right r)
    exact ((cvr.measurable.comp (mXs _)).add (mes _)).const_smul b⁻¹
  obtain ⟨st, hX, hV⟩ : ∃ st : ℝ → State s cs Ccut t Λ, (∀ r, (st r).X = X (c r)) ∧ ∀ r, (st r).V = fun w => b⁻¹ • (velocity ε (q (c r)) (D.p t) (X (c r) w) + err (c r) w) :=
    ⟨fun r =>
    { X := X (c r)
      V := fun w => b⁻¹ • (velocity ε (q (c r)) (D.p t) (X (c r) w) + err (c r) w)
      q := q (c r)
      ε := ε
      coeff := hε
      measX := mXs _
      measV := mVr r
      law := (hq _ (sub _ (cm r))).1
      block := (region _ (cm r)).1
      last := (region _ (cm r)).2.1
      vel := (region _ (cm r)).2.2.mono fun w hw => by rw [← hb]; exact dv _ w hw }, fun _ => rfl, fun _ => rfl⟩
  have c0 : c 0 = 0 := by rw [ce 0 ⟨le_rfl, mul_nonneg p.le hu.1⟩, mul_zero]
  have mX' : Measurable (Function.uncurry fun r w => (st r).X w) := by simp only [hX]; exact mXc
  have mV' : Measurable (Function.uncurry fun r w => (st r).V w) := by simp only [hV]; exact mV
  refine ⟨⟨st, ?_, mX', mV', ?_, ?_⟩, fun r hr => ?_⟩
  · exact mul_nonneg p.le hu.1
  · simp only [hX, hV, c0]
    filter_upwards [heq] with w hw σ hσ
    have hσ' : b⁻¹ * σ ∈ Icc 0 u := by rw [← ce σ hσ]; exact cm σ
    obtain ⟨i1, e1⟩ := hw _ (sub _ hσ')
    obtain ⟨g, hg⟩ : ∃ g : ℝ → Jt J e e', g = fun r => velocity ε (q r) (D.p t) (X r w) + err r w := ⟨_, rfl⟩
    have e2 : EqOn (fun r => b⁻¹ • g (b⁻¹ * r)) (fun r => b⁻¹ • (velocity ε (q (c r)) (D.p t) (X (c r) w) + err (c r) w)) (uIcc 0 σ) := fun r hr => by
      rw [uIcc_of_le hσ.1] at hr
      dsimp only
      rw [ce r ⟨hr.1, hr.2.trans hσ.2⟩, hg]
    rw [← hg] at i1 e1
    have i2 : IntervalIntegrable (fun r => b⁻¹ • g (b⁻¹ * r)) volume 0 σ := by
      have := (i1.comp_mul_left (c := b⁻¹)).smul b⁻¹
      rwa [zero_div, mul_div_cancel_left₀ _ (inv_ne_zero p.ne')] at this
    refine ⟨i2.congr (e2.mono uIoc_subset_uIcc), ?_⟩
    rw [← intervalIntegral.integral_congr e2, intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left, mul_zero, ce σ hσ]
    exact e1
  · unfold State.zeta State.H
    simp only [hX, c0]
    exact start
  · dsimp only
    rw [hX, ce _ ⟨mul_nonneg p.le hr.1, mul_le_mul_of_nonneg_left hr.2 p.le⟩, inv_mul_cancel_left₀ p.ne']

end Data

end SGF.SlowText
