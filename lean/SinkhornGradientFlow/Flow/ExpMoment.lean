module
public import SinkhornGradientFlow.Flow.Energy
public import SinkhornGradientFlow.Plans.BasePoint

/-! # Gaussian moments along the flow

(duhamel), (moment:jensen) and (moment:integral) of the manuscript (lines 3118–3155): the curve is the sum of
`e^{-t} X_0` and a term with a Gaussian moment bounded uniformly in time. The latter lies in a closed convex set of
`L²`, which contains the averages in the Duhamel formula. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℝ} {p : PTwo V} {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}

theorem measurable_expSq (a : ℝ) : Measurable fun x : V => ENNReal.ofReal (Real.exp (a * ‖x‖ ^ 2)) := by fun_prop

/-- Jensen's inequality for `e^{a|x|²}` -/
theorem ofReal_exp_sq_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {F : α → V}
    (hF : AEStronglyMeasurable F μ) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (Real.exp (a * ‖∫ x, F x ∂μ‖ ^ 2)) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖F x‖ ^ 2)) ∂μ := by
  by_cases hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖F x‖ ^ 2)) ∂μ = ⊤
  · rw [hfin]; exact le_top
  have hm : AEStronglyMeasurable (fun x => Real.exp (a * ‖F x‖ ^ 2)) μ :=
    (by fun_prop : Continuous fun v : V => Real.exp (a * ‖v‖ ^ 2)).comp_aestronglyMeasurable hF
  have hi : Integrable (fun x => Real.exp (a * ‖F x‖ ^ 2)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hm (ae_of_all _ fun _ => (Real.exp_pos _).le)).1 hfin
  have hFi : Integrable F μ := by
    refine Integrable.mono' ((hi.div_const a).add (integrable_const 1)) hF (ae_of_all _ fun x => ?_)
    have h1 := Real.add_one_le_exp (a * ‖F x‖ ^ 2)
    have h2 : ‖F x‖ ^ 2 ≤ Real.exp (a * ‖F x‖ ^ 2) / a := by rw [le_div_iff₀ ha]; linarith
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖F x‖ - 1)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  set c := ∫ x, F x ∂μ with hc
  have hin : Integrable (fun x => ⟪c, F x⟫) μ := hFi.const_inner c
  have i1 : Integrable (fun x => 2 * a * (⟪c, F x⟫ - ‖c‖ ^ 2)) μ := (hin.sub (integrable_const _)).const_mul _
  have i2 : Integrable (fun x => 1 + 2 * a * (⟪c, F x⟫ - ‖c‖ ^ 2)) μ := (integrable_const 1).add i1
  have h1 : ∫ x, Real.exp (a * ‖c‖ ^ 2) * (1 + 2 * a * (⟪c, F x⟫ - ‖c‖ ^ 2)) ∂μ = Real.exp (a * ‖c‖ ^ 2) := by
    rw [integral_const_mul, integral_add (integrable_const _) i1,
      integral_const_mul, integral_sub hin (integrable_const _), integral_inner hFi, ← hc]
    simp
  rw [← h1]
  refine integral_mono (i2.const_mul _) hi fun x => ?_
  have h2 : ‖F x‖ ^ 2 - ‖c‖ ^ 2 ≥ 2 * (⟪c, F x⟫ - ‖c‖ ^ 2) := by
    have := norm_sub_sq_real c (F x)
    nlinarith [sq_nonneg ‖c - F x‖]
  have h3 := Real.add_one_le_exp (a * (‖F x‖ ^ 2 - ‖c‖ ^ 2))
  have h4 : Real.exp (a * ‖F x‖ ^ 2) = Real.exp (a * ‖c‖ ^ 2) * Real.exp (a * (‖F x‖ ^ 2 - ‖c‖ ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  simp only
  rw [h4]
  gcongr
  nlinarith

theorem lintegral_exp_sq_condMean_le (ε : Coeff) (q ν : PTwo V) {a : ℝ} (ha : 0 < a) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖condMean ε q ν x‖ ^ 2)) ∂q.meas ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂ν.meas := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  have hF : Measurable fun z : V × V => ENNReal.ofReal (Real.exp (a * ‖z.2‖ ^ 2)) := (measurable_expSq a).comp measurable_snd
  rw [← (isCoupling_optimalPlan ε q ν).measurePreserving_snd.lintegral_comp (measurable_expSq a),
    ← h.lintegral_lintegral_rowLaw_prod hF]
  refine lintegral_mono_ae ?_
  filter_upwards [h.ae_isProbabilityMeasure_rowLaw] with x hx
  rw [h.condMean_eq]
  exact ofReal_exp_sq_integral_le _ aestronglyMeasurable_id ha

theorem lintegral_exp_sq_sub_condMean_self_le (ε : Coeff) (q : PTwo V) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (2 * ε.1)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖x - condMean ε q q x‖ ^ 2)) ∂q.meas ≤
      ENNReal.ofReal ((1 - 2 * a * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2)) := by
  obtain ⟨f, h⟩ := exists_isDualPair_self ε q
  have hF : Measurable fun z : V × V => ENNReal.ofReal (Real.exp (a * ‖z.1 - z.2‖ ^ 2)) := by fun_prop
  refine le_trans ?_ (lintegral_exp_sq_sub_le ε q ha ha')
  rw [← h.lintegral_lintegral_rowLaw_prod hF]
  have hfin := ((lintegral_exp_sq_sub_le ε q ha ha').trans_lt ENNReal.ofReal_lt_top).ne
  rw [← h.lintegral_lintegral_rowLaw_prod hF] at hfin
  have hm : Measurable fun x => ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖x - y‖ ^ 2)) ∂(rowLaw ε q f x) :=
    hF.lintegral_kernel_prod_right' (κ := rowKernel ε q h.measurable_right)
  refine lintegral_mono_ae ?_
  filter_upwards [h.ae_isProbabilityMeasure_rowLaw, ae_lt_top hm hfin] with x hx hx2
  have hi : Integrable (fun y : V => x - y) (rowLaw ε q f x) := by
    have h2 : Integrable (fun y : V => Real.exp (a * ‖x - y‖ ^ 2)) (rowLaw ε q f x) :=
      (lintegral_ofReal_ne_top_iff_integrable (by fun_prop : Continuous fun y : V =>
        Real.exp (a * ‖x - y‖ ^ 2)).aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)).1 hx2.ne
    refine Integrable.mono' ((h2.div_const a).add (integrable_const 1)) (by fun_prop) (ae_of_all _ fun y => ?_)
    have h1 := Real.add_one_le_exp (a * ‖x - y‖ ^ 2)
    have h3 : ‖x - y‖ ^ 2 ≤ Real.exp (a * ‖x - y‖ ^ 2) / a := by rw [le_div_iff₀ ha]; linarith
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖x - y‖ - 1)]
  have hid : Integrable (fun y : V => y) (rowLaw ε q f x) := by
    refine ((integrable_const x).sub hi).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]; abel
  have e : x - condMean ε q q x = ∫ y, (x - y) ∂(rowLaw ε q f x) := by
    rw [h.condMean_eq, integral_sub (integrable_const x) hid]; simp
  rw [e]
  exact ofReal_exp_sq_integral_le _ hi.aestronglyMeasurable ha

/-- (moment:jensen) for the source of the Duhamel formula -/
theorem lintegral_exp_sq_add_drift_le (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) {b : ℝ} (hb : 0 < b)
    (hb' : 4 * b < 1 / (2 * ε.1)) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖(X + drift ε p X : Lp V 2 P) w‖ ^ 2)) ∂P ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (4 * b * ‖y‖ ^ 2)) ∂p.meas +
        ENNReal.ofReal ((1 - 2 * (4 * b) * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2)) := by
  have hX := measurePreserving_lawOf X
  have m1 : Measurable fun x => ENNReal.ofReal (Real.exp (4 * b * ‖condMean ε (lawOf X) p x‖ ^ 2)) :=
    (measurable_expSq (4 * b)).comp (measurable_condMean ε (lawOf X) p)
  have m2 : Measurable fun x => ENNReal.ofReal (Real.exp (4 * b * ‖x - condMean ε (lawOf X) (lawOf X) x‖ ^ 2)) :=
    (measurable_expSq (4 * b)).comp (measurable_id.sub (measurable_condMean ε (lawOf X) (lawOf X)))
  refine le_trans ?_ (add_le_add (lintegral_exp_sq_condMean_le ε (lawOf X) p (a := 4 * b) (by positivity))
    (lintegral_exp_sq_sub_condMean_self_le ε (lawOf X) (a := 4 * b) (by positivity) hb'))
  have m3 : Measurable fun w => ENNReal.ofReal (Real.exp (4 * b * ‖condMean ε (lawOf X) p (X w)‖ ^ 2)) :=
    m1.comp hX.measurable
  rw [← hX.lintegral_comp m1, ← hX.lintegral_comp m2, ← lintegral_add_left m3]
  refine lintegral_mono_ae ?_
  filter_upwards [Lp.coeFn_add X (drift ε p X), Lp.coeFn_sub (condMeanLp ε p X) (condMeanLp ε (lawOf X) X),
    coeFn_condMeanLp ε p X, coeFn_condMeanLp ε (lawOf X) X] with w h1 h2 h3 h4
  rw [h1, Pi.add_apply, drift, h2, Pi.sub_apply, h3, h4, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  set u := condMean ε (lawOf X) p (X w)
  set v := X w - condMean ε (lawOf X) (lawOf X) (X w)
  have e : X w + (u - condMean ε (lawOf X) (lawOf X) (X w)) = u + v := by simp only [v]; abel
  rw [e]
  have hn : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  rcases le_total ‖u‖ ‖v‖ with huv | huv
  · have : Real.exp (b * ‖u + v‖ ^ 2) ≤ Real.exp (4 * b * ‖v‖ ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have : ‖u + v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by gcongr; linarith
      nlinarith
    linarith [Real.exp_pos (4 * b * ‖u‖ ^ 2)]
  · have : Real.exp (b * ‖u + v‖ ^ 2) ≤ Real.exp (4 * b * ‖u‖ ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have : ‖u + v‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by gcongr; linarith
      nlinarith
    linarith [Real.exp_pos (4 * b * ‖v‖ ^ 2)]

/-- the labels with a bounded Gaussian moment -/
def expBall (P : Measure Ω) (b : ℝ) (M : ℝ≥0∞) : Set (Lp V 2 P) :=
  {Z | ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖Z w‖ ^ 2)) ∂P ≤ M}

theorem mem_expBall {b : ℝ} {M : ℝ≥0∞} {Z : Lp V 2 P} :
    Z ∈ expBall P b M ↔ ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖Z w‖ ^ 2)) ∂P ≤ M := Iff.rfl

/-- membership depends on the law only -/
theorem mem_expBall_iff_lawOf {b : ℝ} {M : ℝ≥0∞} {Z : Lp V 2 P} :
    Z ∈ expBall P b M ↔ ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂(lawOf Z).meas ≤ M := by
  rw [mem_expBall, ← (measurePreserving_lawOf Z).lintegral_comp (measurable_expSq b)]

theorem convexOn_exp_sq {b : ℝ} (hb : 0 ≤ b) : ConvexOn ℝ univ fun x : V => Real.exp (b * ‖x‖ ^ 2) := by
  have h1 : ConvexOn ℝ univ fun x : V => b * ‖x‖ ^ 2 :=
    ((convexOn_norm (convex_univ (𝕜 := ℝ) (E := V))).pow (fun x _ => norm_nonneg x) 2).smul hb
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  exact (Real.exp_le_exp.2 (h1.2 (mem_univ x) (mem_univ y) hs ht hst)).trans
    (convexOn_exp.2 (mem_univ _) (mem_univ _) hs ht hst)

theorem convex_expBall {b : ℝ} (hb : 0 ≤ b) (M : ℝ≥0∞) : Convex ℝ (expBall P b M : Set (Lp V 2 P)) := by
  intro X hX Y hY s t hs ht hst
  have mX : Measurable fun w => ENNReal.ofReal (Real.exp (b * ‖X w‖ ^ 2)) :=
    (measurable_expSq b).comp (Lp.stronglyMeasurable X).measurable
  have mY : Measurable fun w => ENNReal.ofReal (Real.exp (b * ‖Y w‖ ^ 2)) :=
    (measurable_expSq b).comp (Lp.stronglyMeasurable Y).measurable
  calc ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖(s • X + t • Y : Lp V 2 P) w‖ ^ 2)) ∂P
      ≤ ∫⁻ w, (ENNReal.ofReal s * ENNReal.ofReal (Real.exp (b * ‖X w‖ ^ 2)) +
          ENNReal.ofReal t * ENNReal.ofReal (Real.exp (b * ‖Y w‖ ^ 2))) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [Lp.coeFn_add (s • X) (t • Y), Lp.coeFn_smul s X, Lp.coeFn_smul t Y] with w h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul ht,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((convexOn_exp_sq hb).2 (mem_univ (X w)) (mem_univ (Y w)) hs ht hst)
    _ = ENNReal.ofReal s * ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖X w‖ ^ 2)) ∂P +
          ENNReal.ofReal t * ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖Y w‖ ^ 2)) ∂P := by
        rw [lintegral_add_left (mX.const_mul _), lintegral_const_mul _ mX, lintegral_const_mul _ mY]
    _ ≤ ENNReal.ofReal s * M + ENNReal.ofReal t * M := by gcongr <;> assumption
    _ = M := by rw [← add_mul, ← ENNReal.ofReal_add hs ht, hst, ENNReal.ofReal_one, one_mul]

theorem isClosed_expBall (b : ℝ) (M : ℝ≥0∞) : IsClosed (expBall P b M : Set (Lp V 2 P)) := by
  refine IsSeqClosed.isClosed fun Z X hZ hX => ?_
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hX).exists_seq_tendsto_ae
  have hc : Continuous fun x : V => ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  calc ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖X w‖ ^ 2)) ∂P
      ≤ ∫⁻ w, liminf (fun n => ENNReal.ofReal (Real.exp (b * ‖Z (φ n) w‖ ^ 2))) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hφ] with w hw
        exact (((hc.tendsto _).comp hw).liminf_eq).ge
    _ ≤ liminf (fun n => ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖Z (φ n) w‖ ^ 2)) ∂P) atTop :=
        lintegral_liminf_le fun n => (measurable_expSq b).comp (Lp.stronglyMeasurable _).measurable
    _ ≤ M := liminf_le_of_le (by isBoundedDefault) fun c hc => by
        obtain ⟨n, hn⟩ := hc.exists
        exact hn.trans (hZ (φ n))

theorem zero_mem_expBall (b : ℝ) {M : ℝ≥0∞} (hM : 1 ≤ M) : (0 : Lp V 2 P) ∈ expBall P b M := by
  have : ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖(0 : Lp V 2 P) w‖ ^ 2)) ∂P = 1 := by
    rw [lintegral_congr_ae (g := fun _ => 1)]
    · simp
    · filter_upwards [Lp.coeFn_zero V 2 P] with w hw
      rw [hw]; simp
  exact this.trans_le hM

end SGF
