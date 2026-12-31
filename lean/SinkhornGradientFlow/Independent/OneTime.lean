module
public import SinkhornGradientFlow.Independent.BridgeSplit
public import SinkhornGradientFlow.Independent.Endpoint
public import SinkhornGradientFlow.Independent.KarlinMcGregor

/-! # The density at one time of the ordered bridges

N246, `one_time_density` (manuscript l. 11413–11421). Each bridge is put together from its value at the time `τ` and
two independent bridges (`map_glue`); the Karlin–McGregor formula with zero potential is used on each piece -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ}

theorem isBridgePotential_zero : IsBridgePotential 0 fun _ _ => 0 where
  continuousOn := continuousOn_const
  le _ _ _ := le_rfl
  ge_sq _ _ _ := by simp
  ge_inv _ _ _ := by simp
  variation L _ := by
    have z : eVariationOn (fun _ : ℝ => (0 : ℝ)) (Icc (-L) L) = 0 := by
      refine eVariationOn.constant_on (Set.Subsingleton.anti (subsingleton_singleton (a := (0 : ℝ))) ?_)
      rintro _ ⟨_, _, rfl⟩
      rfl
    rw [lintegral_congr fun _ => z, lintegral_zero]
    exact zero_le

theorem heatKernel_one_div {τ : ℝ} (hτ : 0 < τ) (a : ℝ) : heatKernel 1 (a / √τ) = √τ * heatKernel τ a := by
  have s : (0 : ℝ) < √τ := Real.sqrt_pos.2 hτ
  have e : -(a / √τ) ^ 2 / (2 * 1) = -a ^ 2 / (2 * τ) := by
    rw [div_pow, Real.sq_sqrt hτ.le]
    field_simp
  unfold heatKernel
  rw [e, mul_one, Real.sqrt_mul (by positivity) τ]
  field_simp

theorem heatKernel_pos' {τ : ℝ} (hτ : 0 < τ) (a : ℝ) : 0 < heatKernel τ a := by
  have : (0 : ℝ) < 2 * Real.pi * τ := by positivity
  unfold heatKernel
  positivity

theorem heatKernel_neg (τ a : ℝ) : heatKernel τ (-a) = heatKernel τ a := by simp [heatKernel]

/-- the two halves of the transition density -/
theorem heatKernel_split {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (x y z : ℝ) :
    heatKernel τ (z - y) * heatKernel (1 - τ) (x - z) =
      heatKernel 1 (x - y) * heatKernel (τ * (1 - τ)) (z - ((1 - τ) * y + τ * x)) := by
  have h1' : 0 < 1 - τ := sub_pos.2 h1
  have c : (√(2 * Real.pi * τ))⁻¹ * (√(2 * Real.pi * (1 - τ)))⁻¹ =
      (√(2 * Real.pi * 1))⁻¹ * (√(2 * Real.pi * (τ * (1 - τ))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    ring
  have e : Real.exp (-(z - y) ^ 2 / (2 * τ)) * Real.exp (-(x - z) ^ 2 / (2 * (1 - τ))) =
      Real.exp (-(x - y) ^ 2 / (2 * 1)) *
        Real.exp (-(z - ((1 - τ) * y + τ * x)) ^ 2 / (2 * (τ * (1 - τ)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  unfold heatKernel
  rw [mul_mul_mul_comm, c, e, mul_mul_mul_comm]

/-- the probability that the bridges from `V` to `U` stay ordered -/
theorem freeLaw_ordered_eq {U V : Fin l → ℝ} (hU : StrictMono U) (hV : StrictMono V) :
    freeLaw l (ordered U V) =
        ENNReal.ofReal (Matrix.det (.of fun i j => heatKernel 1 (U i - V j)) / ∏ i, heatKernel 1 (U i - V i)) ∧
      0 < Matrix.det (.of fun i j => heatKernel 1 (U i - V j)) := by
  obtain ⟨-, -, h⟩ := karlin_mcgregor isBridgePotential_zero hU hV
  obtain ⟨e, -, d, -⟩ := h 0 (left_mem_Icc.2 zero_le_one)
  have zk : (fun i j => bridgeKernel (scaled 0 fun _ _ => (0 : ℝ)) (U i) (V j)) =
      fun i j => heatKernel 1 (U i - V j) := by
    funext i j
    simp [bridgeKernel, scaled]
  rw [zk] at e
  simp only [zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at e
  have p : 0 < ∏ i, heatKernel 1 (U i - V i) := Finset.prod_pos fun i _ => heatKernel_pos' one_pos _
  have : IsProbabilityMeasure (freeLaw l) := by unfold freeLaw; infer_instance
  refine ⟨?_, d⟩
  rw [e, mul_div_cancel_left₀ _ p.ne', ofReal_measureReal]

theorem freeLaw_ordered_eq_zero {U V : Fin l → ℝ} (h : ¬ (StrictMono U ∧ StrictMono V)) :
    freeLaw l (ordered U V) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  refine ((ae_pathAt_one U V).and (ae_pathAt_zero U V)).mono fun w hw m => h ⟨?_, ?_⟩
  · have e : pathAt U V w 1 = U := funext hw.1
    exact e ▸ m 1
  · have e : pathAt U V w 0 = V := funext hw.2
    exact e ▸ m 0

/-- the same for bridges of duration `τ` -/
theorem freeLaw_ordered_scaled {τ : ℝ} (hτ : 0 < τ) (U V : Fin l → ℝ) (h : StrictMono U ∧ StrictMono V) :
    freeLaw l (ordered (fun i => U i / √τ) (fun i => V i / √τ)) =
        ENNReal.ofReal (Matrix.det (.of fun i j => heatKernel τ (U i - V j)) / ∏ i, heatKernel τ (U i - V i)) ∧
      0 < Matrix.det (.of fun i j => heatKernel τ (U i - V j)) := by
  have s : (0 : ℝ) < √τ := Real.sqrt_pos.2 hτ
  have mono {W : Fin l → ℝ} (hW : StrictMono W) : StrictMono fun i => W i / √τ :=
    fun a b hab => div_lt_div_of_pos_right (hW hab) s
  obtain ⟨e, d⟩ := freeLaw_ordered_eq (mono h.1) (mono h.2)
  have m : (Matrix.of fun i j => heatKernel 1 (U i / √τ - V j / √τ)) =
      √τ • Matrix.of fun i j => heatKernel τ (U i - V j) := by
    ext i j
    simp [← sub_div, heatKernel_one_div hτ]
  have p : ∏ i, heatKernel 1 (U i / √τ - V i / √τ) = √τ ^ l * ∏ i, heatKernel τ (U i - V i) := by
    simp only [← sub_div, heatKernel_one_div hτ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [m, Matrix.det_smul, Fintype.card_fin] at e d
  rw [p, mul_div_mul_left _ _ (pow_ne_zero _ s.ne')] at e
  exact ⟨e, pos_of_mul_pos_right d (pow_nonneg s.le _)⟩

/-- the value of the paths at `τ` as a function of the Gaussian variables -/
def midPos (X Y : Fin l → ℝ) (τ : ℝ) (v : Fin l → ℝ) : Fin l → ℝ := fun i => (1 - τ) * Y i + τ * X i + v i

/-- the event `𝒪` for the glued paths -/
theorem ordered_glue {τ : I} (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) 1) (X Y v : Fin l → ℝ) (β₁ β₂ : Fin l → C(I, ℝ))
    (h₁ : ∀ i, β₁ i 1 = 0) (h₂ : ∀ i, β₂ i 0 = 0) :
    (fun i => glue hτ (v i, β₁ i, β₂ i)) ∈ ordered X Y ↔
      β₁ ∈ ordered (fun i => midPos X Y τ v i / √(τ : ℝ)) (fun i => Y i / √(τ : ℝ)) ∧
        β₂ ∈ ordered (fun i => X i / √(1 - (τ : ℝ))) (fun i => midPos X Y τ v i / √(1 - (τ : ℝ))) := by
  have τ0 := hτ.1
  have τ1 := hτ.2
  have τ1' : 0 < 1 - (τ : ℝ) := sub_pos.2 τ1
  have s1 : (0 : ℝ) < √(τ : ℝ) := Real.sqrt_pos.2 τ0
  have s2 : (0 : ℝ) < √(1 - (τ : ℝ)) := Real.sqrt_pos.2 τ1'
  set w : Fin l → C(I, ℝ) := fun i => glue hτ (v i, β₁ i, β₂ i) with hw
  have p1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right zero_le_one
  have p0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
  have m1 (s : I) : (τ : ℝ) * s ∈ I :=
    ⟨mul_nonneg τ0.le s.2.1, (mul_le_of_le_one_left s.2.1 τ1.le).trans s.2.2⟩
  have m2 (s : I) : (τ : ℝ) + (1 - τ) * s ∈ I :=
    ⟨add_nonneg τ0.le (mul_nonneg τ1'.le s.2.1), by nlinarith [s.2.2]⟩
  have A (s : I) (i : Fin l) : pathAt X Y w ⟨_, m1 s⟩ i =
      √(τ : ℝ) * pathAt (fun i => midPos X Y τ v i / √(τ : ℝ)) (fun i => Y i / √(τ : ℝ)) β₁ s i := by
    have le : (τ : ℝ) * s ≤ τ := mul_le_of_le_one_right τ0.le s.2.2
    have d : (τ : ℝ) * s / τ = s := mul_div_cancel_left₀ _ τ0.ne'
    have pr : projIcc (0 : ℝ) 1 zero_le_one (s : ℝ) = s := projIcc_val zero_le_one s
    simp only [pathAt, hw, glue, ContinuousMap.coe_mk]
    rw [ite_eq_left le, d, pr, p1, h₁]
    simp only [midPos]
    field_simp
    ring
  have B (s : I) (i : Fin l) : pathAt X Y w ⟨_, m2 s⟩ i =
      √(1 - (τ : ℝ)) * pathAt (fun i => X i / √(1 - (τ : ℝ))) (fun i => midPos X Y τ v i / √(1 - (τ : ℝ))) β₂ s i := by
    have key : w i ⟨_, m2 s⟩ = (1 - (s : ℝ)) * v i + √(1 - (τ : ℝ)) * β₂ i s := by
      simp only [hw, glue, ContinuousMap.coe_mk]
      split_ifs with le
      · have z : (s : ℝ) = 0 := by
          refine le_antisymm (le_of_not_gt fun c => ?_) s.2.1
          have := mul_pos τ1' c
          linarith
        have s0 : s = 0 := Subtype.ext z
        have d : ((τ : ℝ) + (1 - τ) * s) / τ = 1 := by rw [z, mul_zero, add_zero, div_self τ0.ne']
        rw [d, p1, s0, h₂]
        simp
      · have d1 : (1 - ((τ : ℝ) + (1 - τ) * s)) / (1 - τ) = 1 - s := by
          rw [div_eq_iff τ1'.ne']
          ring
        have d2 : ((τ : ℝ) + (1 - τ) * s - τ) / (1 - τ) = s := by
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ τ1'.ne']
        have pr : projIcc (0 : ℝ) 1 zero_le_one (s : ℝ) = s := projIcc_val zero_le_one s
        rw [d1, d2, pr, p0, h₂]
        ring
    simp only [pathAt, key, midPos]
    field_simp
    ring
  have mono (c : ℝ) (c0 : 0 < c) (f g : Fin l → ℝ) (e : ∀ i, f i = c * g i) : StrictMono f ↔ StrictMono g := by
    constructor
    · intro h a b hab
      have := h hab
      rw [e, e] at this
      exact lt_of_mul_lt_mul_left this c0.le
    · intro h a b hab
      rw [e, e]
      exact mul_lt_mul_of_pos_left (h hab) c0
  constructor
  · intro h
    exact ⟨fun s => (mono _ s1 _ _ (A s)).1 (h _), fun s => (mono _ s2 _ _ (B s)).1 (h _)⟩
  · rintro ⟨h1, h2⟩ t
    by_cases c : (t : ℝ) ≤ τ
    · have m : (t : ℝ) / τ ∈ I := ⟨div_nonneg t.2.1 τ0.le, (div_le_one τ0).2 c⟩
      have e : t = ⟨_, m1 ⟨_, m⟩⟩ := Subtype.ext (mul_div_cancel₀ _ τ0.ne').symm
      rw [e]
      exact (mono _ s1 _ _ (A _)).2 (h1 _)
    · have m : ((t : ℝ) - τ) / (1 - τ) ∈ I :=
        ⟨div_nonneg (sub_nonneg.2 (le_of_not_ge c)) τ1'.le, (div_le_one τ1').2 (by linarith [t.2.2])⟩
      have e : t = ⟨_, m2 ⟨_, m⟩⟩ := by
        refine Subtype.ext ?_
        change (t : ℝ) = τ + (1 - τ) * (((t : ℝ) - τ) / (1 - τ))
        rw [mul_div_cancel₀ _ τ1'.ne']
        ring
      rw [e]
      exact (mono _ s2 _ _ (B _)).2 (h2 _)

/-- the paths as glued paths -/
theorem measurePreserving_glue {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    MeasurePreserving (fun z : (Fin l → ℝ) × (Fin l → C(I, ℝ)) × (Fin l → C(I, ℝ)) =>
        fun i => glue hτ (z.1 i, z.2.1 i, z.2.2 i))
      ((Measure.pi fun _ : Fin l => gaussianReal 0 (τ * (1 - τ)).toNNReal).prod ((freeLaw l).prod (freeLaw l)))
      (freeLaw l) := by
  set γ := gaussianReal 0 (τ * (1 - τ)).toNNReal with hγ
  set β := standardBrownianBridgeMeasure with hβ
  have a : MeasurePreserving (fun u : Fin l → ℝ × C(I, ℝ) × C(I, ℝ) => fun i => glue hτ (u i))
      (Measure.pi fun _ : Fin l => γ.prod (β.prod β)) (freeLaw l) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_glue hτ, map_glue hτ⟩
  have b := measurePreserving_arrowProdEquivProdArrow ℝ (C(I, ℝ) × C(I, ℝ)) (Fin l) (fun _ => γ) (fun _ => β.prod β)
  have c := measurePreserving_arrowProdEquivProdArrow C(I, ℝ) C(I, ℝ) (Fin l) (fun _ => β) (fun _ => β)
  have d := ((MeasurePreserving.id (Measure.pi fun _ : Fin l => γ)).prod c).comp b
  exact a.comp (d.symm ((MeasurableEquiv.arrowProdEquivProdArrow ℝ (C(I, ℝ) × C(I, ℝ)) (Fin l)).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.arrowProdEquivProdArrow C(I, ℝ) C(I, ℝ) (Fin l)))))

theorem pi_gaussian_eq {v : ℝ} (hv : 0 < v) : (Measure.pi fun _ : Fin l => gaussianReal 0 v.toNNReal) =
    (volume : Measure (Fin l → ℝ)).withDensity fun z => ∏ i, ENNReal.ofReal (heatKernel v (z i)) := by
  have nz : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have e : (fun x => ENNReal.ofReal (heatKernel v x)) = gaussianPDF 0 v.toNNReal := by
    funext x
    simp [gaussianPDF, gaussianPDFReal, heatKernel, Real.coe_toNNReal v hv.le]
  have c : Continuous (heatKernel v) := by unfold heatKernel; fun_prop
  refine Measure.pi_eq fun s hs => ?_
  have hms : MeasurableSet (univ.pi s) := .univ_pi hs
  rw [withDensity_apply _ hms, ← lintegral_indicator hms]
  have ind : (univ.pi s).indicator (fun z : Fin l → ℝ => ∏ i, ENNReal.ofReal (heatKernel v (z i))) =
      fun z => ∏ i, (s i).indicator (fun x => ENNReal.ofReal (heatKernel v x)) (z i) := by
    funext z
    by_cases hz : z ∈ univ.pi s
    · rw [indicator_of_mem hz]
      exact Finset.prod_congr rfl fun i _ =>
        (indicator_of_mem (hz i (mem_univ _)) fun x => ENNReal.ofReal (heatKernel v x)).symm
    · rw [indicator_of_notMem hz]
      simp only [mem_univ_pi, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [ind, volume_pi, lintegral_pi_prod volume fun i => c.measurable.ennreal_ofReal.indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), e, gaussianReal_of_var_ne_zero _ nz, withDensity_apply _ (hs i)]

/-- **l. 11413-11421**: the density at one time of the ordered bridges -/
theorem one_time_density {X Y : Fin l → ℝ} (hX : StrictMono X) (hY : StrictMono Y) {τ : I}
    (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (orderedLaw X Y).map (fun w => pathAt X Y w τ) = (volume.restrict {z | StrictMono z}).withDensity fun z =>
      ENNReal.ofReal (Matrix.det (.of fun i j => heatKernel τ (z i - Y j)) *
        Matrix.det (.of fun i j => heatKernel (1 - τ) (z i - X j)) /
          Matrix.det (.of fun i j => heatKernel 1 (X i - Y j))) := by
  have τ0 := hτ.1
  have τ1 := hτ.2
  have τ1' : 0 < 1 - (τ : ℝ) := sub_pos.2 τ1
  have v0 : 0 < (τ : ℝ) * (1 - τ) := mul_pos τ0 τ1'
  have mS : MeasurableSet {z : Fin l → ℝ | StrictMono z} := by
    have e : {w : Fin l → ℝ | StrictMono w} = ⋂ a : Fin l, ⋂ b : Fin l, {w | a < b → w a < w b} := by
      ext w
      simp only [mem_ofPred_eq, mem_iInter, StrictMono]
    rw [e]
    refine .iInter fun a => .iInter fun b => ?_
    by_cases h : a < b
    · simpa [h] using measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
    · simp [h]
  have mpos : Measurable fun w : Fin l → C(I, ℝ) => pathAt X Y w τ := by
    refine measurable_pi_iff.2 fun i => ?_
    have c : Continuous fun w : Fin l → C(I, ℝ) => pathAt X Y w τ i := by
      unfold pathAt; fun_prop
    exact c.measurable
  refine Measure.ext fun B hB => ?_
  obtain ⟨mO, -, -⟩ := karlin_mcgregor isBridgePotential_zero hX hY
  obtain ⟨eO, dO⟩ := freeLaw_ordered_eq hX hY
  set S : Set (Fin l → C(I, ℝ)) := ordered X Y ∩ (fun w => pathAt X Y w τ) ⁻¹' B with hS
  have mSS : MeasurableSet S := mO.inter (mpos hB)
  -- the measure of the event, by the values at `τ`
  set P₁ : (Fin l → ℝ) → ℝ≥0∞ := fun z =>
    freeLaw l (ordered (fun i => z i / √(τ : ℝ)) (fun i => Y i / √(τ : ℝ))) with hP₁
  set P₂ : (Fin l → ℝ) → ℝ≥0∞ := fun z =>
    freeLaw l (ordered (fun i => X i / √(1 - (τ : ℝ))) (fun i => z i / √(1 - (τ : ℝ)))) with hP₂
  set d₁ : (Fin l → ℝ) → ℝ := fun z => Matrix.det (.of fun i j => heatKernel τ (z i - Y j)) with hd₁
  set d₂ : (Fin l → ℝ) → ℝ := fun z => Matrix.det (.of fun i j => heatKernel (1 - τ) (z i - X j)) with hd₂
  set D : ℝ := Matrix.det (.of fun i j => heatKernel 1 (X i - Y j)) with hD
  set G : ℝ := ∏ i, heatKernel 1 (X i - Y i) with hG
  have G0 : 0 < G := Finset.prod_pos fun i _ => heatKernel_pos' one_pos _
  have mono1 {W : Fin l → ℝ} (s : ℝ) (s0 : 0 < s) (h : StrictMono fun i => W i / s) : StrictMono W := by
    intro a b hab
    exact (div_lt_div_iff_of_pos_right s0).1 (h hab)
  -- the values of the two probabilities
  have val (z : Fin l → ℝ) : (ENNReal.ofReal (∏ i, heatKernel (τ * (1 - τ)) (z i - ((1 - τ) * Y i + τ * X i))) *
      (P₁ z * P₂ z)) = {z : Fin l → ℝ | StrictMono z}.indicator (fun z => ENNReal.ofReal (d₁ z * d₂ z / G)) z := by
    by_cases hz : StrictMono z
    swap
    · rw [indicator_of_notMem (show z ∉ {z : Fin l → ℝ | StrictMono z} from hz)]
      have : P₁ z = 0 := freeLaw_ordered_eq_zero fun h =>
        hz (mono1 _ (Real.sqrt_pos.2 τ0) h.1)
      rw [this, zero_mul, mul_zero]
    rw [indicator_of_mem (show z ∈ {z : Fin l → ℝ | StrictMono z} from hz)]
    obtain ⟨e1, p1⟩ := freeLaw_ordered_scaled τ0 z Y ⟨hz, hY⟩
    obtain ⟨e2, p2⟩ := freeLaw_ordered_scaled τ1' X z ⟨hX, hz⟩
    have t : Matrix.det (.of fun i j => heatKernel (1 - τ) (X i - z j)) = d₂ z := by
      rw [hd₂, ← Matrix.det_transpose]
      congr 1
      ext i j
      change heatKernel (1 - τ) (X j - z i) = heatKernel (1 - τ) (z i - X j)
      rw [← heatKernel_neg, neg_sub]
    rw [t] at e2 p2
    have q1 : 0 < ∏ i, heatKernel τ (z i - Y i) := Finset.prod_pos fun i _ => heatKernel_pos' τ0 _
    have q2 : 0 < ∏ i, heatKernel (1 - τ) (X i - z i) := Finset.prod_pos fun i _ => heatKernel_pos' τ1' _
    have q3 : 0 ≤ ∏ i, heatKernel (τ * (1 - τ)) (z i - ((1 - τ) * Y i + τ * X i)) :=
      Finset.prod_nonneg fun i _ => (heatKernel_pos' v0 _).le
    have split : (∏ i, heatKernel τ (z i - Y i)) * ∏ i, heatKernel (1 - τ) (X i - z i) =
        G * ∏ i, heatKernel (τ * (1 - τ)) (z i - ((1 - τ) * Y i + τ * X i)) := by
      rw [hG, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => heatKernel_split τ0 τ1 _ _ _
    simp only [hP₁, hP₂]
    rw [e1, e2, ← ENNReal.ofReal_mul (div_nonneg p1.le q1.le),
      ← ENNReal.ofReal_mul q3]
    congr 1
    change _ * (d₁ z / _ * (d₂ z / _)) = d₁ z * d₂ z / G
    rw [div_mul_div_comm, split]
    have q4 : 0 < ∏ i, heatKernel (τ * (1 - τ)) (z i - ((1 - τ) * Y i + τ * X i)) :=
      Finset.prod_pos fun i _ => heatKernel_pos' v0 _
    field_simp
  have mP₁ : Measurable P₁ ∧ Measurable P₂ := by
    have cd (s : ℝ) (M : (Fin l → ℝ) → Matrix (Fin l) (Fin l) ℝ) (cM : Continuous M) :
        Continuous fun z => (M z).det := cM.matrix_det
    have ch (s : ℝ) : Continuous (heatKernel s) := by unfold heatKernel; fun_prop
    have key (s : ℝ) (A B : (Fin l → ℝ) → Fin l → ℝ) (cA : Continuous A) (cB : Continuous B) :
        Measurable fun z => ENNReal.ofReal (Matrix.det (.of fun i j => heatKernel s (A z i - B z j)) /
          ∏ i, heatKernel s (A z i - B z i)) := by
      have c1 : Continuous fun z => Matrix.det (.of fun i j => heatKernel s (A z i - B z j)) := by
        refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
        exact (ch s).comp (((continuous_apply i).comp cA).sub ((continuous_apply j).comp cB))
      have c2 : Continuous fun z => ∏ i, heatKernel s (A z i - B z i) :=
        continuous_finsetProd _ fun i _ => (ch s).comp (((continuous_apply i).comp cA).sub ((continuous_apply i).comp cB))
      exact (c1.measurable.div c2.measurable).ennreal_ofReal
    have e1 : P₁ = {z : Fin l → ℝ | StrictMono z}.indicator fun z => ENNReal.ofReal
        (Matrix.det (.of fun i j => heatKernel τ (z i - Y j)) / ∏ i, heatKernel τ (z i - Y i)) := by
      funext z
      by_cases hz : z ∈ {z : Fin l → ℝ | StrictMono z}
      · rw [indicator_of_mem hz]
        exact (freeLaw_ordered_scaled τ0 z Y ⟨hz, hY⟩).1
      · rw [indicator_of_notMem hz]
        exact freeLaw_ordered_eq_zero fun h => hz (mono1 _ (Real.sqrt_pos.2 τ0) h.1)
    have e2 : P₂ = {z : Fin l → ℝ | StrictMono z}.indicator fun z => ENNReal.ofReal
        (Matrix.det (.of fun i j => heatKernel (1 - τ) (X i - z j)) / ∏ i, heatKernel (1 - τ) (X i - z i)) := by
      funext z
      by_cases hz : z ∈ {z : Fin l → ℝ | StrictMono z}
      · rw [indicator_of_mem hz]
        exact (freeLaw_ordered_scaled τ1' X z ⟨hX, hz⟩).1
      · rw [indicator_of_notMem hz]
        exact freeLaw_ordered_eq_zero fun h => hz (mono1 _ (Real.sqrt_pos.2 τ1') h.2)
    exact ⟨e1 ▸ (key _ _ _ continuous_id continuous_const).indicator mS,
      e2 ▸ (key _ _ _ continuous_const continuous_id).indicator mS⟩
  have main : freeLaw l S = ∫⁻ z in B, {z : Fin l → ℝ | StrictMono z}.indicator
      (fun z => ENNReal.ofReal (d₁ z * d₂ z / G)) z := by
    have P := measurePreserving_glue (l := l) hτ
    have h := P.measure_preimage mSS.nullMeasurableSet
    have : IsProbabilityMeasure (freeLaw l) := by unfold freeLaw; infer_instance
    rw [← h, Measure.prod_apply (P.measurable mSS)]
    have inner (v : Fin l → ℝ) : ((freeLaw l).prod (freeLaw l)) (Prod.mk v ⁻¹'
        ((fun z : (Fin l → ℝ) × (Fin l → C(I, ℝ)) × (Fin l → C(I, ℝ)) =>
          fun i => glue hτ (z.1 i, z.2.1 i, z.2.2 i)) ⁻¹' S)) =
        (midPos X Y τ ⁻¹' B).indicator (fun v => P₁ (midPos X Y τ v) * P₂ (midPos X Y τ v)) v := by
      have at_τ (β₁ β₂ : Fin l → C(I, ℝ)) :
          pathAt X Y (fun i => glue hτ (v i, β₁ i, β₂ i)) τ = midPos X Y τ v := by
        funext i
        have d : (τ : ℝ) / τ = 1 := div_self τ0.ne'
        simp only [pathAt, midPos, glue, ContinuousMap.coe_mk]
        rw [ite_eq_left le_rfl, d]
        ring
      have ae : ∀ᵐ q ∂(freeLaw l).prod (freeLaw l), (∀ i, q.1 i 1 = 0) ∧ ∀ i, q.2 i 0 = 0 := by
        have h1 : ∀ᵐ β ∂freeLaw l, ∀ i, β i 1 = 0 := by
          refine ae_all_iff.2 fun i => ?_
          exact (measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) i).quasiMeasurePreserving.ae
            ae_eval_one_standardBrownianBridgeMeasure
        have h0 : ∀ᵐ β ∂freeLaw l, ∀ i, β i 0 = 0 := by
          refine ae_all_iff.2 fun i => ?_
          exact (measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) i).quasiMeasurePreserving.ae
            ae_eval_zero_standardBrownianBridgeMeasure
        exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h0)
      by_cases hv : midPos X Y τ v ∈ B
      · rw [indicator_of_mem (show v ∈ midPos X Y τ ⁻¹' B from hv), hP₁, hP₂]
        dsimp only
        rw [← Measure.prod_prod]
        refine measure_congr (eventuallyEqSet_iff.2 (ae.mono fun q hq => ?_))
        have o := ordered_glue hτ X Y v q.1 q.2 hq.1 hq.2
        constructor
        · exact fun c => o.1 c.1
        · refine fun c => ⟨o.2 c, ?_⟩
          change pathAt X Y _ τ ∈ B
          rw [at_τ]
          exact hv
      · rw [indicator_of_notMem (show v ∉ midPos X Y τ ⁻¹' B from hv)]
        refine measure_mono_null (fun q c => hv ?_) measure_empty
        have m : pathAt X Y (fun i => glue hτ (v i, q.1 i, q.2 i)) τ ∈ B := c.2
        rwa [at_τ] at m
    simp only [inner]
    have mmid : Measurable (midPos X Y τ) := by
      refine measurable_pi_iff.2 fun i => ?_
      exact measurable_const.add (measurable_pi_apply i)
    have mPP : Measurable fun v => P₁ (midPos X Y τ v) * P₂ (midPos X Y τ v) :=
      (mP₁.1.comp mmid).mul (mP₁.2.comp mmid)
    have mden : Measurable fun z : Fin l → ℝ => ∏ i, ENNReal.ofReal (heatKernel (τ * (1 - τ)) (z i)) := by
      have c : Continuous (heatKernel (τ * (1 - τ))) := by unfold heatKernel; fun_prop
      exact Finset.measurable_prod _ fun i _ => c.measurable.ennreal_ofReal.comp (measurable_pi_apply i)
    have mind := mPP.indicator (mmid hB)
    rw [pi_gaussian_eq v0, lintegral_withDensity_eq_lintegral_mul _ mden mind, ← lintegral_indicator hB]
    set m : Fin l → ℝ := fun i => (1 - τ) * Y i + τ * X i with hm
    set F : (Fin l → ℝ) → ℝ≥0∞ := B.indicator
      ({z : Fin l → ℝ | StrictMono z}.indicator fun z => ENNReal.ofReal (d₁ z * d₂ z / G)) with hF
    have shift : ∫⁻ z, F z = ∫⁻ v, F (m + v) := (lintegral_add_left_eq_self F m).symm
    rw [shift]
    refine lintegral_congr fun v => ?_
    have e : m + v = midPos X Y τ v := rfl
    rw [Pi.mul_apply, e, hF]
    by_cases hv : midPos X Y τ v ∈ B
    · rw [indicator_of_mem (show v ∈ midPos X Y τ ⁻¹' B from hv), indicator_of_mem hv, ← val (midPos X Y τ v),
        ENNReal.ofReal_prod_of_nonneg fun i _ => (heatKernel_pos' v0 _).le]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by
        rw [show midPos X Y τ v i - ((1 - τ) * Y i + τ * X i) = v i by simp [midPos]]
    · rw [indicator_of_notMem (show v ∉ midPos X Y τ ⁻¹' B from hv), indicator_of_notMem hv, mul_zero]
  -- normalise
  have md : Measurable fun z => ENNReal.ofReal (d₁ z * d₂ z / G) := by
    have c (s : ℝ) (V : Fin l → ℝ) : Continuous fun z : Fin l → ℝ =>
        Matrix.det (.of fun i j => heatKernel s (z i - V j)) := by
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      unfold heatKernel
      fun_prop
    exact (((c _ _).mul (c _ _)).div_const _).measurable.ennreal_ofReal
  have D0 : 0 < D := dO
  rw [Measure.map_apply mpos hB, orderedLaw, cond_apply mO, withDensity_apply _ hB, Measure.restrict_restrict hB]
  change (freeLaw l (ordered X Y))⁻¹ * freeLaw l S = ∫⁻ z in B ∩ {z | StrictMono z}, ENNReal.ofReal (d₁ z * d₂ z / D)
  rw [eO, main, setLIntegral_indicator mS, inter_comm, ← ENNReal.ofReal_inv_of_pos (div_pos D0 G0),
    ← lintegral_const_mul _ md]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (div_pos D0 G0).le)]
  congr 1
  rw [inv_div]
  field_simp

end SGF.BridgeText
