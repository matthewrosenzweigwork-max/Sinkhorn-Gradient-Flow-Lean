module
public import SinkhornGradientFlow.Independent.GridWeight
public import SinkhornGradientFlow.Independent.BridgeMesh
public import SinkhornGradientFlow.Independent.MeshLimit
public import SinkhornGradientFlow.Determinants.PathDensity

/-! # The density of the ordered positions at the mesh times, and the correlation inequalities for it

Facts for N244 and N245 (manuscript l. 11296–11400). The spatial grid of the source is replaced by the Lebesgue
density of the positions at the interior mesh times; the correlation inequality is the four functions theorem
`SGF.fourFunctions_array` -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l k : ℕ}

/-- the positions of the paths at the interior mesh times -/
def posAt (t : Fin (k + 3) → I) (X Y : Fin l → ℝ) (w : Fin l → C(I, ℝ)) : Fin l → Fin (k + 1) → ℝ :=
  fun i j => pathAt X Y w (t j.succ.castSucc) i

/-- the arrays ordered at every interior time -/
def orderedArrays (l k : ℕ) : Set (Fin l → Fin (k + 1) → ℝ) := {ξ | ∀ j, StrictMono fun i => ξ i j}

/-- the real times of a mesh -/
def realMesh (t : Fin (k + 3) → I) : Fin (k + 3) → ℝ := fun j => t j

open Classical in
/-- the weight of the ordered arrays -/
def meshDens (D : ℝ → ℝ → ℝ) (θ : ℝ) (t : Fin (k + 3) → I) (X Y : Fin l → ℝ) (ξ : Fin l → Fin (k + 1) → ℝ) :
    ℝ≥0∞ := if ξ ∈ orderedArrays l k then ENNReal.ofReal (gridWeight D θ (realMesh t) X Y ξ) else 0

theorem lintegral_pi_prod {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] {n : ℕ}
    {f : Fin n → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ z, ∏ i, f i (z i) ∂(Measure.pi fun _ : Fin n => μ) = ∏ i, ∫⁻ x, f i x ∂μ := by
  induction n with
  | zero => simp [Measure.pi_of_empty]
  | succ n ih =>
    have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have m : Measurable fun z : Fin (n + 1) → α => ∏ i, f i (z i) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    have mt : Measurable fun w : Fin n → α => ∏ i, f i.succ (w i) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [← e.lintegral_comp m, Fin.prod_univ_succ, ← ih fun i => hf i.succ,
      ← lintegral_prod_mul (hf 0).aemeasurable mt.aemeasurable]
    refine lintegral_congr fun p => ?_
    rw [Fin.prod_univ_succ]
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- the product of measures with densities -/
theorem pi_withDensity_pi {m n : ℕ} {ρ : Fin n → (Fin m → ℝ) → ℝ≥0∞} (hρ : ∀ i, Measurable (ρ i))
    [∀ i, IsProbabilityMeasure ((volume : Measure (Fin m → ℝ)).withDensity (ρ i))] :
    (Measure.pi fun i => (volume : Measure (Fin m → ℝ)).withDensity (ρ i)) =
      (volume : Measure (Fin n → Fin m → ℝ)).withDensity fun z => ∏ i, ρ i (z i) := by
  refine Measure.pi_eq fun s hs => ?_
  have hms : MeasurableSet (univ.pi s) := .univ_pi hs
  rw [withDensity_apply _ hms, ← lintegral_indicator hms]
  have e : (univ.pi s).indicator (fun z => ∏ i, ρ i (z i)) = fun z => ∏ i, (s i).indicator (ρ i) (z i) := by
    funext z
    by_cases hz : z ∈ univ.pi s
    · rw [indicator_of_mem hz]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hz i (mem_univ _)) _).symm
    · rw [indicator_of_notMem hz]
      simp only [mem_univ_pi, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [e, volume_pi, lintegral_pi_prod volume fun i => (hρ i).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

section mesh
variable {D : ℝ → ℝ → ℝ} {θ : ℝ} {t : Fin (k + 3) → I} (ht : StrictMono t) (h0 : t 0 = 0)
  (h1 : t (Fin.last _) = 1)

include ht in
theorem strictMono_realMesh : StrictMono (realMesh t) := fun _ _ h => Subtype.coe_lt_coe.2 (ht h)

include ht h0 h1 in
/-- the law of the positions of independent paths at the interior mesh times -/
theorem lintegral_posAt (X Y : Fin l → ℝ) {G : (Fin l → Fin (k + 1) → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w, G (posAt t X Y w) ∂freeLaw l = ∫⁻ ξ, G ξ * ∏ i, ENNReal.ofReal
      ((∏ j : Fin (k + 2), heatKernel (realMesh t j.succ - realMesh t j.castSucc)
        (withEnds (Y i) (X i) (ξ i) j.succ - withEnds (Y i) (X i) (ξ i) j.castSucc)) /
          heatKernel 1 (X i - Y i)) := by
  set ρ : Fin l → (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun i ξ => ENNReal.ofReal
    ((∏ j : Fin (k + 2), heatKernel (realMesh t j.succ - realMesh t j.castSucc)
      (withEnds (Y i) (X i) ξ j.succ - withEnds (Y i) (X i) ξ j.castSucc)) / heatKernel 1 (X i - Y i)) with hρ
  set p : Fin l → C(I, ℝ) → Fin (k + 1) → ℝ := fun i β j =>
    (1 - (t j.succ.castSucc : ℝ)) * Y i + (t j.succ.castSucc : ℝ) * X i + β (t j.succ.castSucc) with hp
  have mp (i : Fin l) : Measurable (p i) := measurable_pi_iff.2 fun j =>
    measurable_const.add (ContinuousMap.measurable_eval _)
  have mW (y x : ℝ) (j : Fin (k + 3)) : Measurable fun ξ : Fin (k + 1) → ℝ => withEnds y x ξ j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact measurable_const
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [withEnds, Fin.cons_succ, Fin.snoc_last] using measurable_const
      · simpa only [withEnds, Fin.cons_succ, Fin.snoc_castSucc] using measurable_pi_apply i
  have mρ (i : Fin l) : Measurable (ρ i) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const (Finset.measurable_prod _ fun j _ => ?_) _)
    have c (v : ℝ) : Continuous (heatKernel v) := by unfold heatKernel; fun_prop
    exact (c _).measurable.comp ((mW _ _ _).sub (mW _ _ _))
  have law (i : Fin l) : standardBrownianBridgeMeasure.map (p i) = volume.withDensity (ρ i) := by
    refine Measure.ext fun s hs => ?_
    have := lintegral_bridge_mesh ht h0 h1 (Y i) (X i) (H := s.indicator 1) (measurable_const.indicator hs)
    rw [Measure.map_apply (mp i) hs, withDensity_apply _ hs, ← lintegral_indicator_one (mp i hs),
      ← lintegral_indicator hs]
    refine this.trans (lintegral_congr fun ξ => ?_)
    by_cases h : ξ ∈ s
    · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  have prob (i : Fin l) : IsProbabilityMeasure ((volume : Measure (Fin (k + 1) → ℝ)).withDensity (ρ i)) := by
    rw [← law i]
    exact ⟨by rw [Measure.map_apply (mp i) .univ, preimage_univ, measure_univ]⟩
  have all : MeasurePreserving (fun (w : Fin l → C(I, ℝ)) i => p i (w i)) (freeLaw l)
      (Measure.pi fun i => (volume : Measure (Fin (k + 1) → ℝ)).withDensity (ρ i)) :=
    measurePreserving_pi _ _ fun i => ⟨mp i, law i⟩
  have e (w : Fin l → C(I, ℝ)) : posAt t X Y w = fun i => p i (w i) := rfl
  simp only [e]
  have mP : Measurable fun z : Fin l → Fin (k + 1) → ℝ => ∏ i, ρ i (z i) :=
    Finset.measurable_prod _ fun i _ => (mρ i).comp (measurable_pi_apply i)
  rw [all.lintegral_comp hG, pi_withDensity_pi mρ, lintegral_withDensity_eq_lintegral_mul _ mP hG]
  exact lintegral_congr fun ξ => mul_comm _ _

theorem measurableSet_orderedArrays : MeasurableSet (orderedArrays l k) := by
  have e : orderedArrays l k = ⋂ j, ⋂ a : Fin l, ⋂ b : Fin l, {ξ | a < b → ξ a j < ξ b j} := by
    ext ξ
    simp only [orderedArrays, mem_ofPred_eq, mem_iInter, StrictMono]
  rw [e]
  refine .iInter fun j => .iInter fun a => .iInter fun b => ?_
  by_cases h : a < b
  · simpa [h] using measurableSet_lt (f := fun ξ : Fin l → Fin (k + 1) → ℝ => ξ a j) (g := fun ξ => ξ b j)
      ((measurable_pi_apply j).comp (measurable_pi_apply a)) ((measurable_pi_apply j).comp (measurable_pi_apply b))
  · simp [h]

theorem measurable_withEnds_succ (y x : ℝ) (j : Fin (k + 2)) :
    Continuous fun ξ : Fin (k + 1) → ℝ => withEnds y x ξ j.succ := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [withEnds, Fin.cons_succ, Fin.snoc_last] using continuous_const
  · simpa only [withEnds, Fin.cons_succ, Fin.snoc_castSucc] using continuous_apply i

theorem measurable_withEnds_castSucc (y x : ℝ) (j : Fin (k + 2)) :
    Continuous fun ξ : Fin (k + 1) → ℝ => withEnds y x ξ j.castSucc := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact continuous_const
  · rw [← Fin.succ_castSucc]
    exact measurable_withEnds_succ y x i.castSucc

variable (hD : ContinuousOn (Function.uncurry D) (Icc 0 1 ×ˢ univ))

include hD in
theorem continuous_pathWeight (y x : ℝ) : Continuous (pathWeight D θ (realMesh t) y x) := by
  refine continuous_finsetProd _ fun j _ => Continuous.mul ?_ (Real.continuous_exp.comp (continuous_const.mul ?_))
  · have c (v : ℝ) : Continuous (heatKernel v) := by unfold heatKernel; fun_prop
    exact (c _).comp ((measurable_withEnds_succ y x j).sub (measurable_withEnds_castSucc y x j))
  · exact hD.comp_continuous (continuous_const.prodMk (measurable_withEnds_succ y x j))
      fun ξ => ⟨(t j.succ).2, mem_univ _⟩

include hD in
theorem measurable_meshDens (X Y : Fin l → ℝ) : Measurable (meshDens D θ t X Y) := by
  refine Measurable.ite measurableSet_orderedArrays ?_ measurable_const
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => ?_)
  exact (continuous_pathWeight hD _ _).measurable.comp (measurable_pi_apply i)

include ht in
theorem meshDens_supermodular (X Y : Fin l → ℝ) (ξ ζ : Fin l → Fin (k + 1) → ℝ) :
    meshDens D θ t X Y ξ * meshDens D θ t X Y ζ ≤ meshDens D θ t X Y (ξ ⊓ ζ) * meshDens D θ t X Y (ξ ⊔ ζ) := by
  by_cases h : ξ ∈ orderedArrays l k ∧ ζ ∈ orderedArrays l k
  swap
  · rcases not_and_or.1 h with h | h <;> simp [meshDens, h]
  obtain ⟨h1, h2⟩ := h
  have i : ξ ⊓ ζ ∈ orderedArrays l k := fun j a b hab => min_lt_min (h1 j hab) (h2 j hab)
  have s : ξ ⊔ ζ ∈ orderedArrays l k := fun j a b hab => max_lt_max (h1 j hab) (h2 j hab)
  have mt := strictMono_realMesh ht
  simp only [meshDens, h1, h2, i, s, ite_true]
  rw [← ENNReal.ofReal_mul (gridWeight_pos D θ mt _ _ _).le, ← ENNReal.ofReal_mul (gridWeight_pos D θ mt _ _ _).le]
  exact ENNReal.ofReal_le_ofReal (gridWeight_supermodular D θ mt X Y ξ ζ)

include ht in
/-- a change of the endpoints multiplies the weight by a constant and an increasing factor -/
theorem meshDens_change (X Y X₂ Y₂ : Fin l → ℝ) : ∃ c > 0, ∀ ξ : Fin l → Fin (k + 1) → ℝ,
    meshDens D θ t X₂ Y₂ ξ = ENNReal.ofReal c *
      (meshDens D θ t X Y ξ * ENNReal.ofReal (endTilt (realMesh t) X Y X₂ Y₂ ξ)) := by
  have mt := strictMono_realMesh ht
  obtain ⟨c, c0, hc⟩ := gridWeight_change D θ mt X Y X₂ Y₂
  refine ⟨c, c0, fun ξ => ?_⟩
  unfold meshDens
  split_ifs
  · rw [hc, ENNReal.ofReal_mul c0.le, ENNReal.ofReal_mul (gridWeight_pos D θ mt _ _ _).le]
  · simp

/-- the total weight -/
def meshZ (D : ℝ → ℝ → ℝ) (θ : ℝ) (t : Fin (k + 3) → I) (X Y : Fin l → ℝ) (f : (Fin l → Fin (k + 1) → ℝ) → ℝ≥0∞) :
    ℝ≥0∞ := ∫⁻ ξ, meshDens D θ t X Y ξ * f ξ

include ht h0 h1 hD in
/-- the integrals over the paths ordered at the mesh times as integrals against the weight -/
theorem lintegral_mesh_ordered {X Y : Fin l → ℝ} (hX : StrictMono X) (hY : StrictMono Y)
    {H : (Fin l → Fin (k + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ w in {w | ∀ j, StrictMono (pathAt X Y w (t j))}, H (posAt t X Y w) * ENNReal.ofReal (Real.exp (θ *
        ∑ j : Fin (k + 2), ((t j.succ : ℝ) - t j.castSucc) * ∑ i, D (t j.succ) (pathAt X Y w (t j.succ) i)))
        ∂freeLaw l =
      ENNReal.ofReal (∏ i, heatKernel 1 (X i - Y i))⁻¹ * meshZ D θ t X Y H := by
  set τ := realMesh t with hτ
  have mt := strictMono_realMesh ht
  set E : (Fin l → Fin (k + 1) → ℝ) → ℝ := fun ξ =>
    Real.exp (θ * ∑ j : Fin (k + 2), (τ j.succ - τ j.castSucc) * ∑ i, D (τ j.succ) (withEnds (Y i) (X i) (ξ i) j.succ))
    with hE
  have mE : Measurable E := by
    refine Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)))
    have c : Continuous fun x => D (τ j.succ) x :=
      hD.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨(t j.succ).2, mem_univ _⟩
    exact (c.comp (measurable_withEnds_succ (Y i) (X i) j)).measurable.comp (measurable_pi_apply i)
  set G : (Fin l → Fin (k + 1) → ℝ) → ℝ≥0∞ := fun ξ =>
    (orderedArrays l k).indicator (fun ξ => H ξ * ENNReal.ofReal (E ξ)) ξ with hG
  have mG : Measurable G := (hH.mul (ENNReal.measurable_ofReal.comp mE)).indicator measurableSet_orderedArrays
  have mOn : MeasurableSet {w : Fin l → C(I, ℝ) | ∀ j, StrictMono (pathAt X Y w (t j))} := by
    have e : {w : Fin l → C(I, ℝ) | ∀ j, StrictMono (pathAt X Y w (t j))} =
        ⋂ j, ⋂ a : Fin l, ⋂ b : Fin l, {w | a < b → pathAt X Y w (t j) a < pathAt X Y w (t j) b} := by
      ext w
      simp only [mem_ofPred_eq, mem_iInter, StrictMono]
    rw [e]
    refine .iInter fun j => .iInter fun a => .iInter fun b => ?_
    by_cases h : a < b
    · have c (i : Fin l) : Continuous fun w : Fin l → C(I, ℝ) => pathAt X Y w (t j) i := by
        unfold pathAt; fun_prop
      simpa [h] using measurableSet_lt (c a).measurable (c b).measurable
    · simp [h]
  have ends : ∀ᵐ w ∂freeLaw l, ∀ i, w i 0 = 0 ∧ w i 1 = 0 := by
    refine ae_all_iff.2 fun i => ?_
    exact (measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) i).quasiMeasurePreserving.ae
      (ae_eval_zero_standardBrownianBridgeMeasure.and ae_eval_one_standardBrownianBridgeMeasure)
  rw [← lintegral_indicator mOn]
  have a : ∫⁻ w, ({w | ∀ j, StrictMono (pathAt X Y w (t j))}.indicator fun w => H (posAt t X Y w) *
      ENNReal.ofReal (Real.exp (θ * ∑ j : Fin (k + 2), ((t j.succ : ℝ) - t j.castSucc) *
        ∑ i, D (t j.succ) (pathAt X Y w (t j.succ) i)))) w ∂freeLaw l = ∫⁻ w, G (posAt t X Y w) ∂freeLaw l := by
    refine lintegral_congr_ae (ends.mono fun w hw => ?_)
    have P (i : Fin l) (j : Fin (k + 3)) : pathAt X Y w (t j) i = withEnds (Y i) (X i) (posAt t X Y w i) j := by
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [h0, withEnds_zero]; simp [pathAt, (hw i).1]
      · refine Fin.lastCases ?_ (fun m => ?_) j
        · rw [show (Fin.last (k + 1)).succ = Fin.last (k + 2) from rfl, h1, withEnds_last]
          simp [pathAt, (hw i).2]
        · rw [Fin.succ_castSucc, show m.succ.castSucc = m.castSucc.succ from (Fin.succ_castSucc m).symm,
            withEnds_succ_castSucc, Fin.succ_castSucc]
          rfl
    have iff : (∀ j, StrictMono (pathAt X Y w (t j))) ↔ posAt t X Y w ∈ orderedArrays l k := by
      constructor
      · exact fun h j => h j.succ.castSucc
      · intro h j
        have e : pathAt X Y w (t j) = fun i => withEnds (Y i) (X i) (posAt t X Y w i) j := funext fun i => P i j
        rw [e]
        refine Fin.cases ?_ (fun j => ?_) j
        · exact hY
        · refine Fin.lastCases ?_ (fun m => ?_) j
          · simp only [show (Fin.last (k + 1)).succ = Fin.last (k + 2) from rfl, withEnds_last]
            exact hX
          · rw [Fin.succ_castSucc]
            simp only [show m.succ.castSucc = m.castSucc.succ from (Fin.succ_castSucc m).symm, withEnds_succ_castSucc]
            exact h m
    by_cases h : posAt t X Y w ∈ orderedArrays l k
    · simp only [hG]
      rw [indicator_of_mem h, indicator_of_mem (show w ∈ {w | ∀ j, StrictMono (pathAt X Y w (t j))} from iff.2 h)]
      congr 3
      simp only [P]
      rfl
    · simp only [hG]
      rw [indicator_of_notMem h,
        indicator_of_notMem (show w ∉ {w | ∀ j, StrictMono (pathAt X Y w (t j))} from fun h' => h (iff.1 h'))]
  have mm : Measurable fun ξ => meshDens D θ t X Y ξ * H ξ := (measurable_meshDens hD X Y).mul hH
  rw [a, lintegral_posAt ht h0 h1 X Y mG, meshZ, ← lintegral_const_mul _ mm]
  refine lintegral_congr fun ξ => ?_
  have hp (i : Fin l) : 0 < heatKernel 1 (X i - Y i) := by
    have : (0 : ℝ) < 2 * Real.pi * 1 := by positivity
    unfold heatKernel
    positivity
  by_cases h : ξ ∈ orderedArrays l k
  swap
  · simp only [hG, meshDens, h, indicator_of_notMem h, ite_false, zero_mul, mul_zero]
  have key : E ξ * ∏ i, ((∏ j : Fin (k + 2), heatKernel (τ j.succ - τ j.castSucc)
        (withEnds (Y i) (X i) (ξ i) j.succ - withEnds (Y i) (X i) (ξ i) j.castSucc)) / heatKernel 1 (X i - Y i)) =
      (∏ i, heatKernel 1 (X i - Y i))⁻¹ * gridWeight D θ τ X Y ξ := by
    have ee : E ξ = ∏ i, ∏ j : Fin (k + 2), Real.exp (θ * (τ j.succ - τ j.castSucc) *
        D (τ j.succ) (withEnds (Y i) (X i) (ξ i) j.succ)) := by
      simp only [hE, ← Real.exp_sum]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [ee, Finset.prod_div_distrib, gridWeight]
    simp only [pathWeight, Finset.prod_mul_distrib]
    ring
  have pos : 0 ≤ ∏ i, heatKernel 1 (X i - Y i) := Finset.prod_nonneg fun i _ => (hp i).le
  have nn (i : Fin l) : 0 ≤ (∏ j : Fin (k + 2), heatKernel (τ j.succ - τ j.castSucc)
      (withEnds (Y i) (X i) (ξ i) j.succ - withEnds (Y i) (X i) (ξ i) j.castSucc)) / heatKernel 1 (X i - Y i) :=
    div_nonneg (Finset.prod_nonneg fun j _ => by
      have : 0 < τ j.succ - τ j.castSucc := sub_pos.2 (mt j.castSucc_lt_succ)
      have : (0 : ℝ) < 2 * Real.pi * (τ j.succ - τ j.castSucc) := by positivity
      unfold heatKernel
      positivity) (hp i).le
  simp only [hG, meshDens, h, indicator_of_mem h, ite_true]
  have k' := congrArg ENNReal.ofReal key
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_prod_of_nonneg fun i _ => nn i,
    ENNReal.ofReal_mul (inv_nonneg.2 pos)] at k'
  rw [mul_assoc, k']
  ring

end mesh

end SGF.BridgeText
