module
public import SinkhornGradientFlow.Independent.BridgeDefs

/-! # The finite-mesh densities of the standard bridge (manuscript, Appendix A, l. 11288–11305 and 11379–11398)

Helper results of rows N242–N246. With an independent standard Gaussian `u` the bridge `β` gives a motion
`β(t) + t u` whose increments over a mesh are independent; the positions of the bridge at the interior times then have
the density `∏ g_{Δ_j} / g_1` -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

/-- the bridge and its independent endpoint together make up the Wiener path -/
theorem bridge_prod_gaussian_eq_map :
    standardBrownianBridgeMeasure.prod (gaussianReal 0 1) =
      wienerMeasure.map fun ω => (standardBrownianBridgePath ω, ω 1) := by
  have hB := isPreBrownianReal_eval_wienerMeasure
  have m1 : Measurable fun ω : C(ℝ≥0, ℝ) => ω 1 := ContinuousMap.measurable_eval 1
  have ind : IndepFun standardBrownianBridgePath (fun ω : C(ℝ≥0, ℝ) => ω 1) wienerMeasure := by
    refine indep_of_indep_of_le_left (hB.indepFun_brownianBridge 1) ?_
    rw [BorelSpace.measurable_eq (α := C(I, ℝ)), ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    refine iSup_le fun t => ?_
    have le : unitInterval.toNNReal t ≤ 1 := by
      rw [← NNReal.coe_le_coe]; exact t.2.2
    set F : C(ℝ≥0, ℝ) → Iic (1 : ℝ≥0) → ℝ := fun ω s => brownianBridge (fun t (ω : C(ℝ≥0, ℝ)) => ω t) 1 s ω with hF
    rw [← BorelSpace.measurable_eq (α := ℝ), MeasurableSpace.comap_comp]
    have m : Measurable[MeasurableSpace.comap F inferInstance] fun ω => F ω ⟨unitInterval.toNNReal t, le⟩ :=
      (measurable_pi_apply (⟨unitInterval.toNNReal t, le⟩ : Iic (1 : ℝ≥0))).comp (comap_measurable F)
    have e : (fun f : C(I, ℝ) => f t) ∘ standardBrownianBridgePath = fun ω => F ω ⟨unitInterval.toNNReal t, le⟩ :=
      funext fun ω => standardBrownianBridgePath_apply ω t
    rw [e]
    exact m.comap_le
  rw [(indepFun_iff_map_prod_eq_prod_map_map measurable_standardBrownianBridgePath.aemeasurable m1.aemeasurable).1 ind,
    hasLaw_standardBrownianBridgePath.map_eq, (hB.hasLaw_eval 1).map_eq]

/-- the increments over a mesh of the motion `β(t) + t u` are independent Gaussian variables -/
theorem increments_law {m : ℕ} {t : Fin (m + 1) → I} (ht : Monotone t) :
    (standardBrownianBridgeMeasure.prod (gaussianReal 0 1)).map (fun p (k : Fin m) =>
        (p.1 (t k.succ) + (t k.succ : ℝ) * p.2) - (p.1 (t k.castSucc) + (t k.castSucc : ℝ) * p.2)) =
      Measure.pi fun k => gaussianReal 0 (Real.toNNReal ((t k.succ : ℝ) - t k.castSucc)) := by
  have hB := isPreBrownianReal_eval_wienerMeasure
  have mP : Measurable fun ω : C(ℝ≥0, ℝ) => (standardBrownianBridgePath ω, ω 1) :=
    measurable_standardBrownianBridgePath.prodMk (ContinuousMap.measurable_eval 1)
  have mG : Measurable fun (p : C(I, ℝ) × ℝ) (k : Fin m) =>
      (p.1 (t k.succ) + (t k.succ : ℝ) * p.2) - (p.1 (t k.castSucc) + (t k.castSucc : ℝ) * p.2) := by
    refine measurable_pi_iff.2 fun k => ?_
    have e (s : I) : Measurable fun p : C(I, ℝ) × ℝ => p.1 s := (ContinuousMap.measurable_eval s).comp measurable_fst
    exact ((e _).add (measurable_snd.const_mul _)).sub ((e _).add (measurable_snd.const_mul _))
  have key (ω : C(ℝ≥0, ℝ)) (s : I) : standardBrownianBridgePath ω s + (s : ℝ) * ω 1 = ω (unitInterval.toNNReal s) := by
    rw [standardBrownianBridgePath_apply, brownianBridge_apply]
    simp
  rw [bridge_prod_gaussian_eq_map, Measure.map_map mG mP]
  have mono : Monotone fun k => unitInterval.toNNReal (t k) := fun a b h => by
    rw [← NNReal.coe_le_coe]; exact ht h
  have ind := hB.hasIndepIncrements m _ mono
  have mD (k : Fin m) : AEMeasurable (fun ω : C(ℝ≥0, ℝ) => ω (unitInterval.toNNReal (t k.succ)) - ω (unitInterval.toNNReal (t k.castSucc)))
      wienerMeasure := ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).aemeasurable
  rw [show (fun (p : C(I, ℝ) × ℝ) (k : Fin m) =>
        (p.1 (t k.succ) + (t k.succ : ℝ) * p.2) - (p.1 (t k.castSucc) + (t k.castSucc : ℝ) * p.2)) ∘
      (fun ω : C(ℝ≥0, ℝ) => (standardBrownianBridgePath ω, ω 1)) =
      fun ω k => ω (unitInterval.toNNReal (t k.succ)) - ω (unitInterval.toNNReal (t k.castSucc)) from
    funext fun ω => funext fun k => by simp only [Function.comp, key],
    (iIndepFun_iff_map_fun_eq_pi_map mD).1 ind]
  congr 1
  funext k
  refine ((hB.hasLaw_sub (unitInterval.toNNReal (t k.succ)) (unitInterval.toNNReal (t k.castSucc))).map_eq).trans ?_
  congr 1
  have le : (t k.castSucc : ℝ) ≤ t k.succ := ht (Fin.castSucc_le_succ k)
  apply NNReal.coe_injective
  rw [coe_nnDist, Real.dist_eq, Real.coe_toNNReal _ (sub_nonneg.2 le)]
  exact abs_of_nonneg (sub_nonneg.2 le)

/-- a telescoping sum over `Fin` -/
theorem fin_telescope {n : ℕ} (g : Fin (n + 1) → ℝ) : ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
  have a := Fin.sum_univ_succ g
  have b := Fin.sum_univ_castSucc g
  rw [Finset.sum_sub_distrib]
  linarith

theorem fin_telescope_le {n : ℕ} (g : Fin (n + 1) → ℝ) (j : Fin n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) ≤ j), (g i.succ - g i.castSucc) = g j.succ - g 0 := by
  set G : ℕ → ℝ := fun m => if h : m < n + 1 then g ⟨m, h⟩ else 0 with hG
  have e (i : Fin n) : g i.succ - g i.castSucc = G ((i : ℕ) + 1) - G i := by
    have h1 : (i : ℕ) + 1 < n + 1 := Nat.succ_lt_succ i.2
    have h2 : (i : ℕ) < n + 1 := i.2.trans n.lt_succ_self
    simp only [hG, dite_eq_left h1, dite_eq_left h2]
    rfl
  have f : (Finset.range n).filter (fun m => m ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext m
    have := j.2
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_filter]
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range fun m => if m ≤ (j : ℕ) then G (m + 1) - G m else 0, ← Finset.sum_filter, f,
    Finset.sum_range_sub]
  have h0 : G 0 = g 0 := by simp only [hG, dite_eq_left n.succ_pos]; rfl
  have h2 : (j : ℕ) < n + 1 := j.2.trans n.lt_succ_self
  have h3 : G j = g j.castSucc := by simp only [hG, dite_eq_left h2]; rfl
  have := e j
  rw [h3] at this
  rw [h0]
  linarith

/-- the integral over `ℝⁿ` of a product of functions of the coordinates -/
theorem lintegral_fin_prod {n : ℕ} {f : Fin n → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ z : Fin n → ℝ, ∏ i, f i (z i) = ∏ i, ∫⁻ x, f i x := by
  induction n with
  | zero => simp [volume_pi]
  | succ n ih =>
    have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have m : Measurable fun z : Fin (n + 1) → ℝ => ∏ i, f i (z i) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    have mt : Measurable fun w : Fin n → ℝ => ∏ i, f i.succ (w i) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [← e.lintegral_comp m, Fin.prod_univ_succ, ← ih (f := fun i => f i.succ) fun i => hf i.succ,
      ← lintegral_prod_mul (hf 0).aemeasurable mt.aemeasurable]
    refine lintegral_congr fun p => ?_
    simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

/-- a product of one-dimensional laws with densities has the product density -/
theorem pi_withDensity_volume {m : ℕ} (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {ρ : Fin m → ℝ → ℝ≥0∞}
    (hρ : ∀ i, Measurable (ρ i)) (h : ∀ i, μ i = volume.withDensity (ρ i)) :
    Measure.pi μ = volume.withDensity fun z => ∏ i, ρ i (z i) := by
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
  rw [e]
  have value (i : Fin m) : μ i (s i) = ∫⁻ x, (s i).indicator (ρ i) x := by
    rw [lintegral_indicator (hs i), h i, withDensity_apply _ (hs i)]
  simp only [value]
  exact lintegral_fin_prod fun i => (hρ i).indicator (hs i)

/-- the shear and the successive differences preserve the volume -/
theorem measurePreserving_increments {k : ℕ} {t : Fin (k + 3) → ℝ} (h0 : t 0 = 0) (h1 : t (Fin.last _) = 1) :
    MeasurePreserving (fun (p : (Fin (k + 1) → ℝ) × ℝ) (i : Fin (k + 2)) =>
      withEnds 0 0 p.1 i.succ - withEnds 0 0 p.1 i.castSucc + (t i.succ - t i.castSucc) * p.2)
      (volume.prod volume) volume := by
  set M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
    .of fun i j => (if j = i then 1 else 0) - (if (j : ℕ) + 1 = i then 1 else 0) with hM
  have dM : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M (fun i j (hij : i < j) => by
      have h1 : j ≠ i := hij.ne'
      have h2 : (j : ℕ) + 1 ≠ i := by have : (i : ℕ) < j := hij; omega
      simp [hM, h1, h2])]
    exact Finset.prod_eq_one fun i _ => by simp [hM]
  have mD : MeasurePreserving (Matrix.mulVecLin M) volume volume := by
    refine ⟨(Matrix.mulVecLin M).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [dM]; exact one_ne_zero), dM]
    simp
  have mE := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))).symm
  have mS : MeasurePreserving (fun p : ℝ × (Fin (k + 1) → ℝ) =>
      (p.1, p.2 + fun j : Fin (k + 1) => t j.succ.castSucc * p.1)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun u ξ => ξ + fun j : Fin (k + 1) => t j.succ.castSucc * u)
      (by
        refine measurable_snd.add ?_
        exact measurable_pi_iff.2 fun j => measurable_fst.const_mul _)
      (.of_forall fun u => (measurePreserving_add_right volume _).map_eq)
  have mw : MeasurePreserving (Prod.swap : (Fin (k + 1) → ℝ) × ℝ → ℝ × (Fin (k + 1) → ℝ))
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  have all := mD.comp (mE.comp (mS.comp mw))
  convert all using 1
  funext p i
  obtain ⟨ξ, u⟩ := p
  set s : Fin (k + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) (ξ + fun j : Fin (k + 1) => t j.succ.castSucc * u) u with hs
  have es : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))).symm
      (u, ξ + fun j : Fin (k + 1) => t j.succ.castSucc * u) = s := by
    rw [hs]
    exact Fin.insertNth_last' _ _
  simp only [Function.comp, Prod.swap_prod_mk]
  rw [es]
  set s' : Fin (k + 3) → ℝ := Fin.cons 0 s with hs'
  have full (j : Fin (k + 3)) : s' j = withEnds 0 0 ξ j + t j * u := by
    induction j using Fin.cases with
    | zero => simp [hs', withEnds, h0]
    | succ j =>
      rw [hs', Fin.cons_succ, withEnds, Fin.cons_succ]
      induction j using Fin.lastCases with
      | last => rw [hs, Fin.snoc_last, Fin.snoc_last, Fin.succ_last, h1]; ring
      | cast j => rw [hs, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc]; rfl
  have mv : Matrix.mulVecLin M s i = s' i.succ - s' i.castSucc := by
    rw [Matrix.mulVecLin_apply]
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    induction i using Fin.cases with
    | zero => simp [hs']
    | succ i =>
      rw [← Fin.succ_castSucc, hs', Fin.cons_succ, Finset.sum_eq_single i.castSucc]
      · simp
      · intro j _ hj
        refine ite_eq_right fun e => hj (Fin.ext ?_)
        simpa using e
      · simp
  rw [mv, full, full]
  ring

/-- the positions of the bridge at the interior times of a mesh, from zero to zero -/
theorem lintegral_bridge_mesh_zero {k : ℕ} {t : Fin (k + 3) → I} (ht : StrictMono t) (h0 : t 0 = 0)
    (h1 : t (Fin.last _) = 1) {H : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ β, H (fun j => β (t j.succ.castSucc)) ∂standardBrownianBridgeMeasure =
      ∫⁻ ξ, H ξ * ENNReal.ofReal ((∏ i : Fin (k + 2), heatKernel ((t i.succ : ℝ) - t i.castSucc)
        (withEnds 0 0 ξ i.succ - withEnds 0 0 ξ i.castSucc)) / heatKernel 1 0) := by
  set τ : Fin (k + 3) → ℝ := fun j => (t j : ℝ) with hτ
  have τ0 : τ 0 = 0 := by simp [hτ, h0]
  have τ1 : τ (Fin.last _) = 1 := by simp [hτ, h1]
  set Δ : Fin (k + 2) → ℝ := fun i => τ i.succ - τ i.castSucc with hΔ
  have Δ0 (i : Fin (k + 2)) : 0 < Δ i := sub_pos.2 (ht i.castSucc_lt_succ)
  have sΔ : ∑ i, Δ i = 1 := by
    rw [hΔ, fin_telescope τ, τ1, τ0, sub_zero]
  set T : (Fin (k + 1) → ℝ) × ℝ → Fin (k + 2) → ℝ := fun p i =>
    withEnds 0 0 p.1 i.succ - withEnds 0 0 p.1 i.castSucc + Δ i * p.2 with hT
  have mT : MeasurePreserving T (volume.prod volume) volume := measurePreserving_increments τ0 τ1
  -- the inverse on positions
  set G : (Fin (k + 2) → ℝ) → ℝ≥0∞ := fun z =>
    H fun j => (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) => (i : ℕ) ≤ j), z i) - τ j.succ.castSucc * ∑ i, z i with hG
  have mG : Measurable G := by
    refine hH.comp (measurable_pi_iff.2 fun j => ?_)
    exact (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).sub
      ((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).const_mul _)
  have ends (ξ : Fin (k + 1) → ℝ) : withEnds 0 0 ξ 0 = 0 ∧ withEnds 0 0 ξ (Fin.last _) = 0 ∧
      ∀ j : Fin (k + 1), withEnds 0 0 ξ j.succ.castSucc = ξ j := by
    refine ⟨rfl, ?_, fun j => ?_⟩
    · rw [withEnds, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
    · rw [withEnds, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
  have tot (ξ : Fin (k + 1) → ℝ) (u : ℝ) : ∑ i, T (ξ, u) i = u := by
    simp only [hT]
    rw [Finset.sum_add_distrib, fin_telescope (withEnds 0 0 ξ), ← Finset.sum_mul, sΔ,
      (ends ξ).1, (ends ξ).2.1]
    ring
  have inv (ξ : Fin (k + 1) → ℝ) (u : ℝ) : G (T (ξ, u)) = H ξ := by
    simp only [hG]
    congr 1
    funext j
    rw [tot]
    have part : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) => (i : ℕ) ≤ j), T (ξ, u) i =
        withEnds 0 0 ξ j.succ.castSucc + τ j.succ.castSucc * u := by
      have s1 := fin_telescope_le (fun m => withEnds 0 0 ξ m + τ m * u) j.castSucc
      rw [Fin.succ_castSucc, (ends ξ).1, τ0, zero_mul, add_zero, sub_zero, Fin.val_castSucc] at s1
      rw [← s1]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hT, hΔ]; ring
    rw [part, (ends ξ).2.2]
    ring
  -- the law of the increments
  have law := increments_law (m := k + 2) ht.monotone
  have pdf (i : Fin (k + 2)) : gaussianReal 0 (Real.toNNReal (Δ i)) =
      volume.withDensity fun x => ENNReal.ofReal (heatKernel (Δ i) x) := by
    rw [gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.2 (Δ0 i)).ne']
    congr 1
    funext x
    rw [gaussianPDF, gaussianPDFReal, heatKernel, Real.coe_toNNReal _ (Δ0 i).le, sub_zero]
  have mk (v : ℝ) : Measurable fun x => ENNReal.ofReal (heatKernel v x) := by
    unfold heatKernel; fun_prop
  have pil := pi_withDensity_volume (fun i => gaussianReal 0 (Real.toNNReal (Δ i))) (fun i => mk (Δ i)) pdf
  have mρ : Measurable fun z : Fin (k + 2) → ℝ => ∏ i, ENNReal.ofReal (heatKernel (Δ i) (z i)) :=
    Finset.measurable_prod _ fun i _ => (mk (Δ i)).comp (measurable_pi_apply i)
  have left : ∫⁻ β, H (fun j => β (t j.succ.castSucc)) ∂standardBrownianBridgeMeasure =
      ∫⁻ z, G z * ∏ i, ENNReal.ofReal (heatKernel (Δ i) (z i)) := by
    have mZ : Measurable fun (p : C(I, ℝ) × ℝ) (i : Fin (k + 2)) =>
        (p.1 (t i.succ) + (t i.succ : ℝ) * p.2) - (p.1 (t i.castSucc) + (t i.castSucc : ℝ) * p.2) := by
      refine measurable_pi_iff.2 fun i => ?_
      have e (s : I) : Measurable fun p : C(I, ℝ) × ℝ => p.1 s := (ContinuousMap.measurable_eval s).comp measurable_fst
      exact ((e _).add (measurable_snd.const_mul _)).sub ((e _).add (measurable_snd.const_mul _))
    have a : ∫⁻ z, G z * ∏ i, ENNReal.ofReal (heatKernel (Δ i) (z i)) =
        ∫⁻ z, G z ∂Measure.pi fun i => gaussianReal 0 (Real.toNNReal (Δ i)) := by
      rw [pil, lintegral_withDensity_eq_lintegral_mul _ mρ mG]
      exact lintegral_congr fun z => mul_comm _ _
    have mHβ : Measurable fun β : C(I, ℝ) => H (fun j => β (t j.succ.castSucc)) :=
      hH.comp (measurable_pi_iff.2 fun j => ContinuousMap.measurable_eval _)
    rw [a, ← show _ = Measure.pi fun i => gaussianReal 0 (Real.toNNReal (Δ i)) from law, lintegral_map mG mZ,
      lintegral_prod (fun p : C(I, ℝ) × ℝ => G fun i =>
        (p.1 (t i.succ) + (t i.succ : ℝ) * p.2) - (p.1 (t i.castSucc) + (t i.castSucc : ℝ) * p.2))
        (mG.comp mZ).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_eval_zero_standardBrownianBridgeMeasure, ae_eval_one_standardBrownianBridgeMeasure] with β b0 b1
    have e (u : ℝ) : (fun i : Fin (k + 2) =>
        (β (t i.succ) + (t i.succ : ℝ) * u) - (β (t i.castSucc) + (t i.castSucc : ℝ) * u)) =
        T (fun j => β (t j.succ.castSucc), u) := by
      have full (j : Fin (k + 3)) : withEnds 0 0 (fun j => β (t j.succ.castSucc)) j = β (t j) := by
        induction j using Fin.cases with
        | zero => rw [(ends _).1, h0, b0]
        | succ j =>
          induction j using Fin.lastCases with
          | last => rw [Fin.succ_last, (ends _).2.1, h1, b1]
          | cast j => rw [Fin.succ_castSucc, (ends _).2.2]
      funext i
      simp only [hT, hΔ, hτ, full]
      ring
    simp only [e, inv]
    rw [lintegral_const, measure_univ, mul_one]
  -- the change of variables
  have g10 : 0 < heatKernel 1 0 := by unfold heatKernel; positivity
  have factor (ξ : Fin (k + 1) → ℝ) (u : ℝ) : ∏ i, ENNReal.ofReal (heatKernel (Δ i) (T (ξ, u) i)) =
      ENNReal.ofReal ((∏ i, heatKernel (Δ i) (withEnds 0 0 ξ i.succ - withEnds 0 0 ξ i.castSucc)) / heatKernel 1 0) *
        ENNReal.ofReal (heatKernel 1 u) := by
    have k0 (v x : ℝ) : 0 ≤ heatKernel v x := by unfold heatKernel; positivity
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => k0 _ _, ← ENNReal.ofReal_mul
      (div_nonneg (Finset.prod_nonneg fun i _ => k0 _ _) g10.le)]
    congr 1
    set a : Fin (k + 2) → ℝ := fun i => withEnds 0 0 ξ i.succ - withEnds 0 0 ξ i.castSucc with ha
    have sa : ∑ i, a i = 0 := by
      rw [ha, fin_telescope (withEnds 0 0 ξ), (ends ξ).1, (ends ξ).2.1, sub_zero]
    have one (i : Fin (k + 2)) : heatKernel (Δ i) (T (ξ, u) i) =
        heatKernel (Δ i) (a i) * Real.exp (-u * a i - u ^ 2 / 2 * Δ i) := by
      have e : T (ξ, u) i = a i + Δ i * u := rfl
      have := (Δ0 i).ne'
      rw [e, heatKernel, heatKernel, mul_assoc (√(2 * Real.pi * Δ i))⁻¹, ← Real.exp_add]
      congr 2
      field_simp
      ring
    have ex : ∑ i, (-u * a i - u ^ 2 / 2 * Δ i) = -u ^ 2 / 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sa, sΔ]; ring
    rw [Finset.prod_congr rfl fun i _ => one i, Finset.prod_mul_distrib, ← Real.exp_sum, ex]
    have e2 : heatKernel 1 u = heatKernel 1 0 * Real.exp (-u ^ 2 / 2) := by
      simp only [heatKernel]
      rw [mul_one, mul_one, show -(0 : ℝ) ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
    rw [e2, ← mul_assoc, div_mul_cancel₀ _ g10.ne']
  have gint : ∫⁻ u, ENNReal.ofReal (heatKernel 1 u) = 1 := by
    have := lintegral_gaussianPDF_eq_one 0 (v := 1) one_ne_zero
    rw [← this]
    refine lintegral_congr fun x => ?_
    rw [gaussianPDF, gaussianPDFReal, heatKernel, sub_zero, NNReal.coe_one]
  have mFun : Measurable fun z : Fin (k + 2) → ℝ => G z * ∏ i, ENNReal.ofReal (heatKernel (Δ i) (z i)) := mG.mul mρ
  rw [left, ← mT.lintegral_comp mFun, lintegral_prod (fun p : (Fin (k + 1) → ℝ) × ℝ =>
    G (T p) * ∏ i, ENNReal.ofReal (heatKernel (Δ i) (T p i))) (mFun.comp mT.measurable).aemeasurable]
  refine lintegral_congr fun ξ => ?_
  simp only [inv, factor]
  rw [lintegral_const_mul _ (by exact (mk 1).const_mul _), lintegral_const_mul _ (mk 1), gint, mul_one]

/-- **The positions of the bridge from `y` to `x` at the interior times of a mesh** have the density
`∏ g_{Δ_j}(ξ_j - ξ_{j-1}) / g_1(x - y)` -/
theorem lintegral_bridge_mesh {k : ℕ} {t : Fin (k + 3) → I} (ht : StrictMono t) (h0 : t 0 = 0)
    (h1 : t (Fin.last _) = 1) (y x : ℝ) {H : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ β, H (fun j => (1 - (t j.succ.castSucc : ℝ)) * y + (t j.succ.castSucc : ℝ) * x + β (t j.succ.castSucc))
        ∂standardBrownianBridgeMeasure =
      ∫⁻ ξ, H ξ * ENNReal.ofReal ((∏ i : Fin (k + 2), heatKernel ((t i.succ : ℝ) - t i.castSucc)
        (withEnds y x ξ i.succ - withEnds y x ξ i.castSucc)) / heatKernel 1 (x - y)) := by
  set line : Fin (k + 1) → ℝ := fun j => (1 - (t j.succ.castSucc : ℝ)) * y + (t j.succ.castSucc : ℝ) * x with hl
  have mH : Measurable fun ξ => H (line + ξ) := hH.comp (measurable_const.add measurable_id)
  have z := lintegral_bridge_mesh_zero ht h0 h1 mH
  refine z.trans ?_
  set Δ : Fin (k + 2) → ℝ := fun i => (t i.succ : ℝ) - t i.castSucc with hΔ
  have Δ0 (i : Fin (k + 2)) : 0 < Δ i := sub_pos.2 (ht i.castSucc_lt_succ)
  have sΔ : ∑ i, Δ i = 1 := by
    rw [hΔ, fin_telescope (fun j => (t j : ℝ))]
    simp [h0, h1]
  have full (η : Fin (k + 1) → ℝ) (j : Fin (k + 3)) :
      withEnds 0 0 (η - line) j = withEnds y x η j - ((1 - (t j : ℝ)) * y + (t j : ℝ) * x) := by
    induction j using Fin.cases with
    | zero => simp [withEnds, h0]
    | succ j =>
      simp only [withEnds, Fin.cons_succ]
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last, Fin.snoc_last, Fin.succ_last, h1]; simp
      | cast j => rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Pi.sub_apply, hl]
  have g10 : 0 < heatKernel 1 0 := by unfold heatKernel; positivity
  have g1 : 0 < heatKernel 1 (x - y) := by unfold heatKernel; positivity
  have dens (η : Fin (k + 1) → ℝ) : (∏ i : Fin (k + 2), heatKernel (Δ i)
        (withEnds 0 0 (η - line) i.succ - withEnds 0 0 (η - line) i.castSucc)) / heatKernel 1 0 =
      (∏ i : Fin (k + 2), heatKernel (Δ i) (withEnds y x η i.succ - withEnds y x η i.castSucc)) /
        heatKernel 1 (x - y) := by
    set b : Fin (k + 2) → ℝ := fun i => withEnds y x η i.succ - withEnds y x η i.castSucc with hb
    set c := x - y with hc
    have sb : ∑ i, b i = c := by
      rw [hb, fin_telescope (withEnds y x η), withEnds, ← Fin.succ_last, Fin.cons_succ,
        Fin.snoc_last, Fin.cons_zero]
    have diff (i : Fin (k + 2)) : withEnds 0 0 (η - line) i.succ - withEnds 0 0 (η - line) i.castSucc =
        b i - Δ i * c := by
      rw [full, full, hb, hΔ, hc]; ring
    have one (i : Fin (k + 2)) : heatKernel (Δ i) (b i - Δ i * c) =
        heatKernel (Δ i) (b i) * Real.exp (c * b i - c ^ 2 / 2 * Δ i) := by
      have := (Δ0 i).ne'
      rw [heatKernel, heatKernel, mul_assoc (√(2 * Real.pi * Δ i))⁻¹, ← Real.exp_add]
      congr 2
      field_simp
      ring
    have ex : ∑ i, (c * b i - c ^ 2 / 2 * Δ i) = c ^ 2 / 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sb, sΔ]; ring
    have e2 : heatKernel 1 c * Real.exp (c ^ 2 / 2) = heatKernel 1 0 := by
      simp only [heatKernel]
      rw [mul_assoc (√(2 * Real.pi * 1))⁻¹, ← Real.exp_add]
      congr 2; ring
    rw [Finset.prod_congr rfl fun i _ => by rw [diff, one], Finset.prod_mul_distrib, ← Real.exp_sum, ex,
      div_eq_div_iff g10.ne' g1.ne', mul_assoc, mul_comm (Real.exp _), e2]
  set ρ : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun ξ => ENNReal.ofReal ((∏ i : Fin (k + 2), heatKernel (Δ i)
    (withEnds 0 0 ξ i.succ - withEnds 0 0 ξ i.castSucc)) / heatKernel 1 0) with hρ
  change ∫⁻ ξ, H (line + ξ) * ρ ξ = _
  rw [← lintegral_sub_right_eq_self (μ := volume) (fun ξ => H (line + ξ) * ρ ξ) line]
  refine lintegral_congr fun η => ?_
  simp only [hρ, add_sub_cancel, dens]
  rfl

end SGF.BridgeText
