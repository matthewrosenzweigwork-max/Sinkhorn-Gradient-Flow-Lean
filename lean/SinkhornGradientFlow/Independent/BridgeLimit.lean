module
public import SinkhornGradientFlow.Independent.BridgeDyad
public import SinkhornGradientFlow.Independent.BridgeMesh
public import SinkhornGradientFlow.Independent.MeshExchange

/-! # The cancellation on dyadic meshes and its limit (manuscript, Appendix A, l. 11193–11238)

Helper results of row N242. The route differs from the source: the exchange of two paths is made on finite meshes
(`mesh_exchange`) and no strong Markov property is used. The motion with independent steps is `β(t) + t u`, with `β`
the bridges and `u` independent standard Gaussians; the paths are `pathAt (y + u) y β` -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ}

/-- the law of the motion: independent bridges and independent standard Gaussians -/
def motionLaw (l : ℕ) : Measure ((Fin l → C(I, ℝ)) × (Fin l → ℝ)) :=
  (freeLaw l).prod (Measure.pi fun _ => gaussianReal 0 1)

instance : IsProbabilityMeasure (freeLaw l) := by unfold freeLaw; infer_instance

instance : IsProbabilityMeasure (motionLaw l) := by unfold motionLaw; infer_instance

/-- the steps of the motion on the dyadic mesh -/
def steps (n : ℕ) (ω : (Fin l → C(I, ℝ)) × (Fin l → ℝ)) (i : Fin l) (k : Fin (2 ^ n)) : ℝ :=
  (ω.1 i (dyad n (k + 1)) + (dyad n (k + 1) : ℝ) * ω.2 i) - (ω.1 i (dyad n k) + (dyad n k : ℝ) * ω.2 i)

theorem measurePreserving_steps (n : ℕ) : MeasurePreserving (steps (l := l) n) (motionLaw l)
    (Measure.pi fun _ : Fin l => Measure.pi fun _ : Fin (2 ^ n) => gaussianReal 0 (Real.toNNReal (1 / 2 ^ n))) := by
  set t : Fin (2 ^ n + 1) → I := fun k => dyad n k with ht
  have le (k : Fin (2 ^ n + 1)) : (k : ℕ) ≤ 2 ^ n := Nat.lt_succ_iff.1 k.2
  have mono : Monotone t := fun a b h => by
    change (dyad n a : ℝ) ≤ dyad n b
    rw [coe_dyad (le a), coe_dyad (le b)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  set G : C(I, ℝ) × ℝ → Fin (2 ^ n) → ℝ := fun p k =>
    (p.1 (t k.succ) + (t k.succ : ℝ) * p.2) - (p.1 (t k.castSucc) + (t k.castSucc : ℝ) * p.2) with hG
  have mG : Measurable G := by
    refine measurable_pi_iff.2 fun k => ?_
    have e (s : I) : Measurable fun p : C(I, ℝ) × ℝ => p.1 s := (ContinuousMap.measurable_eval s).comp measurable_fst
    exact ((e _).add (measurable_snd.const_mul _)).sub ((e _).add (measurable_snd.const_mul _))
  have one : MeasurePreserving G (standardBrownianBridgeMeasure.prod (gaussianReal 0 1))
      (Measure.pi fun _ : Fin (2 ^ n) => gaussianReal 0 (Real.toNNReal (1 / 2 ^ n))) := by
    refine ⟨mG, (increments_law mono).trans ?_⟩
    congr 1
    funext k
    congr 2
    have h1 : (k : ℕ) + 1 ≤ 2 ^ n := k.2
    simp only [ht, Fin.val_succ, Fin.val_castSucc]
    rw [coe_dyad h1, coe_dyad (Nat.le_of_succ_le h1)]
    push_cast; ring
  have all := measurePreserving_pi (fun _ : Fin l => standardBrownianBridgeMeasure.prod (gaussianReal 0 1))
    (fun _ : Fin l => Measure.pi fun _ : Fin (2 ^ n) => gaussianReal 0 (Real.toNNReal (1 / 2 ^ n))) fun _ => one
  have re := measurePreserving_arrowProdEquivProdArrow C(I, ℝ) ℝ (Fin l) (fun _ => standardBrownianBridgeMeasure)
    fun _ => gaussianReal 0 1
  exact all.comp (re.symm (MeasurableEquiv.arrowProdEquivProdArrow C(I, ℝ) ℝ (Fin l)))

/-- the bridges start and end at zero, under the law of the motion -/
theorem ae_motion_ends : ∀ᵐ ω ∂motionLaw l, ∀ i, ω.1 i 0 = 0 ∧ ω.1 i 1 = 0 := by
  have a : ∀ᵐ w ∂freeLaw l, ∀ i, w i 0 = 0 ∧ w i 1 = 0 := by
    refine ae_all_iff.2 fun i => ?_
    have mp := measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) i
    exact mp.quasiMeasurePreserving.ae
      (ae_eval_zero_standardBrownianBridgeMeasure.and ae_eval_one_standardBrownianBridgeMeasure)
  exact Measure.quasiMeasurePreserving_fst.ae a

/-- **The cancellation in the limit of the mesh**: for a test function of the endpoints which is odd under every
exchange of two entries, only the paths ordered at all dyadic times contribute -/
theorem integral_motion_ordered {D : ℝ → ℝ → ℝ} (hD : ContinuousOn (Function.uncurry D) (Icc 0 1 ×ˢ univ)) {C : ℝ}
    (hC : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, D τ x ≤ C) {y : Fin l → ℝ} (hy : StrictMono y) {θ : ℝ} (hθ : 0 ≤ θ)
    {Φ : (Fin l → ℝ) → ℝ} (hΦ : Continuous Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (odd : ∀ p q : Fin l, p ≠ q → ∀ x, Φ (x ∘ Equiv.swap p q) = -Φ x) :
    ∫ ω, Φ (y + ω.2) * Real.exp (θ * pathH D (y + ω.2) y ω.1) ∂motionLaw l =
      ∫ ω, (dyadOrdered (y + ω.2) y).indicator (fun w => Φ (y + ω.2) * Real.exp (θ * pathH D (y + ω.2) y w)) ω.1
        ∂motionLaw l := by
  classical
  set g : (Fin l → C(I, ℝ)) × (Fin l → ℝ) → ℝ := fun ω =>
    Φ (y + ω.2) * Real.exp (θ * pathH D (y + ω.2) y ω.1) with hg
  set B := M * Real.exp (θ * (l * C)) with hB
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  -- the functions of the steps
  set H : (n : ℕ) → (Fin l → Fin (2 ^ n) → ℝ) → ℝ := fun n z =>
    ∑ k ∈ Finset.range (2 ^ n), (1 / 2 ^ n) * ∑ i, D (dyad n (k + 1)) (meshPos y z i (k + 1)) with hH
  set f : (n : ℕ) → (Fin l → Fin (2 ^ n) → ℝ) → ℝ := fun n z =>
    Φ (fun i => meshPos y z i (2 ^ n)) * Real.exp (θ * H n z) with hf
  have mpos (n : ℕ) (i : Fin l) (j : ℕ) : Measurable fun z : Fin l → Fin (2 ^ n) → ℝ => meshPos y z i j := by
    refine measurable_const.add (Finset.measurable_sum _ fun k _ => ?_)
    split_ifs
    · exact (measurable_pi_apply k).comp (measurable_pi_apply i)
    · exact measurable_const
  have Dm (t : I) : Continuous fun x => D t x :=
    hD.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨t.2, mem_univ _⟩
  have mf (n : ℕ) : Measurable (f n) := by
    refine (hΦ.measurable.comp (measurable_pi_iff.2 fun i => mpos n i _)).mul (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun k _ => measurable_const.mul
        (Finset.measurable_sum _ fun i _ => (Dm _).measurable.comp (mpos n i _)))))
  have Hle (n : ℕ) (z : Fin l → Fin (2 ^ n) → ℝ) : H n z ≤ l * C := by
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have s (k : ℕ) : (1 / 2 ^ n) * ∑ i, D (dyad n (k + 1)) (meshPos y z i (k + 1)) ≤ (1 / 2 ^ n) * (l * C) := by
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => hC _ (dyad n (k + 1)).2 _).trans_eq ?_)
        (by positivity)
      simp
    refine (Finset.sum_le_sum fun k _ => s k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have fle (n : ℕ) (z : Fin l → Fin (2 ^ n) → ℝ) : |f n z| ≤ B := by
    rw [hf, abs_mul, Real.abs_exp]
    exact mul_le_mul (hM _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Hle n z) hθ)) (Real.exp_pos _).le M0
  set O : (n : ℕ) → Set (Fin l → Fin (2 ^ n) → ℝ) := fun n => {z | MeshOrdered y z} with hO
  have mO (n : ℕ) : MeasurableSet (O n) := by
    have e : O n = ⋂ j, ⋂ (_ : j ≤ 2 ^ n), ⋂ p : Fin l, ⋂ q : Fin l,
        {z | p < q → meshPos y z p j < meshPos y z q j} := by
      ext z
      simp only [hO, mem_ofPred_eq, MeshOrdered, StrictMono, mem_iInter]
    rw [e]
    refine .iInter fun j => .iInter fun _ => .iInter fun p => .iInter fun q => ?_
    by_cases h : p < q
    · simpa [h] using measurableSet_lt (mpos n p j) (mpos n q j)
    · simp [h]
  set ν : (n : ℕ) → Measure (Fin l → Fin (2 ^ n) → ℝ) := fun n =>
    Measure.pi fun _ : Fin l => Measure.pi fun _ : Fin (2 ^ n) => gaussianReal 0 (Real.toNNReal (1 / 2 ^ n)) with hν
  have ex (n : ℕ) := mesh_exchange (N := 2 ^ n) (fun _ => gaussianReal 0 (Real.toNNReal (1 / 2 ^ n))) hy
  choose E mE fix move using ex
  have mS (n : ℕ) : MeasurePreserving (steps (l := l) n) (motionLaw l) (ν n) := measurePreserving_steps n
  have bint (n : ℕ) {F : (Fin l → Fin (2 ^ n) → ℝ) → ℝ} (mF : Measurable F) {K : ℝ} (hF : ∀ z, |F z| ≤ K) :
      Integrable F (ν n) := by
    have : IsProbabilityMeasure (ν n) := by rw [hν]; infer_instance
    exact (integrable_const K).mono' mF.aestronglyMeasurable (.of_forall fun z => hF z)
  -- the cancellation at one mesh
  set e : (n : ℕ) → (Fin l → Fin (2 ^ n) → ℝ) → ℝ := fun n => (O n)ᶜ.indicator fun z => f n z + f n (E n z) with he
  have me (n : ℕ) : Measurable (e n) := ((mf n).add ((mf n).comp (mE n).measurable)).indicator (mO n).compl
  have ele (n : ℕ) (z) : |e n z| ≤ B + B := by
    simp only [he, indicator]
    split_ifs
    · exact (abs_add_le _ _).trans (add_le_add (fle _ _) (fle _ _))
    · rw [abs_zero]; positivity
  have cancel (n : ℕ) : ∫ z, f n z ∂ν n = ∫ z, (O n).indicator (f n) z ∂ν n + (∫ z, e n z ∂ν n) / 2 := by
    have i1 := bint n (mf n) (fle n)
    set h : (Fin l → Fin (2 ^ n) → ℝ) → ℝ := (O n)ᶜ.indicator (f n) with hh
    have mh : Measurable h := (mf n).indicator (mO n).compl
    have hle (z) : |h z| ≤ B := by
      simp only [hh, indicator]
      split_ifs
      · exact fle _ _
      · rw [abs_zero]; positivity
    have sw : ∫ z, h (E n z) ∂ν n = ∫ z, h z ∂ν n := by
      have := integral_map (μ := ν n) (f := h) (mE n).measurable.aemeasurable mh.aestronglyMeasurable
      rw [← this, (mE n).map_eq]
    have pt (z) : h (E n z) = (O n)ᶜ.indicator (fun z => f n (E n z)) z := by
      by_cases hz : MeshOrdered y z
      · have a : z ∈ O n := hz
        rw [hh, fix n z hz, indicator_of_notMem (by simpa using a), indicator_of_notMem (by simpa using a)]
      · have a : z ∉ O n := hz
        have b : E n z ∉ O n := (move n z hz).1
        rw [hh, indicator_of_mem (by simpa using b), indicator_of_mem (by simpa using a)]
    have two : ∫ z, e n z ∂ν n = 2 * ∫ z, h z ∂ν n := by
      have s : e n = fun z => h z + h (E n z) := by
        funext z
        rw [pt]
        simp only [he, hh, indicator]
        split_ifs <;> simp
      have i2 := bint n mh hle
      have i3 : Integrable (fun z => h (E n z)) (ν n) := bint n (mh.comp (mE n).measurable) fun z => hle _
      rw [s, integral_add i2 i3, sw]; ring
    have sp : f n = fun z => (O n).indicator (f n) z + h z := by
      funext z
      exact (indicator_self_add_compl_apply (O n) (f n) z).symm
    conv_lhs => rw [sp]
    rw [integral_add (i1.indicator (mO n)) (bint n mh hle), two]
    ring
  -- along the meshes
  have pos (n : ℕ) (ω : (Fin l → C(I, ℝ)) × (Fin l → ℝ)) (h0 : ∀ i, ω.1 i 0 = 0) (i : Fin l) (j : ℕ) (hj : j ≤ 2 ^ n) :
      meshPos y (steps n ω) i j = pathAt (y + ω.2) y ω.1 (dyad n j) i := by
    set a : ℕ → ℝ := fun k => ω.1 i (dyad n k) + (dyad n k : ℝ) * ω.2 i with ha
    have s : ∑ k : Fin (2 ^ n), (if (k : ℕ) < j then steps n ω i k else 0) = a j - a 0 := by
      change (∑ k : Fin (2 ^ n), if (k : ℕ) < j then a ((k : ℕ) + 1) - a k else 0) = _
      rw [Fin.sum_univ_eq_sum_range (fun k => if k < j then a (k + 1) - a k else 0), ← Finset.sum_filter,
        show (Finset.range (2 ^ n)).filter (· < j) = Finset.range j from by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range]
          omega, Finset.sum_range_sub]
    have a0 : a 0 = 0 := by simp [ha, dyad_zero, h0]
    rw [meshPos, s, a0, sub_zero]
    simp only [ha, pathAt, Pi.add_apply]
    ring
  have lim : ∀ᵐ ω ∂motionLaw l, Tendsto (fun n => f n (steps n ω)) atTop (𝓝 (g ω)) ∧
      Tendsto (fun n => (O n).indicator (f n) (steps n ω)) atTop
        (𝓝 ((dyadOrdered (y + ω.2) y).indicator (fun w => Φ (y + ω.2) * Real.exp (θ * pathH D (y + ω.2) y w)) ω.1)) ∧
      Tendsto (fun n => e n (steps n ω)) atTop (𝓝 0) := by
    filter_upwards [ae_motion_ends (l := l)] with ω hω
    have h0 i := (hω i).1
    have h1 i := (hω i).2
    set x := y + ω.2 with hx
    set W : Fin l → I → ℝ := fun i t => pathAt x y ω.1 t i with hW
    have cW (i : Fin l) : Continuous (W i) :=
      (continuous_pathAt_joint y i).comp (continuous_const.prodMk continuous_id : Continuous fun t : I => ((x, ω.1), t))
    have endW (n : ℕ) : (fun i => meshPos y (steps n ω) i (2 ^ n)) = x := by
      funext i
      rw [pos n ω h0 i _ le_rfl, dyad_last]
      simp [pathAt, h1, hx]
    have Hlim : Tendsto (fun n => H n (steps n ω)) atTop (𝓝 (pathH D x y ω.1)) := by
      have c : Continuous fun t : I => ∑ i, D t (pathAt x y ω.1 t i) :=
        continuous_finsetSum _ fun i _ => continuous_potential_time hD x y ω.1 i
      refine (tendsto_riemann_dyad c).congr fun n => ?_
      refine Finset.sum_congr rfl fun k hk => ?_
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [pos n ω h0 i _ (Finset.mem_range.1 hk)]
    have glim : Tendsto (fun n => f n (steps n ω)) atTop (𝓝 (g ω)) := by
      have a : (fun n => f n (steps n ω)) = fun n => Φ x * Real.exp (θ * H n (steps n ω)) := by
        funext n; simp only [hf, endW]
      rw [a]
      exact (Real.continuous_exp.tendsto _ |>.comp (Hlim.const_mul θ)).const_mul _
    have ordn (n : ℕ) : steps n ω ∈ O n ↔ ∀ j ≤ 2 ^ n, StrictMono (pathAt x y ω.1 (dyad n j)) := by
      refine forall₂_congr fun j hj => ?_
      rw [show (fun i => meshPos y (steps n ω) i j) = pathAt x y ω.1 (dyad n j) from funext fun i => pos n ω h0 i j hj]
    have nest (n m : ℕ) (hnm : n ≤ m) (h : steps m ω ∈ O m) : steps n ω ∈ O n := by
      rw [ordn] at h ⊢
      intro j hj
      have e : dyad n j = dyad m (j * 2 ^ (m - n)) := by
        unfold dyad
        congr 1
        have : (2 : ℝ) ^ m = 2 ^ n * 2 ^ (m - n) := by rw [← pow_add, Nat.add_sub_cancel' hnm]
        rw [this, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_mul_right _ _ (by positivity)]
      rw [e]
      refine h _ ?_
      calc j * 2 ^ (m - n) ≤ 2 ^ n * 2 ^ (m - n) := Nat.mul_le_mul_right _ hj
        _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hnm]
    refine ⟨glim, ?_, ?_⟩
    · by_cases hd : ω.1 ∈ dyadOrdered x y
      · rw [indicator_of_mem hd]
        refine glim.congr fun n => ?_
        rw [indicator_of_mem ((ordn n).2 (hd n))]
      · rw [indicator_of_notMem hd]
        simp only [dyadOrdered, mem_ofPred_eq, not_forall] at hd
        obtain ⟨m, j, hj, hm⟩ := hd
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop m] with n hn
        rw [indicator_of_notMem]
        exact fun h => hm ((ordn m).1 (nest m n hn h) j hj)
    -- the two terms of an exchanged pair cancel
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ i t, |W i t| ≤ R := by
      have (i : Fin l) : ∃ R, ∀ t, |W i t| ≤ R := by
        obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn (cW i).continuousOn
        exact ⟨R, fun t => hR t (mem_univ _)⟩
      choose R hR using this
      refine ⟨∑ i, |R i|, fun i t => (hR i t).trans ((le_abs_self _).trans ?_)⟩
      exact Finset.single_le_sum (f := fun j => |R j|) (fun j _ => abs_nonneg (R j)) (Finset.mem_univ i)
    rw [Metric.tendsto_atTop]
    intro ε ε0
    have h3 : (0 : ℝ) < ε := ε0
    set K : Set (Fin l → ℝ) := univ.pi fun _ => Icc (-(3 * |R|)) (3 * |R|) with hK
    have cK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    set L : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-(3 * |R|)) (3 * |R|) with hL
    have cL : IsCompact L := isCompact_Icc.prod isCompact_Icc
    have uD : UniformContinuousOn (Function.uncurry D) L :=
      cL.uniformContinuousOn_of_continuous (hD.mono (prod_mono le_rfl (subset_univ _)))
    have uΦ : UniformContinuousOn Φ K := cK.uniformContinuousOn_of_continuous hΦ.continuousOn
    set X := Real.exp (θ * (l * C)) with hX
    have X0 : 0 < X := Real.exp_pos _
    set η := ε / (2 * (X + M * X * θ + 1)) with hη
    have η0 : 0 < η := div_pos h3 (by positivity)
    obtain ⟨δ1, δ10, hδ1⟩ := Metric.uniformContinuousOn_iff_le.1 uΦ η η0
    set η' := η / ((l : ℝ) + 1) with hη'
    have η'0 : 0 < η' := div_pos η0 (by positivity)
    obtain ⟨δ2, δ20, hδ2⟩ := Metric.uniformContinuousOn_iff_le.1 uD η' η'0
    have uW : ∀ᶠ n : ℕ in atTop, ∀ i : Fin l, ∀ t s : I, dist t s ≤ 1 / 2 ^ n →
        |W i t - W i s| ≤ min δ1 δ2 / 2 := by
      have (i : Fin l) : ∃ ρ > 0, ∀ t s : I, dist t s ≤ ρ → |W i t - W i s| ≤ min δ1 δ2 / 2 := by
        have u := CompactSpace.uniformContinuous_of_continuous (cW i)
        obtain ⟨ρ, ρ0, hρ⟩ := Metric.uniformContinuous_iff_le.1 u _ (half_pos (lt_min δ10 δ20))
        exact ⟨ρ, ρ0, fun t s h => by rw [← Real.dist_eq]; exact hρ h⟩
      choose ρ ρ0 hρ using this
      refine eventually_all.2 fun i => ?_
      have z : Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa only [one_div_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      filter_upwards [z.eventually_le_const (ρ0 i)] with n hn t s h
      exact hρ i t s (h.trans hn)
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 uW
    refine ⟨n0, fun n hn => ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs]
    set z := steps n ω with hz
    by_cases hO' : z ∈ O n
    · simp only [he]
      rw [indicator_of_notMem (by simpa using hO'), abs_zero]
      exact h3
    simp only [he]
    rw [indicator_of_mem (by simpa using hO')]
    obtain ⟨-, p, q, hpq, J, J1, JN, hle, hlt, hE⟩ := move n z hO'
    set τs := Equiv.swap p q with hτs
    set z' := E n z with hz'
    have pW (i : Fin l) (j : ℕ) (hj : j ≤ 2 ^ n) : meshPos y z i j = W i (dyad n j) := pos n ω h0 i j hj
    -- the gap at the time of the exchange is small
    have near (i : Fin l) : |W i (dyad n J) - W i (dyad n (J - 1))| ≤ min δ1 δ2 / 2 := by
      refine hn0 n hn i _ _ (le_of_eq ?_)
      rw [Subtype.dist_eq, Real.dist_eq, coe_dyad JN, coe_dyad (le_trans (Nat.sub_le _ _) JN), Nat.cast_sub J1,
        Nat.cast_one, ← sub_div, sub_sub_cancel, abs_of_nonneg (by positivity)]
    have JN' : J - 1 ≤ 2 ^ n := le_trans (Nat.sub_le _ _) JN
    have gap : |meshPos y z p J - meshPos y z q J| ≤ min δ1 δ2 := by
      rw [pW p _ JN, pW q _ JN] at hle ⊢
      rw [pW p _ JN', pW q _ JN'] at hlt
      rw [abs_of_nonneg (sub_nonneg.2 hle)]
      have a := (abs_le.1 (near p)).2
      have b := (abs_le.1 (near q)).1
      linarith
    set c : Fin l → ℝ := fun i => meshPos y z i J - meshPos y z (τs i) J with hc
    have cle (i : Fin l) : |c i| ≤ min δ1 δ2 := by
      simp only [hc, hτs]
      rcases eq_or_ne i p with rfl | hp
      · rw [Equiv.swap_apply_left]; exact gap
      rcases eq_or_ne i q with rfl | hq
      · rw [Equiv.swap_apply_right, abs_sub_comm]; exact gap
      · rw [Equiv.swap_apply_of_ne_of_ne hp hq, sub_self, abs_zero]; exact (lt_min δ10 δ20).le
    have moved (i : Fin l) (j : ℕ) (hj : J ≤ j) : meshPos y z' i j = meshPos y z (τs i) j + c i := by
      have key : (∑ k : Fin (2 ^ n), if (k : ℕ) < j then z' i k else 0) =
          (∑ k : Fin (2 ^ n), if (k : ℕ) < j then z (τs i) k else 0) +
            ((∑ k : Fin (2 ^ n), if (k : ℕ) < J then z i k else 0) -
              ∑ k : Fin (2 ^ n), if (k : ℕ) < J then z (τs i) k else 0) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hE i k]
        by_cases a : J ≤ (k : ℕ)
        · have b : ¬(k : ℕ) < J := not_lt.2 a
          simp [a, b]
        · have b : (k : ℕ) < J := not_le.1 a
          have d : (k : ℕ) < j := b.trans_le hj
          simp [a, b, d]
      have yy : y i - y (τs i) = c i - ((∑ k : Fin (2 ^ n), if (k : ℕ) < J then z i k else 0) -
          ∑ k : Fin (2 ^ n), if (k : ℕ) < J then z (τs i) k else 0) := by
        simp only [hc, meshPos]; ring
      simp only [meshPos]
      rw [key]
      linear_combination yy
    have same (i : Fin l) (j : ℕ) (hj : j ≤ J) : meshPos y z' i j = meshPos y z i j := by
      simp only [meshPos]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h
      · rw [hE i k, ite_eq_right (not_le.2 (h.trans_le hj))]
      · rfl
    have box (i : Fin l) (j : ℕ) (hj : j ≤ 2 ^ n) : |meshPos y z i j| ≤ |R| := by
      rw [pW i j hj]; exact (hR i _).trans (le_abs_self _)
    have cR (i : Fin l) : |c i| ≤ 2 * |R| := by
      simp only [hc]
      refine (abs_sub _ _).trans ?_
      linarith [box i J JN, box (τs i) J JN]
    have box' (i : Fin l) (j : ℕ) (hj : j ≤ 2 ^ n) : |meshPos y z (τs i) j + c i| ≤ 3 * |R| := by
      refine (abs_add_le _ _).trans ?_
      linarith [box (τs i) j hj, cR i]
    have inbox {a : ℝ} (ha : |a| ≤ |R|) : a ∈ Icc (-(3 * |R|)) (3 * |R|) :=
      abs_le.1 (ha.trans (by linarith [abs_nonneg R]))
    -- the endpoints
    have Φs : |Φ (fun i => meshPos y z' i (2 ^ n)) + Φ (fun i => meshPos y z i (2 ^ n))| ≤ η := by
      have oddx : Φ (fun i => meshPos y z (τs i) (2 ^ n)) = -Φ (fun i => meshPos y z i (2 ^ n)) :=
        odd p q hpq.ne fun i => meshPos y z i (2 ^ n)
      have a : (fun i => meshPos y z' i (2 ^ n)) = fun i => meshPos y z (τs i) (2 ^ n) + c i :=
        funext fun i => moved i _ JN
      have m1 : (fun i => meshPos y z (τs i) (2 ^ n) + c i) ∈ K := fun i _ => abs_le.1 (box' i _ le_rfl)
      have m2 : (fun i => meshPos y z (τs i) (2 ^ n)) ∈ K := fun i _ => inbox (box (τs i) _ le_rfl)
      have d := hδ1 _ m1 _ m2 ((dist_pi_le_iff δ10.le).2 fun i => by
        rw [Real.dist_eq, add_sub_cancel_left]; exact (cle i).trans (min_le_left _ _))
      rw [a, ← sub_neg_eq_add, ← oddx, ← Real.dist_eq]
      exact d
    -- the potential
    have Hs : |H n z' - H n z| ≤ η := by
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have one (k : ℕ) (hk : k ∈ Finset.range (2 ^ n)) :
          |(∑ i, D (dyad n (k + 1)) (meshPos y z' i (k + 1))) - ∑ i, D (dyad n (k + 1)) (meshPos y z i (k + 1))| ≤ η := by
        have hk' : k + 1 ≤ 2 ^ n := Finset.mem_range.1 hk
        rcases le_or_gt (k + 1) J with h | h
        · simp only [same _ _ h, sub_self, abs_zero]; exact η0.le
        have re : ∑ i, D (dyad n (k + 1)) (meshPos y z i (k + 1)) =
            ∑ i, D (dyad n (k + 1)) (meshPos y z (τs i) (k + 1)) :=
          (Equiv.sum_comp τs fun i => D (dyad n (k + 1)) (meshPos y z i (k + 1))).symm
        rw [re, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => η') fun i _ => ?_).trans ?_)
        · rw [moved i _ h.le, ← Real.dist_eq]
          have m1 : ((dyad n (k + 1) : ℝ), meshPos y z (τs i) (k + 1) + c i) ∈ L :=
            ⟨(dyad n (k + 1)).2, abs_le.1 (box' i _ hk')⟩
          have m2 : ((dyad n (k + 1) : ℝ), meshPos y z (τs i) (k + 1)) ∈ L :=
            ⟨(dyad n (k + 1)).2, inbox (box (τs i) _ hk')⟩
          refine hδ2 _ m1 _ m2 (by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left]
            exact max_le δ20.le ((cle i).trans (min_le_right _ _)))
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hη', ← mul_div_assoc,
            div_le_iff₀ (by positivity), mul_comm η]
          exact mul_le_mul_of_nonneg_right (by linarith) η0.le
      simp only [hH]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 / 2 ^ n) * η)
        fun k hk => ?_).trans_eq ?_)
      · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ n)]
        exact mul_le_mul_of_nonneg_left (one k hk) (by positivity)
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
    -- together
    have ex : |Real.exp (θ * H n z) - Real.exp (θ * H n z')| ≤ X * (θ * η) := by
      have lip (a b : ℝ) (ha : a ≤ θ * (l * C)) (hb : b ≤ θ * (l * C)) :
          |Real.exp a - Real.exp b| ≤ X * |a - b| := by
        have := (convex_Iic (θ * (l * C))).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.exp) (f' := Real.exp) (C := X) (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
          (fun t ht => by rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_exp.2 ht) hb ha
        simpa only [Real.norm_eq_abs] using this
      refine (lip _ _ (mul_le_mul_of_nonneg_left (Hle _ _) hθ) (mul_le_mul_of_nonneg_left (Hle _ _) hθ)).trans
        (mul_le_mul_of_nonneg_left ?_ X0.le)
      rw [← mul_sub, abs_mul, abs_of_nonneg hθ, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left Hs hθ
    have dec : f n z + f n z' =
        (Φ (fun i => meshPos y z' i (2 ^ n)) + Φ (fun i => meshPos y z i (2 ^ n))) * Real.exp (θ * H n z') +
          Φ (fun i => meshPos y z i (2 ^ n)) * (Real.exp (θ * H n z) - Real.exp (θ * H n z')) := by
      simp only [hf]; ring
    rw [dec]
    have t1 : |(Φ (fun i => meshPos y z' i (2 ^ n)) + Φ (fun i => meshPos y z i (2 ^ n))) * Real.exp (θ * H n z')| ≤
        η * X := by
      rw [abs_mul, Real.abs_exp]
      exact mul_le_mul Φs (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Hle _ _) hθ)) (Real.exp_pos _).le η0.le
    have t2 : |Φ (fun i => meshPos y z i (2 ^ n)) * (Real.exp (θ * H n z) - Real.exp (θ * H n z'))| ≤
        M * (X * (θ * η)) := by
      rw [abs_mul]
      exact mul_le_mul (hM _) ex (abs_nonneg _) M0
    refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add t1 t2)) ?_
    have e1 : η * X + M * (X * (θ * η)) = η * (X + M * X * θ) := by ring
    have e2 : η * (X + M * X * θ + 1) = ε / 2 := by
      have : X + M * X * θ + 1 ≠ 0 := by positivity
      rw [hη]; field_simp
    have e3 : η * (X + M * X * θ) ≤ η * (X + M * X * θ + 1) := mul_le_mul_of_nonneg_left (by linarith) η0.le
    rw [e1]
    linarith
  -- dominated convergence
  have mst (n : ℕ) := (mS n).measurable
  have push (n : ℕ) {F : (Fin l → Fin (2 ^ n) → ℝ) → ℝ} (mF : Measurable F) :
      ∫ ω, F (steps n ω) ∂motionLaw l = ∫ z, F z ∂ν n := by
    have := integral_map (μ := motionLaw l) (f := F) (mst n).aemeasurable mF.aestronglyMeasurable
    rw [← this, (mS n).map_eq]
  have d1 : Tendsto (fun n => ∫ ω, f n (steps n ω) ∂motionLaw l) atTop (𝓝 (∫ ω, g ω ∂motionLaw l)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => ((mf n).comp (mst n)).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun ω => fle n _) (lim.mono fun ω h => h.1)
  have d2 : Tendsto (fun n => ∫ ω, (O n).indicator (f n) (steps n ω) ∂motionLaw l) atTop
      (𝓝 (∫ ω, (dyadOrdered (y + ω.2) y).indicator
        (fun w => Φ (y + ω.2) * Real.exp (θ * pathH D (y + ω.2) y w)) ω.1 ∂motionLaw l)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (((mf n).indicator (mO n)).comp (mst n)).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun ω => by
        rw [Real.norm_eq_abs]
        simp only [indicator]
        split_ifs
        · exact fle _ _
        · rw [abs_zero]; positivity) (lim.mono fun ω h => h.2.1)
  have d3 : Tendsto (fun n => ∫ ω, e n (steps n ω) ∂motionLaw l) atTop
      (𝓝 (∫ _ : (Fin l → C(I, ℝ)) × (Fin l → ℝ), (0 : ℝ) ∂motionLaw l)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B + B)
      (fun n => ((me n).comp (mst n)).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun ω => ele n _) (lim.mono fun ω h => h.2.2)
  rw [integral_zero] at d3
  have d4 := d2.add (d3.div_const 2)
  rw [zero_div, add_zero] at d4
  refine tendsto_nhds_unique d1 (d4.congr fun n => ?_)
  rw [push n (mf n), push n ((mf n).indicator (mO n)), push n (me n), cancel n]

end SGF.BridgeText
