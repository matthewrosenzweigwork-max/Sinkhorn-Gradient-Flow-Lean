module
public import SinkhornGradientFlow.Independent.GapProbability

/-! # Facts for the Karlin–McGregor identity (N242, manuscript l. 11178–11251)

The nonvanishing of the Gaussian determinant (zeros of exponential sums), the Gaussian endpoints, openness of the
ordered event, and `ae_ordered_of_monotone`: the paths excluded as a null set are those for which an adjacent gap
stays nonnegative and reaches zero (touching without crossing) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ}

/-- an exponential sum with `n` frequencies and `n` zeros vanishes -/
theorem expSum_eq_zero {n : ℕ} {y c x : Fin n → ℝ} (hy : Function.Injective y) (hx : StrictMono x)
    (h : ∀ i, ∑ j, c j * Real.exp (y j * x i) = 0) : c = 0 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    set g : ℝ → ℝ := fun t => ∑ j, c j * Real.exp ((y j - y 0) * t) with hg
    have g0 (i) : g (x i) = 0 := by
      have e : g (x i) = Real.exp (-(y 0 * x i)) * ∑ j, c j * Real.exp (y j * x i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
      rw [e, h, mul_zero]
    have dg (t : ℝ) : HasDerivAt g (∑ j : Fin n, c j.succ * (y j.succ - y 0) *
        Real.exp ((y j.succ - y 0) * t)) t := by
      have d : HasDerivAt g (∑ j : Fin (n + 1), c j * (Real.exp ((y j - y 0) * t) * (y j - y 0))) t := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have i : HasDerivAt (fun t => (y j - y 0) * t) (y j - y 0) t := by
          simpa using (hasDerivAt_id t).const_mul (y j - y 0)
        exact i.exp.const_mul _
      rw [Fin.sum_univ_succ, sub_self, mul_zero, mul_zero, zero_add] at d
      convert d using 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have z (i : Fin n) : ∃ t ∈ Ioo (x i.castSucc) (x i.succ),
        ∑ j : Fin n, c j.succ * (y j.succ - y 0) * Real.exp ((y j.succ - y 0) * t) = 0 :=
      exists_hasDerivAt_eq_zero (hx i.castSucc_lt_succ)
        (fun t _ => (dg t).continuousAt.continuousWithinAt) (by rw [g0, g0]) fun t _ => dg t
    choose s hs hz using z
    have ms : StrictMono s := fun a b hab =>
      (hs a).2.trans_le ((hx.monotone (Fin.succ_le_castSucc_iff.2 hab)).trans (hs b).1.le)
    have c' := ih (y := fun j => y j.succ - y 0) (c := fun j => c j.succ * (y j.succ - y 0)) (x := s)
      (fun a b e => Fin.succ_injective _ (hy (by simpa using e))) ms hz
    have cs (j : Fin n) : c j.succ = 0 := by
      have := congrFun c' j
      rcases mul_eq_zero.1 this with h0 | h0
      · exact h0
      · exact absurd (hy (sub_eq_zero.1 h0)) (Fin.succ_ne_zero j)
    have c0 : c 0 = 0 := by
      have := h 0
      rw [Fin.sum_univ_succ] at this
      simp only [cs, zero_mul, Finset.sum_const_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (Real.exp_pos _).ne'
    funext j
    exact Fin.cases c0 cs j

/-- the Gaussian determinant at increasing points does not vanish -/
theorem det_heat_ne_zero {x y : Fin l → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    Matrix.det (.of fun i j => heatKernel 1 (x i - y j)) ≠ 0 := by
  intro h
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine v0 ?_
  set k := (√(2 * Real.pi * 1))⁻¹ with hk
  have k0 : k ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi * 1 := by positivity
    positivity
  have e := expSum_eq_zero (y := y) (c := fun j => v j * Real.exp (-(y j) ^ 2 / 2)) (x := x) hy.injective hx
    fun i => ?_
  · funext j
    exact (mul_eq_zero.1 (congrFun e j)).resolve_right (Real.exp_pos _).ne'
  have r := congrFun hv i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at r
  have m : ∑ j, heatKernel 1 (x i - y j) * v j =
      (k * Real.exp (-(x i) ^ 2 / 2)) * ∑ j, v j * Real.exp (-(y j) ^ 2 / 2) * Real.exp (y j * x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have a : Real.exp (-(x i - y j) ^ 2 / (2 * 1)) =
        Real.exp (-(x i) ^ 2 / 2) * Real.exp (-(y j) ^ 2 / 2) * Real.exp (y j * x i) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [heatKernel, ← hk, a]; ring
  rw [m] at r
  exact (mul_eq_zero.1 r).resolve_left (mul_ne_zero k0 (Real.exp_pos _).ne')

/-- the density of the standard Gaussian endpoints, moved to `y` -/
def heatProd (x y : Fin l → ℝ) : ℝ := ∏ i, heatKernel 1 (x i - y i)

theorem heatProd_pos (x y : Fin l → ℝ) : 0 < heatProd x y := Finset.prod_pos fun i _ => by
  have : (0 : ℝ) < 2 * Real.pi * 1 := by positivity
  unfold heatKernel
  positivity

theorem continuous_heatProd {X : Type*} [TopologicalSpace X] {f g : X → Fin l → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun t => heatProd (f t) (g t) := by
  refine continuous_finsetProd _ fun i _ => ?_
  have c : Continuous fun t => f t i - g t i := ((continuous_apply i).comp hf).sub ((continuous_apply i).comp hg)
  simp only [heatKernel]
  exact continuous_const.mul (Real.continuous_exp.comp ((c.pow 2).neg.div_const _))

theorem integral_gauss_shift (y : Fin l → ℝ) (f : (Fin l → ℝ) → ℝ) :
    ∫ u, f (y + u) ∂(Measure.pi fun _ : Fin l => gaussianReal 0 1) = ∫ x, heatProd x y * f x := by
  have dens : (Measure.pi fun _ : Fin l => gaussianReal 0 1) =
      volume.withDensity fun u => ENNReal.ofReal (heatProd u 0) := by
    rw [pi_withDensity_volume (fun _ : Fin l => gaussianReal 0 1)
      (ρ := fun _ v => ENNReal.ofReal (heatKernel 1 v)) (fun _ => by unfold heatKernel; fun_prop) fun _ => ?_]
    · congr 1
      funext u
      simp only [heatProd, Pi.zero_apply, sub_zero]
      rw [ENNReal.ofReal_prod_of_nonneg]
      exact fun i _ => by unfold heatKernel; positivity
    · rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
      congr 1
      funext v
      rw [gaussianPDF]
      congr 1
      simp [gaussianPDFReal, heatKernel]
  have mρ : Measurable fun u : Fin l → ℝ => ENNReal.ofReal (heatProd u 0) :=
    ENNReal.measurable_ofReal.comp (continuous_heatProd continuous_id continuous_const).measurable
  rw [dens, integral_withDensity_eq_integral_toReal_smul mρ (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_add_left_eq_self (fun x => heatProd x y * f x) y]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have e : heatProd (y + u) y = heatProd u 0 := by simp [heatProd]
  simp only [ENNReal.toReal_ofReal (heatProd_pos u 0).le, smul_eq_mul, e]

theorem integral_comp_perm (π : Equiv.Perm (Fin l)) (f : (Fin l → ℝ) → ℝ) :
    ∫ x, f (x ∘ π) = ∫ x : Fin l → ℝ, f x := by
  have mp := volume_measurePreserving_piCongrLeft (fun _ : Fin l => ℝ) π.symm
  have es (x : Fin l → ℝ) : MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) π.symm x = x ∘ π := by
    funext i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin l => ℝ) π.symm x (π i)
    rwa [π.symm_apply_apply] at this
  have := mp.integral_comp' f
  simpa only [es] using this

theorem integrable_comp_perm (π : Equiv.Perm (Fin l)) {f : (Fin l → ℝ) → ℝ} (hf : Integrable f) :
    Integrable fun x => f (x ∘ π) := by
  have mp := volume_measurePreserving_piCongrLeft (fun _ : Fin l => ℝ) π.symm
  have es (x : Fin l → ℝ) : MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) π.symm x = x ∘ π := by
    funext i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin l => ℝ) π.symm x (π i)
    rwa [π.symm_apply_apply] at this
  refine ((mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf).congr (.of_forall fun x => ?_)
  simp only [Function.comp, es]

theorem isOpen_strictMono : IsOpen {x : Fin l → ℝ | StrictMono x} := by
  have e : {x : Fin l → ℝ | StrictMono x} = ⋂ i, ⋂ j, ⋂ (_ : i < j), {x | x i < x j} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, StrictMono]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_apply i) (continuous_apply j)

theorem isOpen_ordered_joint (Y : Fin l → ℝ) :
    IsOpen {p : (Fin l → ℝ) × (Fin l → C(I, ℝ)) | p.2 ∈ ordered p.1 Y} := by
  have e : {p : (Fin l → ℝ) × (Fin l → C(I, ℝ)) | p.2 ∈ ordered p.1 Y} =
      ⋂ i, ⋂ j, ⋂ (_ : i < j), {p | ∀ t : I, 0 < pathAt p.1 Y p.2 t j - pathAt p.1 Y p.2 t i} := by
    ext p
    simp only [ordered, mem_ofPred_eq, mem_iInter, StrictMono, sub_pos]
    exact ⟨fun h i j hij t => h t hij, fun h t i j hij => h i j hij t⟩
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_forall_pos (F := fun q : ((Fin l → ℝ) × (Fin l → C(I, ℝ))) × I =>
    pathAt q.1.1 Y q.1.2 q.2 j - pathAt q.1.1 Y q.1.2 q.2 i)
    ((continuous_pathAt_joint Y j).sub (continuous_pathAt_joint Y i))

theorem isOpen_ordered (X Y : Fin l → ℝ) : IsOpen (ordered X Y) :=
  (isOpen_ordered_joint Y).preimage
    (continuous_const.prodMk continuous_id : Continuous fun w : Fin l → C(I, ℝ) => (X, w))

/-- **touching without crossing has probability zero** -/
theorem ae_ordered_of_monotone {X Y : Fin l → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
    ∀ᵐ w ∂freeLaw l, (∀ t : I, Monotone (pathAt X Y w t)) → w ∈ ordered X Y := by
  have pair : ∀ i j : Fin l, i < j → ∀ᵐ w ∂freeLaw l,
      (w i, w j) ∈ gapNonneg (Y j - Y i) (X j - X i) → (w i, w j) ∈ gapPos (Y j - Y i) (X j - X i) := by
    intro i j hij
    have mp : MeasurePreserving (fun w : Fin l → C(I, ℝ) => (w i, w j)) (freeLaw l) bridge2 := by
      refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
      have ind : iIndepFun (fun (k : Fin l) (w : Fin l → C(I, ℝ)) => w k) (freeLaw l) :=
        iIndepFun_pi fun _ => aemeasurable_id
      have := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable).1 (ind.indepFun hij.ne)
      rw [this, freeLaw]
      congr 1
      · exact (measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) i).map_eq
      · exact (measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) j).map_eq
    exact mp.quasiMeasurePreserving.ae (ae_gap_pos_of_nonneg (sub_pos.2 (hY hij)) (sub_pos.2 (hX hij)))
  have all : ∀ᵐ w ∂freeLaw l, ∀ i j : Fin l, i < j →
      (w i, w j) ∈ gapNonneg (Y j - Y i) (X j - X i) → (w i, w j) ∈ gapPos (Y j - Y i) (X j - X i) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases h : i < j
    · exact (pair i j h).mono fun w hw _ => hw
    · exact .of_forall fun w h' => absurd h' h
  refine all.mono fun w hw hm t i j hij => ?_
  have e (s : I) : gapAt (Y j - Y i) (X j - X i) (w i, w j) s = pathAt X Y w s j - pathAt X Y w s i := by
    simp only [gapAt, pathAt]; ring
  have d : (w i, w j) ∈ gapNonneg (Y j - Y i) (X j - X i) := fun s => by
    rw [e, sub_nonneg]
    exact hm s hij.le
  have := hw i j hij d t
  rwa [e, sub_pos] at this

theorem ordered_subset_dyadOrdered (X Y : Fin l → ℝ) : ordered X Y ⊆ dyadOrdered X Y := fun _ h _ _ _ => h _

theorem dyadOrdered_ae_eq {X Y : Fin l → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
    dyadOrdered X Y =ᵐ[freeLaw l] ordered X Y := by
  exact (ae_ordered_of_dyadOrdered hX hY).mono fun w h => ⟨h, fun hw => ordered_subset_dyadOrdered X Y hw⟩

end SGF.BridgeText
