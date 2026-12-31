module
public import SinkhornGradientFlow.Independent.KarlinFacts

/-! # The Karlin–McGregor identity for bridges with a potential (N242, manuscript l. 11178–11251, (sc:KM))

The route differs from the source, which exchanges two paths at their first
collision by the strong Markov property. Here the exchange is made on finite meshes (`mesh_exchange`,
`integral_motion_ordered`) for test functions of the terminal points; the identity at given terminal points follows
since both sides are continuous in them. The positivity of the probability of the ordered event is derived from the
case of zero potential and the nonvanishing of the Gaussian determinant (zeros of exponential sums).

The paths excluded as a null set are those for which an adjacent gap stays nonnegative and reaches zero (touching
without crossing), `ae_ordered_of_monotone` -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ}

section potential
variable {D : ℝ → ℝ → ℝ} (hD : ContinuousOn (Function.uncurry D) (Icc 0 1 ×ˢ univ))
  {C : ℝ} (hC : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, D τ x ≤ C) {θ : ℝ} (hθ : 0 ≤ θ) (Y : Fin l → ℝ)

/-- the integral over all paths -/
def freeInt (D : ℝ → ℝ → ℝ) (θ : ℝ) (Y x : Fin l → ℝ) : ℝ := ∫ w, Real.exp (θ * pathH D x Y w) ∂freeLaw l

/-- the integral over the ordered paths -/
def ordInt (D : ℝ → ℝ → ℝ) (θ : ℝ) (Y x : Fin l → ℝ) : ℝ :=
  ∫ w in dyadOrdered x Y, Real.exp (θ * pathH D x Y w) ∂freeLaw l

include hD hC hθ

omit hC hθ in
theorem continuous_exp_pathH : Continuous fun p : (Fin l → ℝ) × (Fin l → C(I, ℝ)) =>
    Real.exp (θ * pathH D p.1 Y p.2) :=
  Real.continuous_exp.comp ((continuous_pathH hD Y).const_mul θ)

omit hC hθ in
theorem continuous_exp_pathH_paths (x : Fin l → ℝ) : Continuous fun w => Real.exp (θ * pathH D x Y w) :=
  (continuous_exp_pathH (θ := θ) hD Y).comp
    (continuous_const.prodMk continuous_id : Continuous fun w : Fin l → C(I, ℝ) => (x, w))

theorem integrable_exp_pathH (x : Fin l → ℝ) : Integrable (fun w => Real.exp (θ * pathH D x Y w)) (freeLaw l) :=
  (integrable_const (Real.exp (θ * (l * C)))).mono'
    (continuous_exp_pathH_paths (θ := θ) hD Y x).aestronglyMeasurable
    (.of_forall fun w => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact exp_pathH_le hD hC hθ _ _ _)

theorem continuous_freeInt : Continuous (freeInt D θ Y) := by
  refine continuous_of_dominated (bound := fun _ => Real.exp (θ * (l * C)))
    (fun x => (continuous_exp_pathH_paths (θ := θ) hD Y x).aestronglyMeasurable)
    (fun x => .of_forall fun w => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact exp_pathH_le hD hC hθ _ _ _) (integrable_const _) (.of_forall fun w => ?_)
  exact (continuous_exp_pathH (θ := θ) hD Y).comp
    (continuous_id.prodMk continuous_const : Continuous fun x : Fin l → ℝ => (x, w))

theorem norm_ordInt_le (x : Fin l → ℝ) : ‖ordInt D θ Y x‖ ≤ Real.exp (θ * (l * C)) := by
  refine (norm_setIntegral_le_of_norm_le_const (C := Real.exp (θ * (l * C))) (measure_lt_top _ _) fun w _ => ?_).trans ?_
  · rw [Real.norm_eq_abs, Real.abs_exp]
    exact exp_pathH_le hD hC hθ _ _ _
  · refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

omit hC hθ in
theorem measurable_ordInt : Measurable (ordInt D θ Y) := by
  set S : Set ((Fin l → ℝ) × (Fin l → C(I, ℝ))) := {p | p.2 ∈ dyadOrdered p.1 Y} with hS
  have mS : MeasurableSet S := measurableSet_dyadOrdered_prod Y
  have m : StronglyMeasurable (S.indicator fun p => Real.exp (θ * pathH D p.1 Y p.2)) :=
    (continuous_exp_pathH (θ := θ) hD Y).stronglyMeasurable.indicator mS
  have e : ordInt D θ Y = fun x => ∫ w, S.indicator (fun p => Real.exp (θ * pathH D p.1 Y p.2)) (x, w) ∂freeLaw l := by
    funext x
    rw [ordInt, ← integral_indicator (measurableSet_dyadOrdered x Y)]
    rfl
  rw [e]
  exact (m.integral_prod_right' (ν := freeLaw l)).measurable

theorem continuousOn_ordInt (hY : StrictMono Y) : ContinuousOn (ordInt D θ Y) {x | StrictMono x} := by
  intro x0 hx0
  refine ContinuousAt.continuousWithinAt ?_
  set F : (Fin l → ℝ) → (Fin l → C(I, ℝ)) → ℝ := fun x =>
    (ordered x Y).indicator fun w => Real.exp (θ * pathH D x Y w) with hF
  have e : ∀ᶠ x in 𝓝 x0, ordInt D θ Y x = ∫ w, F x w ∂freeLaw l := by
    filter_upwards [isOpen_strictMono.mem_nhds hx0] with x hx
    rw [ordInt, setIntegral_congr_set (dyadOrdered_ae_eq hx hY),
      ← integral_indicator (isOpen_ordered x Y).measurableSet]
  refine ContinuousAt.congr ?_ (e.mono fun x h => h.symm)
  refine continuousAt_of_dominated (bound := fun _ => Real.exp (θ * (l * C)))
    (.of_forall fun x => ((continuous_exp_pathH_paths (θ := θ) hD Y x).aestronglyMeasurable.indicator
      (isOpen_ordered x Y).measurableSet))
    (.of_forall fun x => .of_forall fun w => ?_) (integrable_const _) ?_
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact exp_pathH_le hD hC hθ _ _ _
  have ce (w : Fin l → C(I, ℝ)) : Continuous fun x : Fin l → ℝ => Real.exp (θ * pathH D x Y w) :=
    (continuous_exp_pathH (θ := θ) hD Y).comp
      (continuous_id.prodMk continuous_const : Continuous fun x : Fin l → ℝ => (x, w))
  have cp (w : Fin l → C(I, ℝ)) (t : I) (i : Fin l) : Continuous fun x : Fin l → ℝ => pathAt x Y w t i :=
    (continuous_pathAt_joint Y i).comp
      (by fun_prop : Continuous fun x : Fin l → ℝ => ((x, w), t))
  refine (ae_ordered_of_monotone hx0 hY).mono fun w hw => ?_
  by_cases h : w ∈ ordered x0 Y
  · have o : ∀ᶠ x in 𝓝 x0, w ∈ ordered x Y :=
      ((isOpen_ordered_joint Y).preimage
        (continuous_id.prodMk continuous_const : Continuous fun x : Fin l → ℝ => (x, w))).mem_nhds h
    refine (ce w).continuousAt.congr (o.mono fun x hx => ?_)
    simp only [hF, indicator_of_mem hx]
  · have nm : ¬∀ t : I, Monotone (pathAt x0 Y w t) := fun m => h (hw m)
    simp only [Monotone, not_forall, exists_prop, not_le] at nm
    obtain ⟨t, i, j, hij, hlt⟩ := nm
    have o : ∀ᶠ x in 𝓝 x0, pathAt x Y w t j < pathAt x Y w t i :=
      (cp w t j).continuousAt.eventually_lt (cp w t i).continuousAt hlt
    refine (continuousAt_const (y := (0 : ℝ))).congr (o.mono fun x hx => ?_)
    have : w ∉ ordered x Y := fun hw' => absurd ((hw' t).monotone hij) (not_le.2 hx)
    simp only [hF, indicator_of_notMem this]

omit hD hC hθ in
/-- the determinant of the bridge kernel as a sum of integrals over all paths -/
theorem prod_bridgeKernel (hD : ContinuousOn (Function.uncurry D) (Icc 0 1 ×ˢ univ)) (x : Fin l → ℝ) :
    ∏ i, bridgeKernel (scaled θ D) (x i) (Y i) = heatProd x Y * freeInt D θ Y x := by
  simp only [bridgeKernel, Finset.prod_mul_distrib, heatProd, freeInt]
  congr 1
  rw [freeLaw, ← integral_fintype_prod_eq_prod (𝕜 := ℝ)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  have c (i : Fin l) : Integrable (fun t : I => D t (pathAt x Y w t i)) :=
    (continuous_potential_time hD x Y w i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [pathH]
  rw [integral_finsetSum _ fun i _ => c i, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [scaled, integral_const_mul, pathAt]

omit hC hθ in
theorem det_bridgeKernel_eq_sum (x : Fin l → ℝ) :
    Matrix.det (.of fun i j => bridgeKernel (scaled θ D) (x i) (Y j)) =
      ∑ π : Equiv.Perm (Fin l), ((Equiv.Perm.sign π : ℤ) : ℝ) * (heatProd (x ∘ π) Y * freeInt D θ Y (x ∘ π)) := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1
  exact prod_bridgeKernel (D := D) (θ := θ) Y hD (x ∘ π)

/-- the identity (sc:KM), with the integral over the paths ordered at the dyadic times -/
theorem det_bridgeKernel_eq_ordInt {X : Fin l → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
    Matrix.det (.of fun i j => bridgeKernel (scaled θ D) (X i) (Y j)) = heatProd X Y * ordInt D θ Y X := by
  set U : Set (Fin l → ℝ) := {x | StrictMono x} with hU
  have oU : IsOpen U := isOpen_strictMono
  set B := freeInt D θ Y with hB
  set A := ordInt D θ Y with hA
  set K : (Fin l → ℝ) → ℝ := fun x =>
    ∑ π : Equiv.Perm (Fin l), ((Equiv.Perm.sign π : ℤ) : ℝ) * (heatProd (x ∘ π) Y * B (x ∘ π)) with hK
  have cB : Continuous B := continuous_freeInt hD hC hθ Y
  have cπ (π : Equiv.Perm (Fin l)) : Continuous fun x : Fin l → ℝ => x ∘ π := continuous_pi fun i => continuous_apply _
  have cρ : Continuous fun x : Fin l → ℝ => heatProd x Y := continuous_heatProd continuous_id continuous_const
  have cK : Continuous K := continuous_finsetSum _ fun π _ =>
    continuous_const.mul ((cρ.comp (cπ π)).mul (cB.comp (cπ π)))
  have mA : Measurable A := measurable_ordInt (θ := θ) hD Y
  set F : (Fin l → ℝ) → ℝ := fun x => K x - heatProd x Y * A x with hF
  have lF : LocallyIntegrable F := by
    refine cK.locallyIntegrable.sub ?_
    refine (cρ.const_mul (Real.exp (θ * (l * C)))).locallyIntegrable.mono
      (cρ.aestronglyMeasurable.mul mA.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.exp _), Real.abs_exp, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (norm_ordInt_le hD hC hθ Y x) (norm_nonneg _)
  have key := oU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (lF.locallyIntegrableOn U) ?_
  · have ae : (fun x => K x) =ᵐ[volume.restrict U] fun x => heatProd x Y * A x := by
      refine (ae_restrict_iff' oU.measurableSet).2 (key.mono fun x h hx => sub_eq_zero.1 (h hx))
    have eq := Measure.eqOn_open_of_ae_eq ae oU cK.continuousOn
      (cρ.continuousOn.mul (continuousOn_ordInt hD hC hθ Y hY))
    rw [det_bridgeKernel_eq_sum hD (θ := θ) Y X]
    exact eq hX
  · intro g sg cg supp
    have cgc : Continuous g := sg.continuous
    obtain ⟨M, hM⟩ := cg.exists_bound_of_continuous cgc
    have gz (x : Fin l → ℝ) (hx : ¬StrictMono x) : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (supp h)
    set Φ : (Fin l → ℝ) → ℝ := fun x => ∑ π : Equiv.Perm (Fin l), ((Equiv.Perm.sign π : ℤ) : ℝ) * g (x ∘ π)
      with hΦ
    have odd (p q : Fin l) (hpq : p ≠ q) (x : Fin l → ℝ) : Φ (x ∘ Equiv.swap p q) = -Φ x := by
      simp only [hΦ]
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap p q)) _ _ fun π => ?_
      have e : (x ∘ Equiv.swap p q) ∘ π = x ∘ (Equiv.swap p q * π : Equiv.Perm (Fin l)) := rfl
      rw [e, Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hpq]
      simp
    have cΦ : Continuous Φ := continuous_finsetSum _ fun π _ => continuous_const.mul (cgc.comp (cπ π))
    have bΦ (x) : |Φ x| ≤ ∑ _π : Equiv.Perm (Fin l), M := by
      rw [← Real.norm_eq_abs]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ => ?_)
      rw [norm_mul]
      have one : ‖((Equiv.Perm.sign π : ℤ) : ℝ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      rw [one, one_mul]
      exact hM _
    have main := integral_motion_ordered hD hC hY hθ cΦ bΦ odd
    have lhs : ∫ ω, Φ (Y + ω.2) * Real.exp (θ * pathH D (Y + ω.2) Y ω.1) ∂motionLaw l =
        ∫ x, heatProd x Y * (Φ x * B x) := by
      have i : Integrable (fun ω : (Fin l → C(I, ℝ)) × (Fin l → ℝ) =>
          Φ (Y + ω.2) * Real.exp (θ * pathH D (Y + ω.2) Y ω.1)) (motionLaw l) := by
        have m : Continuous fun ω : (Fin l → C(I, ℝ)) × (Fin l → ℝ) => (Y + ω.2, ω.1) :=
          (continuous_const.add continuous_snd).prodMk continuous_fst
        refine (integrable_const ((∑ _π : Equiv.Perm (Fin l), M) * Real.exp (θ * (l * C)))).mono'
          ((cΦ.comp (continuous_const.add continuous_snd)).mul
            ((continuous_exp_pathH (θ := θ) hD Y).comp m)).aestronglyMeasurable (.of_forall fun ω => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
        exact mul_le_mul (bΦ _) (exp_pathH_le hD hC hθ _ _ _) (Real.exp_pos _).le ((abs_nonneg _).trans (bΦ 0))
      rw [motionLaw, integral_prod_symm _ i, ← integral_gauss_shift Y fun x => Φ x * B x]
      refine integral_congr_ae (.of_forall fun u => ?_)
      simp only [integral_const_mul, hB, freeInt]
    have rhs : ∫ ω, (dyadOrdered (Y + ω.2) Y).indicator
        (fun w => Φ (Y + ω.2) * Real.exp (θ * pathH D (Y + ω.2) Y w)) ω.1 ∂motionLaw l =
        ∫ x, heatProd x Y * (Φ x * A x) := by
      set S : Set ((Fin l → C(I, ℝ)) × (Fin l → ℝ)) := {ω | ω.1 ∈ dyadOrdered (Y + ω.2) Y} with hS
      have m : Continuous fun ω : (Fin l → C(I, ℝ)) × (Fin l → ℝ) => (Y + ω.2, ω.1) :=
        (continuous_const.add continuous_snd).prodMk continuous_fst
      have mS : MeasurableSet S := m.measurable (measurableSet_dyadOrdered_prod Y)
      have e : (fun ω : (Fin l → C(I, ℝ)) × (Fin l → ℝ) => (dyadOrdered (Y + ω.2) Y).indicator
            (fun w => Φ (Y + ω.2) * Real.exp (θ * pathH D (Y + ω.2) Y w)) ω.1) =
          S.indicator fun ω => Φ (Y + ω.2) * Real.exp (θ * pathH D (Y + ω.2) Y ω.1) := rfl
      have i : Integrable (S.indicator fun ω => Φ (Y + ω.2) * Real.exp (θ * pathH D (Y + ω.2) Y ω.1))
          (motionLaw l) := by
        refine Integrable.indicator ?_ mS
        refine (integrable_const ((∑ _π : Equiv.Perm (Fin l), M) * Real.exp (θ * (l * C)))).mono'
          ((cΦ.comp (continuous_const.add continuous_snd)).mul
            ((continuous_exp_pathH (θ := θ) hD Y).comp m)).aestronglyMeasurable (.of_forall fun ω => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
        exact mul_le_mul (bΦ _) (exp_pathH_le hD hC hθ _ _ _) (Real.exp_pos _).le ((abs_nonneg _).trans (bΦ 0))
      rw [e, motionLaw, integral_prod_symm _ i, ← integral_gauss_shift Y fun x => Φ x * A x]
      refine integral_congr_ae (.of_forall fun u => ?_)
      have a : (fun w => S.indicator (fun ω => Φ (Y + ω.2) * Real.exp (θ * pathH D (Y + ω.2) Y ω.1)) (w, u)) =
          (dyadOrdered (Y + u) Y).indicator fun w => Φ (Y + u) * Real.exp (θ * pathH D (Y + u) Y w) := rfl
      change ∫ w, S.indicator (fun ω => Φ (Y + ω.2) * Real.exp (θ * pathH D (Y + ω.2) Y ω.1)) (w, u) ∂freeLaw l =
        Φ (Y + u) * A (Y + u)
      rw [a, integral_indicator (measurableSet_dyadOrdered _ _), integral_const_mul]
      rfl
    rw [lhs, rhs] at main
    -- the sums over the permutations
    have i1 (π : Equiv.Perm (Fin l)) : Integrable fun x => heatProd x Y * (g (x ∘ π) * B x) := by
      have s : HasCompactSupport fun x => g (x ∘ π) := by
        set h : (Fin l → ℝ) ≃ₜ (Fin l → ℝ) := Homeomorph.piCongrLeft (Y := fun _ => ℝ) π.symm
        have es : (fun x => g (x ∘ π)) = g ∘ h := by
          funext x
          simp only [Function.comp]
          congr 1
          funext i
          have := Homeomorph.piCongrLeft_apply_apply (Y := fun _ : Fin l => ℝ) π.symm x (π i)
          rw [π.symm_apply_apply] at this
          exact this.symm
        rw [es]
        exact cg.comp_homeomorph h
      exact (cρ.mul ((cgc.comp (cπ π)).mul cB)).integrable_of_hasCompactSupport (s.mul_right.mul_left)
    have i2 (π : Equiv.Perm (Fin l)) : Integrable fun x => g x * (heatProd (x ∘ π) Y * B (x ∘ π)) :=
      (cgc.mul ((cρ.comp (cπ π)).mul (cB.comp (cπ π)))).integrable_of_hasCompactSupport cg.mul_right
    have L : ∫ x, heatProd x Y * (Φ x * B x) = ∫ x, g x * K x := by
      have a : ∫ x, heatProd x Y * (Φ x * B x) =
          ∑ π : Equiv.Perm (Fin l), ((Equiv.Perm.sign π : ℤ) : ℝ) * ∫ x, heatProd x Y * (g (x ∘ π) * B x) := by
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum _ fun π _ => (i1 π).const_mul _]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [hΦ, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun π _ => by ring
      have b : ∫ x, g x * K x =
          ∑ π : Equiv.Perm (Fin l), ((Equiv.Perm.sign π : ℤ) : ℝ) * ∫ x, g x * (heatProd (x ∘ π) Y * B (x ∘ π)) := by
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum _ fun π _ => (i2 π).const_mul _]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [hK, Finset.mul_sum]
        exact Finset.sum_congr rfl fun π _ => by ring
      rw [a, b]
      refine Fintype.sum_equiv (Equiv.inv _) _ _ fun π => ?_
      rw [Equiv.inv_apply, Equiv.Perm.sign_inv]
      congr 1
      have := integral_comp_perm π fun x => g x * (heatProd (x ∘ ⇑π⁻¹) Y * B (x ∘ ⇑π⁻¹))
      rw [← this]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have e : (x ∘ π) ∘ ⇑π⁻¹ = x := by
        funext i; simp [Function.comp]
      simp only [e]; ring
    have R : (fun x => heatProd x Y * (Φ x * A x)) = fun x => g x * (heatProd x Y * A x) := by
      funext x
      by_cases hx : StrictMono x
      · have one : Φ x = g x := by
          simp only [hΦ]
          rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin l))]
          · simp
          · intro π _ hπ
            rw [gz (x ∘ π) fun h => hπ ?_, mul_zero]
            have m : StrictMono π := fun a b hab => by
              exact hx.lt_iff_lt.1 (h hab)
            have e := Subsingleton.elim (StrictMono.orderIsoOfSurjective π m π.surjective) (OrderIso.refl _)
            exact Equiv.ext fun i => DFunLike.congr_fun e i
          · exact fun h => absurd (Finset.mem_univ _) h
        rw [one]; ring
      · have z : A x = 0 := by
          simp only [hA, ordInt, setIntegral_measure_zero _ (freeLaw_dyadOrdered_eq_zero hx)]
        simp [z]
    rw [R, L] at main
    have i3 : Integrable fun x => g x * K x := (cgc.mul cK).integrable_of_hasCompactSupport cg.mul_right
    have i4 : Integrable fun x => g x * (heatProd x Y * A x) := by
      have b : Integrable fun x => A x * (g x * heatProd x Y) :=
        ((cgc.mul cρ).integrable_of_hasCompactSupport cg.mul_right).bdd_mul mA.aestronglyMeasurable
          (.of_forall fun x => norm_ordInt_le hD hC hθ Y x)
      exact b.congr (.of_forall fun x => by ring)
    have split : ∫ x, g x • F x = (∫ x, g x * K x) - ∫ x, g x * (heatProd x Y * A x) := by
      rw [← integral_sub i3 i4]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hF, smul_eq_mul]; ring
    rw [split, main, sub_self]

end potential

/-- **N242, (sc:KM), l. 11178-11251** -/
theorem karlin_mcgregor {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y : Fin l → ℝ} (hX : StrictMono X)
    (hY : StrictMono Y) : MeasurableSet (ordered X Y) ∧ 0 < freeLaw l (ordered X Y) ∧ ∀ θ ∈ Icc (0 : ℝ) 1,
      Matrix.det (.of fun i j => bridgeKernel (scaled θ D) (X i) (Y j)) =
        (∏ i, heatKernel 1 (X i - Y i)) * ∫ w in ordered X Y, Real.exp (θ * pathH D X Y w) ∂freeLaw l ∧
      0 < Matrix.det (.of fun i j => bridgeKernel (scaled θ D) (X i) (Y j)) ∧
      0 < Matrix.det (.of fun i j => heatKernel 1 (X i - Y j)) ∧
      detRatio (scaled θ D) (List.ofFn X) (List.ofFn Y) = ∫ w, Real.exp (θ * pathH D X Y w) ∂orderedLaw X Y := by
  have mO : MeasurableSet (ordered X Y) := (isOpen_ordered X Y).measurableSet
  -- zero potential
  have zk : (fun i j => bridgeKernel (scaled 0 fun _ _ => (0 : ℝ)) (X i) (Y j)) =
      fun i j => heatKernel 1 (X i - Y j) := by
    funext i j
    simp [bridgeKernel, scaled]
  have z := det_bridgeKernel_eq_ordInt (D := fun _ _ => (0 : ℝ)) (C := 0) continuousOn_const (fun _ _ _ => le_rfl)
    (θ := 0) le_rfl Y hX hY
  rw [zk] at z
  have z1 : ordInt (fun _ _ => (0 : ℝ)) 0 Y X = (freeLaw l).real (ordered X Y) := by
    rw [ordInt, setIntegral_congr_set (dyadOrdered_ae_eq hX hY)]
    simp
  rw [z1] at z
  have P0 : 0 < (freeLaw l).real (ordered X Y) := by
    refine lt_of_le_of_ne measureReal_nonneg fun h => det_heat_ne_zero hX hY ?_
    rw [z, ← h, mul_zero]
  have dh : 0 < Matrix.det (.of fun i j => heatKernel 1 (X i - Y j)) := by
    rw [z]
    exact mul_pos (heatProd_pos X Y) P0
  have pos : 0 < freeLaw l (ordered X Y) := (ENNReal.toReal_pos_iff.1 P0).1
  refine ⟨mO, pos, fun θ hθ => ?_⟩
  have id := det_bridgeKernel_eq_ordInt hD.continuousOn hD.le hθ.1 Y hX hY
  have e : ordInt D θ Y X = ∫ w in ordered X Y, Real.exp (θ * pathH D X Y w) ∂freeLaw l :=
    setIntegral_congr_set (dyadOrdered_ae_eq hX hY)
  rw [e] at id
  have Ipos : 0 < ∫ w in ordered X Y, Real.exp (θ * pathH D X Y w) ∂freeLaw l := by
    have i := (integrable_exp_pathH hD.continuousOn hD.le hθ.1 Y X).restrict (s := ordered X Y)
    have : NeZero ((freeLaw l).restrict (ordered X Y)) :=
      ⟨fun h => pos.ne' (Measure.restrict_eq_zero.1 h)⟩
    exact integral_exp_pos i
  have dpos : 0 < Matrix.det (.of fun i j => bridgeKernel (scaled θ D) (X i) (Y j)) := by
    rw [id]
    exact mul_pos (heatProd_pos X Y) Ipos
  refine ⟨id, dpos, dh, ?_⟩
  -- the quotient of the lists
  have run {Z : Fin l → ℝ} (hZ : StrictMono Z) (i : Fin (List.ofFn Z).length) : runIndex (List.ofFn Z) i = 0 := by
    have hi : (i : ℕ) < l := by simpa using i.2
    rw [runIndex, List.count_eq_zero]
    intro h
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 h
    rw [List.length_take] at hk
    have hk' : k < l := by simp at hk; omega
    rw [List.getElem_take, List.getElem_ofFn, List.getD_eq_getElem _ _ i.2, List.getElem_ofFn] at e
    have := congrArg Fin.val (hZ.injective e)
    simp at this hk
    omega
  have lk (K : ℝ → ℝ → ℝ) : (listKernel K (List.ofFn X) (List.ofFn Y)).det =
      Matrix.det (.of fun i j => K (X i) (Y j)) := by
    have n : (List.ofFn X).length = l := List.length_ofFn
    have m : listKernel K (List.ofFn X) (List.ofFn Y) =
        (Matrix.of fun i j => K (X i) (Y j)).submatrix (finCongr n) (finCongr n) := by
      ext i j
      have hi : (i : ℕ) < l := i.2.trans_eq n
      have hj : (j : ℕ) < l := j.2.trans_eq n
      have j' : (j : ℕ) < (List.ofFn Y).length := by simpa using hj
      have ry : runIndex (List.ofFn Y) (j : ℕ) = 0 := run hY ⟨j, j'⟩
      simp only [listKernel, Matrix.of_apply, run hX i, ry, mixedDeriv, iteratedDeriv_zero, Matrix.submatrix_apply]
      rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j', List.getElem_ofFn, List.getElem_ofFn]
      rfl
    rw [m, Matrix.det_submatrix_equiv_self]
  rw [detRatio, lk, lk, id, z]
  change heatProd X Y * _ / _ = _
  rw [mul_div_mul_left _ _ (heatProd_pos X Y).ne', orderedLaw, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul, Measure.real, div_eq_inv_mul]

end SGF.BridgeText
