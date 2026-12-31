module
public import SinkhornGradientFlow.Background.GoodScale
public import SinkhornGradientFlow.Background.InwardZero

/-! # All sites at strict critical points

Support for Proposition 5.5 (manuscript, Section 5.4, "Critical points", from line 6600). At a small scale there are
motions for which the gradient of the quotient of the two Laplace factors vanishes at every site, and its Hessian there is
negative definite. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛]
namespace ArraySpec
variable {D : ArraySpec V 𝓛 κ N} {a : ℝ} (hD : D.OK) (hg : D.Good a)

include hD in
theorem nonempty_index : Nonempty (Fin N) := by
  by_contra h
  have := not_nonempty_iff.1 h
  have h1 := hD.cubature.sum_one
  simp at h1

omit [Fintype κ] [DecidableEq κ] [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem fderiv_P_eq_zero (hn : D.NodeOK a) (k : Fin N) : fderiv ℝ (D.P a) (D.w' a k) = 0 :=
  (InnerProductSpace.toDual ℝ V).symm.injective (by rw [map_zero]; exact hn.crit k)

variable {X : Fin N × 𝓛 → V} (hX : D.IsMotion a X)

include hg hX in
/-- the Taylor bounds of `P` at the sites -/
theorem P_at_site (j : Fin N × 𝓛) :
    fderiv ℝ (D.P a) (a⁻¹ • D.pos a X j) (a⁻¹ • X j) ≤ -(D.c₀ / 2) * ‖a⁻¹ • X j‖ ^ 2 ∧
    ∀ v, iteratedFDeriv ℝ 2 (D.P a) (a⁻¹ • D.pos a X j) ![v, v] ≤ -(D.c₀ / 2) * ‖v‖ ^ 2 := by
  have hn := hg.node
  have ha := hg.pos
  have hai : 0 < a⁻¹ := inv_pos.2 ha
  have hper := hn.trig.periodic (𝓛 := 𝓛) (fun k hk => (hn.freq k hk).1) j.2
  have hD₁ : ∀ k ∈ D.F a, ‖k‖ ≤ max 1 D.D₀ := fun k hk => (hn.freq k hk).2.2.trans (le_max_right _ _)
  have hS0 : 0 ≤ D.C₀ * (D.t a)⁻¹ ^ D.J := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hn.coeff
  have hk : D.C₀ * (D.t a)⁻¹ ^ D.J * max 1 D.D₀ ^ 3 * ‖a⁻¹ • X j‖ ≤ D.c₀ / 2 := by
    refine le_trans ?_ hg.taylor
    rw [norm_smul, Real.norm_of_nonneg hai.le]
    have := hX.1 j
    gcongr
  have e : a⁻¹ • D.pos a X j = (D.w' a j.1 + a⁻¹ • X j) + (j.2 : V) := by
    rw [inv_smul_pos ha.ne']; abel
  have hfun : (fun y => D.P a (y + (j.2 : V))) = D.P a := funext hper
  constructor
  · have h1 := hn.trig.grad_near hn.coeff (le_max_left _ _) hD₁ (hn.hess j.1) (fderiv_P_eq_zero hn j.1) hk
    have h2 : fderiv ℝ (D.P a) (a⁻¹ • D.pos a X j) = fderiv ℝ (D.P a) (D.w' a j.1 + a⁻¹ • X j) := by
      rw [e, ← fderiv_comp_add_right (f := D.P a), hfun]
    rwa [h2]
  · intro v
    have h1 := hn.trig.hess_near hn.coeff (le_max_left _ _) hD₁ (hn.hess j.1) hk v
    have h2 : iteratedFDeriv ℝ 2 (D.P a) (a⁻¹ • D.pos a X j) = iteratedFDeriv ℝ 2 (D.P a) (D.w' a j.1 + a⁻¹ • X j) := by
      rw [e, ← iteratedFDeriv_comp_add_right (f := D.P a) 2 (j.2 : V), hfun]
    rwa [h2]

include hD hg hX in
/-- the gradient points inward when the motion has length `r` -/
theorem inward {j : Fin N × 𝓛} (hj : j ∈ D.sites a) (hr : ‖X j‖ = D.r a) :
    fderiv ℝ (D.ratio a X) (D.pos a X j) (X j) < 0 := by
  have ha := hg.pos
  have hl := l_pos (D := D) a
  have hrp := r_pos (D := D) a
  have h1 := (ratio_sub_main hD hg hX (norm_pos_lt hg hX hj).le (X j)).1
  rw [fderiv_main hg.node, hr] at h1
  have h2 := (P_at_site hg hX j).1
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 hg.lt_one.le
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hr] at h2
  have h3 : D.r a ^ 2 ≤ (a⁻¹ * D.r a) ^ 2 := by
    gcongr; exact le_mul_of_one_le_left hrp.le hai
  have hc : 0 < D.c₀ := hD.c₀_pos
  have h4 : fderiv ℝ (D.P a) (a⁻¹ • D.pos a X j) (a⁻¹ • X j) ≤ -(D.c₀ / 2) * D.r a ^ 2 := by nlinarith
  have h5 := (abs_le.1 h1).2
  have h6 : D.l a * fderiv ℝ (D.P a) (a⁻¹ • D.pos a X j) (a⁻¹ • X j) ≤ D.l a * (-(D.c₀ / 2) * D.r a ^ 2) := by gcongr
  have h7 : D.l a * D.r a ^ 2 * (D.r a - D.c₀ / 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith [hg.r_lt])
  nlinarith

include hD hg hX in
/-- the Hessian at the sites is negative definite -/
theorem hess_site {j : Fin N × 𝓛} (hj : j ∈ D.sites a) (v : V) : iteratedFDeriv ℝ 2 (D.ratio a X) (D.pos a X j) ![v, v] ≤
    -(D.l a * (D.c₀ / 2 - D.r a)) * ‖v‖ ^ 2 := by
  have ha := hg.pos
  have hl := l_pos (D := D) a
  have hrp := r_pos (D := D) a
  have h1 := (abs_le.1 (ratio_sub_main hD hg hX (norm_pos_lt hg hX hj).le v).2).2
  rw [hess_main hg.node] at h1
  have h2 := (P_at_site hg hX j).2 (a⁻¹ • v)
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 hg.lt_one.le
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h2
  have h3 : ‖v‖ ^ 2 ≤ (a⁻¹ * ‖v‖) ^ 2 := by
    gcongr; exact le_mul_of_one_le_left (norm_nonneg _) hai
  have hc : 0 < D.c₀ := hD.c₀_pos
  have h4 : iteratedFDeriv ℝ 2 (D.P a) (a⁻¹ • D.pos a X j) ![a⁻¹ • v, a⁻¹ • v] ≤ -(D.c₀ / 2) * ‖v‖ ^ 2 := by nlinarith
  have h6 := mul_le_mul_of_nonneg_left h4 hl.le
  have h7 : D.r a ^ 2 ≤ D.r a := by nlinarith [hg.r_le]
  have h8 : D.l a * D.r a ^ 2 * ‖v‖ ^ 2 ≤ D.l a * D.r a * ‖v‖ ^ 2 := by gcongr
  nlinarith

/-! ### continuity in the motions -/

open Classical in
/-- motions of the retained sites, continued by zero -/
def extend (D : ArraySpec V 𝓛 κ N) (a : ℝ) (X : D.sites a → V) (j : Fin N × 𝓛) : V :=
  if h : j ∈ D.sites a then X ⟨j, h⟩ else 0

omit [FiniteDimensional ℝ V] [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem extend_mem (X : D.sites a → V) (j : D.sites a) : D.extend a X j = X j := by simp [extend]

theorem isMotion_extend {X : D.sites a → V} (h : ∀ j, ‖X j‖ ≤ D.r a) : D.IsMotion a (D.extend a X) := by
  refine ⟨fun j => ?_, fun j hj => by simp [extend, hj]⟩
  by_cases hj : j ∈ D.sites a
  · rw [extend, dite_eq_left hj]; exact h _
  · rw [extend, dite_eq_right hj, norm_zero]; exact (r_pos a).le

omit [FiniteDimensional ℝ V] [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem continuous_extend (j : Fin N × 𝓛) : Continuous fun X : D.sites a → V => D.extend a X j := by
  by_cases hj : j ∈ D.sites a
  · simp only [extend, dite_eq_left hj]; exact continuous_apply _
  · simp only [extend, dite_eq_right hj]; exact continuous_const

include hD hg in
/-- the quotient depends continuously on the motions -/
theorem continuous_ratio (z : V) :
    Continuous fun X : {X : D.sites a → V // ∀ j, ‖X j‖ ≤ D.r a} => D.ratio a (D.extend a X.1) z := by
  have := hD.finite
  obtain ⟨k₀⟩ := nonempty_index hD
  have ha := hg.pos
  have hX : ∀ X : {X : D.sites a → V // ∀ j, ‖X j‖ ≤ D.r a}, D.IsMotion a (D.extend a X.1) := fun X => isMotion_extend X.2
  have he : ∀ j, Continuous fun X : {X : D.sites a → V // ∀ j, ‖X j‖ ≤ D.r a} => D.extend a X.1 j := fun j =>
    (continuous_extend j).comp continuous_subtypeVal
  have hn := cellSize_pos hD.one_le_Cn hD.B₀_pos ha
  have hz : ∀ p, Continuous fun X : {X : D.sites a → V // ∀ j, ‖X j‖ ≤ D.r a} =>
      nodePos D.b (cellSize D.Cn D.B₀ a) a (D.w' a) (D.extend a X.1) p := fun p => continuous_const.add (he _)
  have hT0 : 0 < period D.Cn D.B₀ a := by linarith [hg.per]
  have hq := nodeShare_nonneg (κ := κ) (n := cellSize D.Cn D.B₀ a) hD.cubature.pos
  have hq1 := sum_nodeShare (κ := κ) hn hD.cubature.sum_one
  have hϑ := continuous_band_param (𝓛 := 𝓛) hD.band hD.meas hD.phase hq hq1 hT0 (div_pos hD.ϑ_pos ha) hg.perϑ hz
  have hcorr := continuous_corr_param (𝓛 := 𝓛) hD.band hD.meas hD.phase hq hq1 hT0 (div_pos hD.δ_pos ha) hg.perδ hz (D.F a)
    (D.c a) (fun l => a⁻¹ • D.Ai l)
  have huc := (analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier).1.continuous
  have hρ : ∀ y, Continuous fun X : {X : D.sites a → V // ∀ j, ‖X j‖ ≤ D.r a} => D.ρX a (D.extend a X.1) y := fun y => by
    refine continuous_finsetSum _ fun j _ => ?_
    have h1 : Continuous fun X : {X : D.sites a → V // ∀ j, ‖X j‖ ≤ D.r a} => nodeSite a (D.w' a) (D.extend a X.1) j :=
      continuous_const.add (he j)
    exact (continuous_const.mul (huc.comp h1)).mul (continuous_gauss.comp (continuous_const.sub h1))
  have hm : 0 < D.mass a k₀ * D.cu := mul_pos (siteMass_pos ha (hD.cubature.pos k₀)) hD.cu_pos
  have hpos : ∀ (X : {X : D.sites a → V // ∀ j, ‖X j‖ ≤ D.r a}) y, 0 < D.ρX a (D.extend a X.1) y := fun X y =>
    lt_of_lt_of_le (mul_pos hm (Real.exp_pos _)) (hg.low _ (hX X) k₀ y)
  refine Continuous.div ?_ (hρ _) fun X => (hpos X _).ne'
  refine continuous_heat_truncFactor hD.α_nonneg hD.α_lt_one hD.norm_A
    (c := fun X : {X : D.sites a → V // ∀ j, ‖X j‖ ≤ D.r a} => D.cX a (D.extend a X.1))
    (κ := fun X => D.κX a (D.extend a X.1)) (ρ := fun X => D.ρX a (D.extend a X.1)) (C := D.U + 1)
    (R := D.B₀ / a) (m := D.mass a k₀ * D.cu)
    (fun X => (hg.smooth _ (hX X)).1.continuous) (fun X => (hg.smooth _ (hX X)).2.continuous)
    (fun X => by unfold ρX famρ; exact (contDiff_siteSum (n := 0)).continuous) (fun w => (hϑ w).1.add (continuous_const.mul (hcorr w)))
    (fun w => (hϑ w).2) hρ (div_pos hD.B₀_pos ha).le hm (fun X w => (hg.bounds _ (hX X) w).1.2)
    (fun X w => (hg.bounds _ (hX X) w).2.2) (fun X y => hg.low _ (hX X) k₀ y) _

include hD hg in
/-- a uniform bound of the second derivatives of the quotient -/
theorem hess_ratio_le : ∃ C, ∀ X, D.IsMotion a X → ∀ z ∈ Metric.ball (0 : V) (D.B₀ / a + 1),
    ‖iteratedFDeriv ℝ 2 (D.ratio a X) z‖ ≤ C := by
  have hn := hg.node
  have ha := hg.pos
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 hg.lt_one.le
  have hD₁ : ∀ k ∈ D.F a, ‖k‖ ≤ max 1 D.D₀ := fun k hk => (hn.freq k hk).2.2.trans (le_max_right _ _)
  set S := D.C₀ * (D.t a)⁻¹ ^ D.J
  refine ⟨D.l a * D.r a ^ 2 + (1 + |D.l a| * (S * max 1 D.D₀ ^ 2 * a⁻¹ ^ 2)), fun X hX z hz => ?_⟩
  have hPd := contDiff_P hn
  have h1 := (hg.res X hX).2 z (mem_ball_zero_iff.1 hz).le
  have h2 : JetLe 2 (fun z => D.P a ((a⁻¹ • ContinuousLinearMap.id ℝ V) z)) z (S * max 1 D.D₀ ^ 2 * a⁻¹ ^ 2) :=
    (hn.trig.jetLe hn.coeff (le_max_left _ _) hD₁ 2 _).comp_clm (a⁻¹ • ContinuousLinearMap.id ℝ V) hai (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le) hPd
  have c2 : ContDiff ℝ ∞ (fun z => D.P a ((a⁻¹ • ContinuousLinearMap.id ℝ V) z)) :=
    hPd.comp (a⁻¹ • ContinuousLinearMap.id ℝ V).contDiff
  have h3 : JetLe 2 (fun _ : V => (1 : ℝ)) z 1 := fun j _ => by
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero]; simp
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp
  have c1 : ContDiff ℝ ∞ (fun z => factorRatio D.A (D.cX a X) (D.κX a X) (D.ρX a X) z - 1 - D.l a * D.P a (a⁻¹ • z)) :=
    ((contDiff_ratio hD hg hX).sub contDiff_const).sub (contDiff_const.mul c2)
  have h4 := h1.add (h3.add (h2.const_mul (D.l a) c2) contDiff_const (contDiff_const.mul c2)) c1
    (contDiff_const.add (contDiff_const.mul c2))
  have e : (fun z => (factorRatio D.A (D.cX a X) (D.κX a X) (D.ρX a X) z - 1 - D.l a * D.P a (a⁻¹ • z)) +
      (1 + D.l a * D.P a ((a⁻¹ • ContinuousLinearMap.id ℝ V) z))) = D.ratio a X := by
    funext z
    simp only [smul_apply, ContinuousLinearMap.id_apply, ratio]; ring
  rw [e] at h4
  exact h4 2 le_rfl

include hD hg in
/-- there are motions with all sites at strict critical points of the quotient -/
theorem exists_critical : ∃ X, D.IsMotion a X ∧ ∀ j ∈ D.sites a, fderiv ℝ (D.ratio a X) (D.pos a X j) = 0 ∧
    ∀ v, iteratedFDeriv ℝ 2 (D.ratio a X) (D.pos a X j) ![v, v] ≤ -(D.l a * (D.c₀ / 2 - D.r a)) * ‖v‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hess_ratio_le hD hg
  let G : (D.sites a → V) → D.sites a → V := fun X j =>
    (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (D.ratio a (D.extend a X)) (D.pos a (D.extend a X) j))
  have hG : ∀ X j v, ⟪G X j, v⟫ = fderiv ℝ (D.ratio a (D.extend a X)) (D.pos a (D.extend a X) j) v := fun X j v =>
    InnerProductSpace.toDual_symm_apply
  have hcont : ContinuousOn G {X | ∀ j, ‖X j‖ ≤ D.r a} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_pi fun j => (InnerProductSpace.toDual ℝ V).symm.continuous.comp ?_
    refine continuous_fderiv_param (Y := {X : D.sites a → V // ∀ j, ‖X j‖ ≤ D.r a})
      (R := fun X => D.ratio a (D.extend a X.1)) (x := fun X => D.pos a (D.extend a X.1) j)
      (Metric.isOpen_ball (x := (0 : V)) (ε := D.B₀ / a + 1)) (C := C)
      (fun X => (contDiff_ratio hD hg (isMotion_extend X.2)).of_le (le_infty 2))
      (fun X => hC _ (isMotion_extend X.2)) (fun z _ => continuous_ratio hD hg z) ?_ fun X => ?_
    · exact continuous_const.add ((continuous_extend _).comp continuous_subtypeVal)
    · exact mem_ball_zero_iff.2 (norm_pos_lt hg (isMotion_extend X.2) j.2)
  obtain ⟨X, hX, h0⟩ := exists_zero_of_inward (r_pos (D := D) a) hcont fun X hX j hj => by
    have h1 := inward hD hg (isMotion_extend hX) j.2 (by rwa [extend_mem])
    rw [extend_mem] at h1
    rw [hG]; exact h1
  refine ⟨D.extend a X, isMotion_extend hX, fun j hj => ⟨?_, hess_site hD hg (isMotion_extend hX) hj⟩⟩
  have h1 : G X ⟨j, hj⟩ = 0 := congrFun h0 _
  exact (InnerProductSpace.toDual ℝ V).symm.injective (by rw [map_zero]; exact h1)
end ArraySpec
end SGF
