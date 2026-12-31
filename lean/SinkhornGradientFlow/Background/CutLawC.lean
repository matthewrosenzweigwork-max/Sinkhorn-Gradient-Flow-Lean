module
public import SinkhornGradientFlow.Background.CutRowPair
public import SinkhornGradientFlow.Background.CutSumsC
import SinkhornGradientFlow.Background.RiemannFamily
import SinkhornGradientFlow.Background.CutOmit
import SinkhornGradientFlow.Strip.Nonzero
import SinkhornGradientFlow.Background.CutMotion
import SinkhornGradientFlow.Flow.MeanDivergence

/-! # The first law of the array and its limit

Manuscript, l. 6664-6680 (N143). The limits are uniform in the motions: they are limits along the filter of the pairs `(a, X)` with `a → 0+` and
`X` a motion for `a`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- **l. 6664–6667**: `ρ_X` is the restriction of an entire function -/
theorem array_entire (hF : Full D ϑ χ) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∃ Φ : (Fin d → ℂ) → ℂ, Differentiable ℂ Φ ∧ ∀ y : E d, Φ (fun i => (y i : ℂ)) = D.ρ a X y := by
  obtain hD := hF.ok
  filter_upwards [hD.entire_sums] with a h X hX
  obtain ⟨h1, h2⟩ := (h X hX).1
  refine ⟨fun v => Cut.sumC (D.mass a) (D.pos a X) D.u (WithLp.toLp 2 v), h1.comp (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin d => ℂ).symm.differentiable, fun y => ?_⟩
  rw [← h2 y]; rfl

/-! ### Riemann sums, uniformly in the motions -/

/-- the pairs `(a, X)` with `a → 0+` -/
@[expose] def Data.motions (D : Data d N) : Filter (ℝ × (Fin N × D.𝓛 → E d)) := comap Prod.fst (𝓝[>] 0) ⊓ 𝓟 {q | D.IsMotion q.1 q.2}

theorem eventually_motions {p : ℝ × (Fin N × D.𝓛 → E d) → Prop} : (∀ᶠ q in D.motions, p q) ↔ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → p (a, X) := by
  rw [Data.motions, eventually_inf_principal, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun a => ⟨fun h X hX => h (a, X) rfl hX, fun h q hq hX => ?_⟩)
  obtain ⟨a', X⟩ := q
  obtain rfl : a' = a := hq
  exact h X hX

theorem siteMass_eq_mass (a : ℝ) (j : Fin N × D.𝓛) : siteMass D.𝓛 a (D.om j.1) = gaussConst (E d) * D.mass a j := by
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h : (2 * Real.pi) ^ (-(d : ℝ) / 2) = (√(2 * Real.pi) ^ d)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hπ, ← Real.rpow_neg hπ]; congr 1; ring
  rw [siteMass, latticeMass, Data.mass, gaussConst, finrank_euclideanSpace_fin, h, div_pow]; ring

/-- the sums over the retained sites converge to the integral, uniformly in the motions -/
theorem Data.OK.riemann (hD : D.OK) {G : ℝ × (Fin N × D.𝓛 → E d) → E d → ℝ} {G₀ : E d → ℝ}
    (hG : ∀ z, Tendsto (fun q : (ℝ × (Fin N × D.𝓛 → E d)) × E d => G q.1 q.2) (D.motions ×ˢ 𝓝 z) (𝓝 (G₀ z))) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hb : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ z, |G (a, X) z| ≤ C * Real.exp (-(c * ‖z‖ ^ 2))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → |D.SR a X (G (a, X)) - ∫ z, G₀ z| ≤ η := by
  classical
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW, hsc⟩ := hD.exists_scale
  have := ZLattice.module_free ℝ D.𝓛
  have := ZLattice.module_finite ℝ D.𝓛
  have hcg := gaussConst_pos (V := E d)
  have : D.motions.IsCountablyGenerated := by unfold Data.motions; infer_instance
  have h1 := tendsto_riemann_family (Module.Free.chooseBasis ℤ D.𝓛) (L := D.motions) (a := fun q => q.1) (w' := fun q => D.wt (D.t q.1)) (X := fun q => q.2)
    (S := fun q => if h : 0 < q.1 then (hD.finite_ret h).toFinset else ∅) (W := W) (B₀ := D.B₀) (tendsto_comap.mono_left inf_le_left)
    (eventually_motions.2 (hsc.mono fun a h X _ => h.2.2.2.2.1)) (eventually_motions.2 (hsc.mono fun a h X hX => h.2.2.2.2.2 X hX)) hD.B₀_pos
    (eventually_motions.2 (hsc.mono fun a h X hX j hj => ?_)) hG hC hc (eventually_motions.2 hb) (om := D.om) hD.cubature.sum_one
  · have h2 := (h1.const_mul (gaussConst (E d))⁻¹)
    rw [inv_mul_cancel_left₀ hcg.ne'] at h2
    refine (eventually_motions.1 ((Metric.tendsto_nhds.1 h2 η hη).mono fun q hq => hq.le) |>.and self_mem_nhdsWithin).mono ?_
    rintro a ⟨h3, ha : 0 < a⟩ X hX
    have h4 := h3 X hX
    rw [Real.dist_eq, dite_eq_left ha, Finset.mul_sum] at h4
    rw [hD.SR_eq_sum ha]
    refine (le_of_eq ?_).trans h4
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [siteMass_eq_mass, mul_assoc, inv_mul_cancel_left₀ hcg.ne']; rfl
  · rw [dite_eq_left h.1, Set.Finite.mem_toFinset]
    exact fun i => (PiLp.norm_apply_le (D.pos0 a j) i).trans hj

/-- **l. 6682–6683**: by (trace) a strict finite equilibrium has the larger total variance; no Gaussian assumption is needed for this half -/
theorem totalVar_lt_of_strict [NeZero d] {ε : Coeff} {p s : PTwo (E d)} (hp : HasGaussianMoment p.meas) (h : HasStrictEquilibrium ε p s) :
    totalVar p < totalVar s := by
  obtain ⟨n, z, c, κ, hz⟩ := h
  have hae : ∀ {P : E d → Prop}, (∀ i, P (z i)) → ∀ᵐ x ∂s.meas, P x := fun {P} hP => by
    rw [hz.law, ae_finsetSum_measure_iff]
    intro i _
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]
    exact hP i
  have hst : IsStationary ε s p := (isStationary_iff ε hp).2 (hae hz.zero)
  have h3 := hst.integral_divergence_eq hp
  have h4 : ∀ᵐ x ∂s.meas, divergence (velocity ε s p) x ≤ -κ * d := hae fun i => by
    rw [divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
    calc _ ≤ ∑ _j : Fin d, -κ * (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          have h5 := hz.strict i (EuclideanSpace.basisFun (Fin d) ℝ j)
          rw [OrthonormalBasis.norm_eq_one, one_pow, real_inner_comm] at h5
          exact h5
      _ = _ := by simp; ring
  have h5 : ∫ x, divergence (velocity ε s p) x ∂s.meas ≤ -κ * d := by
    simpa using integral_mono_ae (integral_divergence_velocity ε s hp).1 (integrable_const _) h4
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h7 := mul_pos hz.rate_pos hd
  have h8 := ε.2
  nlinarith

/-! ### the density of the first law -/

theorem Full.sup_α (hF : Full D ϑ χ) : 0 ≤ (⨆ i, D.α i) ∧ (⨆ i, D.α i) < 1 ∧ (∀ i, D.α i ≤ ⨆ i, D.α i) ∧ ∀ x, ‖D.Az x‖ ≤ (⨆ i, D.α i) * ‖x‖ := by
  have hD := hF.ok
  have : Nonempty (Fin d) := ⟨⟨0, hF.dim⟩⟩
  obtain ⟨i₀, h0⟩ := exists_eq_ciSup_of_finite (f := D.α)
  have h1 : 0 ≤ ⨆ i, D.α i := h0 ▸ (hD.α_mem i₀).1.le
  have h2 (i) : D.α i ≤ ⨆ i, D.α i := le_ciSup (Set.finite_range _).bddAbove i
  exact ⟨h1, h0 ▸ (hD.α_mem i₀).2, h2, fun x => norm_dg_le h1 (fun i => by rw [abs_of_pos (hD.α_mem i).1]; exact h2 i) x⟩

/-- the integrand of l. 6669-6671 -/
@[expose] def Data.env (D : Data d N) (v : E d → ℝ) (z : E d) : ℝ := g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * v (D.Az z)

/-- the Gaussian envelope at every point -/
theorem env_le (hF : Full D ϑ χ) {U V : ℝ} (hU : ∀ z, |D.u z| ≤ U) {v : E d → ℝ} (hv : ∀ z, |v z| ≤ V) (z : E d) :
    |D.env v z| ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * U * V * Real.exp (-((1 - (⨆ i, D.α i) ^ 2) * ‖z‖ ^ 2 / 2)) := by
  obtain ⟨h0, h1, -, hA⟩ := hF.sup_α
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hv 0)
  have h2 : g z * Real.exp (‖D.Az z‖ ^ 2 / 2) ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-((1 - (⨆ i, D.α i) ^ 2) * ‖z‖ ^ 2 / 2)) := by
    rw [g, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have := pow_le_pow_left₀ (norm_nonneg _) (hA z) 2
    rw [mul_pow] at this
    linarith
  rw [Data.env, abs_mul, abs_mul, abs_of_pos (mul_pos (g_pos z) (Real.exp_pos _))]
  calc _ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-((1 - (⨆ i, D.α i) ^ 2) * ‖z‖ ^ 2 / 2)) * U * V := by gcongr; exacts [hU z, hv _]
    _ = _ := by ring

/-- `ρ_R(A z) → (H u)(A z)` uniformly on the box and in the motions -/
theorem box_limit (hF : Full D ϑ χ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ z ∈ D.box a, |D.ρR a X (D.Az z) - heat 1 D.u (D.Az z)| ≤ η := by
  have hD := hF.ok
  obtain ⟨h0, h1, h2, -⟩ := hF.sup_α
  set α' := ⨆ i, D.α i
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW, hsc⟩ := hD.exists_scale
  obtain ⟨cu, U, hcu, hu, hU⟩ := hD.exists_u_bound
  obtain ⟨ν, θ, K, hrep⟩ := hD.exists_rep
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  obtain ⟨C, c, hC, hc, h⟩ := Cut.omitted_sites (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W 0
  have hR : Tendsto (fun a => (1 - α') * D.R a - 2) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_inv_nhdsGT_zero.const_mul_atTop hD.B₀_pos).const_mul_atTop (sub_pos.2 h1))
  have l1 : Tendsto (fun a => U * (C * Real.exp (-(c * ((1 - α') * D.R a - 2) ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun a => Real.exp (-(c * ((1 - α') * D.R a - 2) ^ 2))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (((tendsto_pow_atTop two_ne_zero).comp hR).const_mul_atTop hc)
    simpa using (h1.const_mul C).const_mul U
  filter_upwards [hsc, hD.summable_weight, hR.eventually_ge_atTop 0, l1.eventually_le_const (half_pos hη),
    hD.exists_real_limit hF.symϑ K (ν.real univ) U (half_pos hη)] with a ⟨ha, ha1, hr, _, hw, hXa⟩ hs h3 h4 h5 X hX z hz
  have h6 (j) (hj : j ∈ (D.ret a)ᶜ) : (1 - α') * D.R a - 2 ≤ ‖D.Az z - D.pos a X j‖ := by
    obtain ⟨i, hi⟩ : ∃ i, D.R a < |D.pos0 a j i| := by
      by_contra! h5; exact hj h5
    have k1 : |(D.Az z - D.pos0 a j) i| ≤ ‖D.Az z - D.pos0 a j‖ := PiLp.norm_apply_le (D.Az z - D.pos0 a j) i
    have k2 : D.pos a X j = D.pos0 a j := by rw [Data.pos, hX.2 j hj, add_zero]
    have k3 : |D.Az z i| ≤ α' * (D.R a + 2 * D.r a) := by
      rw [Data.Az, dg_apply, abs_mul, abs_of_pos (hD.α_mem i).1]
      exact mul_le_mul (h2 i) (hz i) (abs_nonneg _) h0
    have k4 : |D.pos0 a j i| - |D.Az z i| ≤ |(D.Az z - D.pos0 a j) i| := by
      rw [PiLp.sub_apply, abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    have k5 : α' * (2 * D.r a) ≤ 1 * (2 * 1) := by
      have := D.r_pos a; gcongr; exact hr.trans ha1
    rw [k2]; linarith
  have h7 := (h (D.wt (D.t a)) a X hw ha ha1 (hXa X hX) (D.ret a)ᶜ D.u U _ (D.Az z) hU h3 h6 0 le_rfl).2.2
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h7
  have h8 := (Cut.summable_sites (hD.mass_nonneg ha.le) (hs X hX (D.Az z)) hU).tsum_subtype_add_tsum_subtype_compl (D.ret a)
  have h9 := h5 X hX ν θ D.u hrep le_rfl hU (D.Az z)
  rw [← h8] at h9
  have key : ∀ r o H : ℝ, |r + o - H| ≤ η / 2 → |o| ≤ η / 2 → |r - H| ≤ η := fun r o H k1 k2 => by
    rw [abs_le] at *; constructor <;> linarith
  exact key _ _ _ h9 (h7.trans h4)

/-- the exponent of the envelope -/
theorem Full.exp_pos (hF : Full D ϑ χ) : 0 < (1 - (⨆ i, D.α i) ^ 2) / 2 := by
  obtain ⟨h0, h1, -⟩ := hF.sup_α
  nlinarith

/-- the limit of the integrand along the motions, locally uniformly in `z` -/
theorem tendsto_env (hF : Full D ϑ χ) (z : E d) :
    Tendsto (fun q : (ℝ × (Fin N × D.𝓛 → E d)) × E d => D.env (D.ρR q.1.1 q.1.2) q.2) (D.motions ×ˢ 𝓝 z) (𝓝 (D.env (heat 1 D.u) z)) := by
  have hD := hF.ok
  obtain ⟨cu, -, ⟨U, hU⟩, -⟩ := Strip.exists_entire_of_isFactor hD.factor
  have hH : Continuous (heat 1 D.u) := by
    have h : heat 1 D.u = fun x => (Strip.heatC D.u (toC x)).re := funext fun x => by rw [Strip.heatC_toC, Complex.ofReal_re]
    rw [h]; exact Complex.continuous_re.comp ((Strip.differentiable_heatC cu hU).continuous.comp continuous_toC)
  have hA : Continuous D.Az := (dgL D.α).continuous
  have hg := Cut.continuous_g (d := d)
  have t2 : Tendsto (fun q : (ℝ × (Fin N × D.𝓛 → E d)) × E d => q.2) (D.motions ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have h1 : Tendsto (fun q : (ℝ × (Fin N × D.𝓛 → E d)) × E d => D.ρR q.1.1 q.1.2 (D.Az q.2) - heat 1 D.u (D.Az q.2)) (D.motions ×ˢ 𝓝 z) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    have hR : Tendsto D.R (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.const_mul_atTop hD.B₀_pos
    have e1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ y, ‖y‖ ≤ ‖z‖ + 1 → |D.ρR a X (D.Az y) - heat 1 D.u (D.Az y)| ≤ η / 2 := by
      filter_upwards [box_limit hF (half_pos hη), hR.eventually_ge_atTop (‖z‖ + 1)] with a h2 h3 X hX y hy
      have := D.r_pos a
      exact h2 X hX y fun i => (PiLp.norm_apply_le y i).trans (by linarith)
    have e2 : ∀ᶠ y in 𝓝 z, ‖y‖ ≤ ‖z‖ + 1 := continuous_norm.continuousAt.eventually_le_const (lt_add_one _)
    refine ((eventually_motions (p := fun q => ∀ y, ‖y‖ ≤ ‖z‖ + 1 → |D.ρR q.1 q.2 (D.Az y) - heat 1 D.u (D.Az y)| ≤ η / 2)).2 e1).prod_mk e2 |>.mono fun q hq => ?_
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (hq.1 _ hq.2).trans_lt (half_lt_self hη)
  have h2 : Tendsto (fun q : (ℝ × (Fin N × D.𝓛 → E d)) × E d => D.ρR q.1.1 q.1.2 (D.Az q.2)) (D.motions ×ˢ 𝓝 z) (𝓝 (heat 1 D.u (D.Az z))) := by
    have := h1.add (((hH.comp hA).tendsto z).comp t2)
    simpa using this
  have h3 : Continuous fun z => g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z := by have := cu; fun_prop
  exact ((h3.tendsto z).comp t2).mul h2

theorem Data.OK.SR_mono (hD : D.OK) {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) {f f' : E d → ℝ} (h : ∀ z, f z ≤ f' z) : D.SR a X f ≤ D.SR a X f' := by
  rw [hD.SR_eq_sum ha, hD.SR_eq_sum ha]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (hD.mass_nonneg ha.le j)

/-- the mean of a function in the first law -/
theorem integral_first_law (hD : D.OK) (ε : Coeff) {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) {β : Measure (E d)} {s p : PTwo (E d)}
    (h : IsPair ε (D.sig ε a X) β s p) (f : E d → ℝ) : ∫ x, f x ∂s.meas = (D.SR a X fun z => D.env (D.ρR a X) z * f (D.Dz ε z)) / D.SR a X (D.env (D.ρR a X)) := by
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  have hw := hD.weight_pos ha X
  have e1 : ∀ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂(D.sig ε a X) = ∑ j : D.ret a, D.weight a X j * Real.exp (⟪x, hD.DzE ε (D.pos a X j)⟫ / ε.1) := fun x => by
    rw [hD.sig_eq, Cut.integral_sites hw]
  have e2 (F : E d → ℝ) : (∑ j : D.ret a, D.weight a X j * (D.GD a X (D.pos a X j) * F (D.pos a X j))) = D.SR a X fun z => D.env (D.ρR a X) z * F z := by
    rw [Data.SR, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hD.GD_eq_ρR, Data.weight, Data.env]; ring
  have e3 : ∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂(D.sig ε a X) ∂(D.sig ε a X) = D.SR a X (D.env (D.ρR a X)) := by
    have h3 := e2 fun _ => 1
    simp only [mul_one] at h3
    rw [← h3]
    conv_lhs => rw [hD.sig_eq]
    rw [Cut.integral_sites hw]
    exact Finset.sum_congr rfl fun j _ => by rw [← hD.sig_eq, ← hD.integral_sig (ε := ε) ha]; rfl
  have h1 := h.1
  rw [e3] at h1
  simp only [e1] at h1
  set Z := D.SR a X (D.env (D.ρR a X)) with hZ
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    have h3 := e2 fun _ => 1
    simp only [mul_one] at h3
    rw [← h3]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (by rw [hD.GD_eq ε]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Real.exp_pos _).le)
  rw [h1, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hD.sig_eq, Cut.integral_sites hw, ← e2, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Real.exp_pos _).le) hZ0), ← hD.GD_eq ε, smul_eq_mul, hD.DzE_apply]
  ring

/-- compactly supported tests -/
theorem test_limit (hD : D.OK) {f : E d → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → |D.S a X f - ∫ z, f z| ≤ η ∧ |D.SR a X f - ∫ z, f z| ≤ η := by
  obtain ⟨F, hF⟩ := hf.bounded_above_of_compact_support hs
  obtain ⟨M, hM⟩ : ∃ M, ∀ z, M < ‖z‖ → f z = 0 := by
    obtain ⟨M, h⟩ := hs.isCompact.isBounded.exists_norm_le
    exact ⟨M, fun z hz => by_contra fun h0 => (h z (subset_tsupport f h0)).not_gt hz⟩
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  have hb (z : E d) : |f z| ≤ F * Real.exp (M ^ 2) * Real.exp (-(1 * ‖z‖ ^ 2)) := by
    by_cases hz : M < ‖z‖
    · rw [hM z hz, abs_zero]; positivity
    · rw [mul_assoc, ← Real.exp_add]
      have := pow_le_pow_left₀ (norm_nonneg z) (not_lt.1 hz) 2
      exact (hF z).trans (le_mul_of_one_le_right hF0 (Real.one_le_exp (by linarith)))
  have hR : Tendsto D.R (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.const_mul_atTop hD.B₀_pos
  filter_upwards [hD.riemann (G := fun _ => f) (G₀ := f) (fun z => (hf.tendsto z).comp tendsto_snd) (by positivity) one_pos (Eventually.of_forall fun a X _ => hb) hη,
    hR.eventually_ge_atTop M] with a h1 h2 X hX
  have e : D.SR a X f = D.S a X f := by
    refine tsum_subtype_eq_of_support_subset (f := fun j => D.mass a j * f (D.pos a X j)) fun j hj => by_contra fun h3 => hj ?_
    obtain ⟨i, hi⟩ : ∃ i, D.R a < |D.pos0 a j i| := by
      by_contra! h5; exact h3 h5
    have h4 : D.pos a X j = D.pos0 a j := by rw [Data.pos, hX.2 j h3, add_zero]
    have h5 : |D.pos0 a j i| ≤ ‖D.pos0 a j‖ := PiLp.norm_apply_le (D.pos0 a j) i
    simp only [h4, hM _ (h2.trans_lt (hi.trans_le h5)), mul_zero]
  exact ⟨e ▸ h1 X hX, h1 X hX⟩

/-- a fourth moment below a Gaussian -/
theorem pow_four_mul_exp_le {c : ℝ} (hc : 0 < c) (x : ℝ) : x ^ 4 * Real.exp (-(c * x ^ 2)) ≤ 8 / c ^ 2 * Real.exp (-(c / 2 * x ^ 2)) := by
  have h := Real.pow_div_factorial_le_exp (c / 2 * x ^ 2) (by positivity) 2
  have h1 : x ^ 4 ≤ 8 / c ^ 2 * Real.exp (c / 2 * x ^ 2) := by
    calc x ^ 4 = 8 / c ^ 2 * ((c / 2 * x ^ 2) ^ 2 / (Nat.factorial 2 : ℕ)) := by simp [Nat.factorial]; field_simp; norm_num
      _ ≤ _ := by gcongr
  calc _ ≤ 8 / c ^ 2 * Real.exp (c / 2 * x ^ 2) * Real.exp (-(c * x ^ 2)) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- the second moment tails, for every function below the envelope -/
theorem tail_limit (hD : D.OK) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) {η : ℝ} (hη : 0 < η) : ∃ M : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∀ f : E d → ℝ, (∀ z, f z ≤ C * Real.exp (-(c * ‖z‖ ^ 2))) → D.SR a X (fun z => if M ≤ ‖z‖ then ‖z‖ ^ 2 * f z else 0) ≤ η := by
  have hq : Continuous fun z : E d => ‖z‖ ^ 4 * Real.exp (-(c * ‖z‖ ^ 2)) := by fun_prop
  have h1 := hD.riemann (G := fun _ z => ‖z‖ ^ 4 * Real.exp (-(c * ‖z‖ ^ 2))) (fun z => (hq.tendsto z).comp tendsto_snd) (C := 8 / c ^ 2) (by positivity) (half_pos hc)
    (Eventually.of_forall fun a X _ z => by rw [abs_of_nonneg (by positivity)]; exact pow_four_mul_exp_le hc ‖z‖) one_pos
  set I := ∫ z : E d, ‖z‖ ^ 4 * Real.exp (-(c * ‖z‖ ^ 2)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z => by positivity
  refine ⟨max 1 (C * (I + 1) / η), ?_⟩
  set M := max 1 (C * (I + 1) / η) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  filter_upwards [h1, self_mem_nhdsWithin] with a h2 (ha : 0 < a) X hX f hf
  have h3 : D.SR a X (fun z => if M ≤ ‖z‖ then ‖z‖ ^ 2 * f z else 0) ≤ D.SR a X fun z => C / M ^ 2 * (‖z‖ ^ 4 * Real.exp (-(c * ‖z‖ ^ 2))) := by
    refine hD.SR_mono ha X fun z => ?_
    split_ifs with hz
    · calc _ ≤ ‖z‖ ^ 2 * (C * Real.exp (-(c * ‖z‖ ^ 2))) := by gcongr; exact hf z
        _ = C / M ^ 2 * (M ^ 2 * ‖z‖ ^ 2 * Real.exp (-(c * ‖z‖ ^ 2))) := by field_simp
        _ ≤ C / M ^ 2 * (‖z‖ ^ 2 * ‖z‖ ^ 2 * Real.exp (-(c * ‖z‖ ^ 2))) := by gcongr
        _ = _ := by ring
    · positivity
  have h4 : (D.SR a X fun z => C / M ^ 2 * (‖z‖ ^ 4 * Real.exp (-(c * ‖z‖ ^ 2)))) = C / M ^ 2 * D.SR a X fun z => ‖z‖ ^ 4 * Real.exp (-(c * ‖z‖ ^ 2)) := by
    rw [Data.SR, Data.SR, ← tsum_mul_left]
    exact tsum_congr fun j => by ring
  have h5 := (abs_le.1 (h2 X hX)).2
  rw [h4] at h3
  refine h3.trans ?_
  calc _ ≤ C / M ^ 2 * (I + 1) := by gcongr; linarith
    _ = C * (I + 1) / M ^ 2 := by ring
    _ ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      have h6 : C * (I + 1) ≤ M * η := (div_le_iff₀ hη).1 (le_max_right _ _)
      have h7 : M * η ≤ η * M ^ 2 := by nlinarith [mul_nonneg hη.le (mul_nonneg (zero_le_one.trans hM1) (sub_nonneg.2 hM1))]
      exact h6.trans h7

/-- the envelope along the motions -/
theorem exists_env_bound (hF : Full D ϑ χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ z,
    |D.env (D.ρR a X) z| ≤ C * Real.exp (-((1 - (⨆ i, D.α i) ^ 2) / 2 * ‖z‖ ^ 2)) := by
  obtain ⟨C, hC⟩ := hF.ok.sums_facts
  obtain ⟨cu, U, hcu, hu, hU⟩ := hF.ok.exists_u_bound
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  refine ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2) * U * |C|, by positivity, hC.mono ?_⟩
  rintro a ⟨ha, m, R, hm, hR, h⟩ X hX z
  obtain ⟨-, -, h3, h4, h5⟩ := h X hX
  have h6 (y : E d) : |D.ρR a X y| ≤ |C| := by
    rw [abs_of_nonneg (le_trans (by positivity) (h3 y))]
    exact (h4 y).trans ((le_abs_self _).trans ((h5 y).trans (le_abs_self C)))
  refine (env_le hF hU h6 z).trans_eq ?_
  congr 3; ring

/-- **l. 6669–6680**: the form of `s_a`, the limit of `ρ_R(A·)` on the box, the limit of the array against compactly supported tests, the Gaussian
envelope with the second moment tails, and the limit of the normalising integral -/
theorem first_law_limit (hF : Full D ϑ χ) (ε : Coeff) :
    (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p →
      ∀ f : E d → ℝ, Continuous f → ∫ x, f x ∂s.meas = (D.SR a X fun z => g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * D.ρR a X (D.Az z) * f (D.Dz ε z)) /
        D.SR a X fun z => g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * D.ρR a X (D.Az z)) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ z ∈ D.box a, |D.ρR a X (D.Az z) - heat 1 D.u (D.Az z)| ≤ η) ∧
    (∀ f : E d → ℝ, Continuous f → HasCompactSupport f → ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
      |D.S a X f - ∫ z, f z| ≤ η ∧ |D.SR a X f - ∫ z, f z| ≤ η) ∧
    (∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ z ∈ D.box a,
      g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * D.ρR a X (D.Az z) ≤ C * Real.exp (-((1 - (⨆ i, D.α i) ^ 2) * ‖z‖ ^ 2 / 2))) ∧
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
      (D.SR a X fun z => if M ≤ ‖z‖ then ‖z‖ ^ 2 * (g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * D.ρR a X (D.Az z)) else 0) ≤ η) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
      |(D.SR a X fun z => g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * D.ρR a X (D.Az z)) -
        ∫ z, g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * heat 1 D.u (D.Az z)| ≤ η := by
  have hD := hF.ok
  have hc := hF.exp_pos
  obtain ⟨C, hC, hE⟩ := exists_env_bound hF
  refine ⟨?_, fun η hη => box_limit hF hη, fun f hf hs η hη => test_limit hD hf hs hη, ⟨C, ?_⟩, fun η hη => ?_, fun η hη => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a) X hX e he s p h f hf
    exact integral_first_law hD ε ha X h f
  · filter_upwards [hE] with a h X hX z _
    refine ((le_abs_self _).trans (h X hX z)).trans_eq ?_
    congr 3; ring
  · obtain ⟨M, hM⟩ := tail_limit hD hC hc hη
    refine ⟨M, ?_⟩
    filter_upwards [hM, hE] with a h1 h2 X hX
    exact h1 X hX _ fun z => (le_abs_self _).trans (h2 X hX z)
  · exact hD.riemann (G := fun q => D.env (D.ρR q.1 q.2)) (tendsto_env hF) hC hc hE hη

end SGF.Arr
