module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Background.ComplexDensity
import SinkhornGradientFlow.Background.Convergence
import SinkhornGradientFlow.Background.AnalyticDensity
import SinkhornGradientFlow.Background.NonGaussian
import SinkhornGradientFlow.Background.SiteInjective

/-! # Proposition 5.5 with convergence on complex boxes

Manuscript, Section 5.4 (line 6134) and Section 5.7 (lines 7825 to 7868): one family `p_a, s_a, v_a` with all conclusions of
Proposition 5.5 whose densities extend holomorphically past every compact set where the extension of `H u` does not
vanish, and converge there uniformly to the extension of the background density. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ}

/-- `w = D⁻¹ z` at complex points, for `D = diag √(ε α_i)` -/
def coordC (ε : Coeff) (α : Fin d → ℝ) (z : CE d) : CE d := WithLp.toLp 2 fun i => z i / ((√(ε.1 * α i) : ℝ) : ℂ)

/-- the extension of the background density without its constant: `e^{-∑ λ_i z_i²/2} 𝒰(D⁻¹z) ℋ(A D⁻¹z)` -/
def backgroundC (ε : Coeff) (lam α : Fin d → ℝ) (𝒰 ℋ : CE d → ℂ) (z : CE d) : ℂ :=
  Complex.exp (-(∑ i, (lam i : ℂ) * z i ^ 2) / 2) * (𝒰 (coordC ε α z) * ℋ (scaleC α (coordC ε α z)))

variable {ε : Coeff} {lam α : Fin d → ℝ}

theorem coordC_eq : coordC ε α = scaleC fun i => (√(ε.1 * α i))⁻¹ := by
  funext z; ext i; simp [coordC, scaleC, div_eq_inv_mul]

theorem coordC_toC (x : E d) : coordC ε α (toC x) = toC (rootInv ε α x) := by rw [coordC_eq, scaleC_toC]; rfl

theorem backgroundC_eq (hα : ∀ i, 0 < α i ∧ α i < 1) (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) (𝒰 ℋ : CE d → ℂ)
    (z : CE d) : backgroundC ε lam α 𝒰 ℋ z = backDensC α 𝒰 ℋ (coordC ε α z) := by
  rw [backgroundC, backDensC, gaussC, ← Complex.exp_add]
  congr 2
  rw [← sub_eq_neg_add, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : 0 < ε.1 * α i := mul_pos ε.2 (hα i).1
  have h2 : ((√(ε.1 * α i) : ℝ) : ℂ) ^ 2 = ((ε.1 * α i : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt h1.le]
  have h3 : (lam i : ℂ) = ((1 - α i ^ 2 : ℝ) : ℂ) / ((ε.1 * α i : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div]
    congr 1
    have h4 := hlam i
    have h5 := (hα i).1.ne'
    have h6 := ε.2.ne'
    rw [eq_div_iff h5] at h4
    rw [eq_div_iff h1.ne', ← h4]; ring
  simp only [coordC, scaleC]
  rw [mul_pow, div_pow, h2, h3]; push_cast; ring

/-- **Proposition 5.5 with convergence on complex boxes**. One family with the conclusions of Proposition 5.5; `g a` is the
density of `p a`, `c` the constant of the density of `b`, and `𝒰`, `ℋ` are the entire extensions of `u` and `H u`. -/
theorem background_complex [NeZero d] (ε : Coeff) {lam α : Fin d → ℝ} (hα : ∀ i, 0 < α i ∧ α i < 1)
    (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) {u : E d → ℝ} (hu : IsFactor u) {b : PTwo (E d)}
    (hb : IsBackground ε lam α u b) (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
    {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False)
    (hrange : ∀ i, n₀ / α i ^ 2 < M) :
    ∃ (p s : ℝ → PTwo (E d)) (v g : ℝ → E d → ℝ) (c : ℝ),
      ((∀ᶠ a in 𝓝[>] 0, ¬ IsGaussian (p a).meas ∧
        HasAnalyticDensity (p a).meas ∧ HasStrictEquilibrium ε (p a) (s a) ∧ HasLogRatio (p a) b (v a)) ∧
      (∀ j : ℕ, ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0, ∀ x, ‖iteratedFDeriv ℝ j (v a) x‖ ≤ δ) ∧
      Tendsto s (𝓝[>] 0) (𝓝 b)) ∧
      (∀ᶠ a in 𝓝[>] 0, AnalyticOnNhd ℝ (g a) univ ∧ (∀ x, 0 < g a x) ∧
        (p a).meas = volume.withDensity fun x => ENNReal.ofReal (g a x)) ∧
      ∀ 𝒰 ℋ : CE d → ℂ, Differentiable ℂ 𝒰 → Differentiable ℂ ℋ → (∀ w : E d, 𝒰 (toC w) = (u w : ℝ)) →
        (∀ w : E d, ℋ (toC w) = (heat 1 u w : ℝ)) →
        (∃ gb : E d → ℝ, (∀ x, 0 < gb x) ∧ (b.meas = volume.withDensity fun x => ENNReal.ofReal (gb x)) ∧
          ∀ x, (gb x : ℂ) = c * backgroundC ε lam α 𝒰 ℋ (toC x)) ∧
        ∀ K : Set (CE d), IsCompact K → (∀ z ∈ K, ℋ (scaleC α (coordC ε α z)) ≠ 0) → ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0,
          ∃ (W : Set (CE d)) (F : CE d → ℂ), IsOpen W ∧ K ⊆ W ∧ DifferentiableOn ℂ F W ∧
            (∀ x : E d, F (toC x) = (g a x : ℝ)) ∧ ∀ z ∈ K, ‖F z - c * backgroundC ε lam α 𝒰 ℋ z‖ ≤ δ := by
  obtain ⟨N, D, hD, hA, hDu⟩ := exists_spec hα hu 𝓛 hcub hrange
  have := hD.finite
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  -- the background law in the coordinate `w`
  have hua := analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier
  have hH : ∀ w, 0 < heat 1 D.u w := fun w =>
    hD.cu_pos.trans_le (heat_mem_Icc hua.1.continuous hD.cu_le hD.le_U w).1
  subst hDu
  obtain ⟨K, hK, hbK⟩ := exists_background_eq (u := D.u) hα hlam (ArraySpec.u_pos hD) hua.1.continuous hH
    hua.2.continuous hb
  rw [← hA] at hbK
  have hTT := rootMap_rootInv (ε := ε) hα
  have hTT' := rootInv_rootMap (ε := ε) hα
  have hT : ∀ z w, ⟪rootMap ε α z, rootMap ε α w⟫ = ε.1 * ⟪D.A z, w⟫ := by rw [hA]; exact inner_rootMap hα
  obtain ⟨K₁, hK₁, hvol⟩ := exists_volume_eq_map (T := rootMap ε α) (T' := rootInv ε α) hTT
  have hmap : ∀ {f : E d → ℝ}, Continuous f → (volume.withDensity fun w => ENNReal.ofReal (f w)).map (rootMap ε α) =
      volume.withDensity fun x => ENNReal.ofReal (K₁⁻¹ * f (rootInv ε α x)) := fun {f} hf => by
    rw [hvol (fun x => K₁⁻¹ * f (rootInv ε α x)) (by fun_prop)]
    congr 2; funext w
    rw [hTT', mul_inv_cancel_left₀ hK₁.ne']
  -- the two laws at each small scale
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ t : (Fin N × 𝓛 → E d) × PTwo (E d) × PTwo (E d), D.IsMotion a t.1 ∧
      HasStrictEquilibrium ε t.2.1 t.2.2 ∧
      t.2.2.meas = ∑ j ∈ D.sites a, ENNReal.ofReal (D.mass a j.1 * D.wt a t.1 (D.pos a t.1 j) / D.Zn a t.1) •
        Measure.dirac (rootMap ε α (D.pos a t.1 j)) ∧
      t.2.1.meas = (volume.withDensity fun w => ENNReal.ofReal (D.pd a t.1 w / D.Zn a t.1)).map (rootMap ε α) := by
    filter_upwards [ArraySpec.eventually_good hD, ArraySpec.eventually_injective hD] with a g1 g2
    obtain ⟨X, hX, s, p, h⟩ := ArraySpec.exists_laws hD g1 hT hTT hTT' g2
    exact ⟨(X, p, s), hX, h⟩
  obtain ⟨t, ht⟩ := h1.choice
  have hX : ∀ᶠ a in 𝓝[>] (0 : ℝ), D.IsMotion a (t a).1 := ht.mono fun a h => h.1
  obtain ⟨h2, h3⟩ := ArraySpec.logV_small hD ha hX hT hTT' hK (ht.mono fun a h => h.2.2.2) hbK
  refine ⟨fun a => (t a).2.1, fun a => (t a).2.2, fun a => D.logV a (t a).1 K (rootInv ε α),
    fun a x => K₁⁻¹ * (D.pd a (t a).1 (rootInv ε α x) / D.Zn a (t a).1), K₁⁻¹ * K, ⟨?_, fun j δ hδ => ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [ArraySpec.eventually_good hD, ht, h2] with a g1 g2 g3
    have g4 : HasAnalyticDensity (t a).2.1.meas := by
      rw [g2.2.2.2]
      exact ArraySpec.hasAnalyticDensity_second hD g1 g2.1 hT hTT hTT'
    refine ⟨g2.2.1.not_isGaussian ?_, g4, g2.2.1, g3⟩
    obtain ⟨ρ, -, -, h⟩ := g4
    rw [h]; exact withDensity_absolutelyContinuous _ _
  · exact (h3 j δ hδ).mono fun a h x => h x j le_rfl
  · exact ArraySpec.tendsto_first hD ha hX (ht.mono fun a h => h.2.2.1) hK hbK
  · filter_upwards [ArraySpec.eventually_good hD, ht] with a g1 g2
    have g3 := ArraySpec.analyticOnNhd_pd hD g1 g2.1
    have g4 := ArraySpec.Zn_pos hD g1 g2.1
    refine ⟨fun x _ => ?_, fun x => ?_, ?_⟩
    · exact analyticAt_const.mul (((g3 (rootInv ε α x) (mem_univ _)).comp ((rootInv ε α).analyticAt x)).div
        analyticAt_const g4.ne')
    · exact mul_pos (inv_pos.2 hK₁) (div_pos (ArraySpec.pd_pos hD g1 g2.1 hT _) g4)
    · rw [g2.2.2.2, hmap (f := fun w => D.pd a (t a).1 w / D.Zn a (t a).1) (g3.continuous.div_const _)]
  · intro 𝒰 ℋ h𝒰 hℋ h𝒰u hℋu
    have hBpos := ArraySpec.backDens_pos hD
    refine ⟨⟨fun x => K₁⁻¹ * (K * backDens D.A D.u (rootInv ε α x)), fun x => ?_, ?_, fun x => ?_⟩, fun S hS hS0 δ hδ => ?_⟩
    · exact mul_pos (inv_pos.2 hK₁) (mul_pos hK (hBpos _))
    · rw [hbK, hmap (f := fun w => K * backDens D.A D.u w) (continuous_const.mul (ArraySpec.continuous_backDens hD))]
    · rw [backgroundC_eq hα hlam, coordC_toC, backDensC, scaleC_toC, cexp_sum_toC, gaussC_toC, h𝒰u, hℋu]
      simp only [backDens, hA]
      push_cast; ring
    · have hZ := ArraySpec.tendsto_Zn hD ha hX hK hbK
      have hgc := gaussConst_pos (V := E d)
      have hcc : Continuous (coordC ε α) := by rw [coordC_eq]; exact (differentiable_scaleC _).continuous
      have hcd : Differentiable ℂ (coordC ε α) := by rw [coordC_eq]; exact differentiable_scaleC _
      have hsc := differentiable_scaleC α
      -- the extension of `ρ` does not vanish on the compact set
      have k1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ z ∈ S, D.ρXC a (t a).1 (scaleC α (coordC ε α z)) ≠ 0 := by
        have hc : Continuous fun z => scaleC α (coordC ε α z) := hsc.continuous.comp hcc
        rcases S.eq_empty_or_nonempty with rfl | hne
        · exact .of_forall fun a z hz => (notMem_empty z hz).elim
        obtain ⟨z₁, hz₁, hmin⟩ := hS.exists_isMinOn hne (f := fun z => ‖ℋ (scaleC α (coordC ε α z))‖)
          (hℋ.continuous.comp hc).norm.continuousOn
        have hm := norm_pos_iff.2 (hS0 z₁ hz₁)
        filter_upwards [eventually_close_of_prod (F := fun a z => D.ρXC a (t a).1 (scaleC α (coordC ε α z)))
          (f := fun z => ℋ (scaleC α (coordC ε α z))) hS (hℋ.continuous.comp hc).continuousOn
          (fun z _ => tendsto_prod_comp (F := fun a => D.ρXC a (t a).1) hc (ArraySpec.tendsto_ρXC hD ha hX hℋ hℋu _))
          (half_pos hm)] with a h z hz h0
        have h4 := h z hz
        have h5 : ‖ℋ (scaleC α (coordC ε α z₁))‖ ≤ ‖ℋ (scaleC α (coordC ε α z))‖ := hmin hz
        rw [h0, zero_sub, norm_neg] at h4
        linarith
      -- the densities converge uniformly on it
      have k2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ z ∈ S, ‖((K₁⁻¹ : ℝ) : ℂ) * (D.pdC α a (t a).1 (coordC ε α z) / D.Zn a (t a).1) -
          (K₁⁻¹ * K : ℝ) * backgroundC ε lam α 𝒰 ℋ z‖ ≤ δ := by
        refine eventually_close_of_prod (F := fun a z => ((K₁⁻¹ : ℝ) : ℂ) *
          (D.pdC α a (t a).1 (coordC ε α z) / D.Zn a (t a).1)) hS ?_ (fun z hz => ?_) hδ
        · have h4 : backgroundC ε lam α 𝒰 ℋ = fun z => backDensC α 𝒰 ℋ (coordC ε α z) :=
            funext fun z => backgroundC_eq hα hlam 𝒰 ℋ z
          have h5 := h𝒰.continuous
          have h6 := hℋ.continuous
          have h7 := hsc.continuous
          have h8 := (differentiable_gaussC (d := d)).continuous
          have h9 : Continuous (backDensC α 𝒰 ℋ) := by unfold backDensC; fun_prop
          rw [h4]; fun_prop
        · have h4 := tendsto_prod_comp (F := fun a => D.pdC α a (t a).1) (t := z) hcc
            (ArraySpec.tendsto_pdC hD ha hX h𝒰 hℋ h𝒰u hℋu (hS0 z hz))
          have h5 : Tendsto (fun q : ℝ × CE d => (D.Zn q.1 (t q.1).1 : ℂ)) (𝓝[>] 0 ×ˢ 𝓝 z)
              (𝓝 ((gaussConst (E d) * K⁻¹ : ℝ) : ℂ)) :=
            ((Complex.continuous_ofReal.tendsto _).comp hZ).comp tendsto_fst
          have h6 : ((gaussConst (E d) * K⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
          have h7 := (h4.div h5 h6).const_mul ((K₁⁻¹ : ℝ) : ℂ)
          have h8 : ((K₁⁻¹ : ℝ) : ℂ) * (gaussConst (E d) * backDensC α 𝒰 ℋ (coordC ε α z) / ((gaussConst (E d) * K⁻¹ : ℝ) : ℂ)) =
              (K₁⁻¹ * K : ℝ) * backgroundC ε lam α 𝒰 ℋ z := by
            rw [backgroundC_eq hα hlam]
            have h9 : (gaussConst (E d) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hgc.ne'
            have h10 : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hK.ne'
            push_cast; field_simp
          rw [← h8]; exact h7
      filter_upwards [k1, k2, ArraySpec.differentiableOn_pdC (s := α) (X := fun a => (t a).1) hD ha] with a g1 g2 g3
      refine ⟨{z | D.ρXC a (t a).1 (scaleC α (coordC ε α z)) ≠ 0},
        fun z => ((K₁⁻¹ : ℝ) : ℂ) * (D.pdC α a (t a).1 (coordC ε α z) / D.Zn a (t a).1), ?_, g1, ?_, fun x => ?_, g2⟩
      · exact isOpen_ne_fun (((D.differentiable_ρXC a (t a).1).comp hsc).continuous.comp hcc) continuous_const
      · have h4 : DifferentiableOn ℂ (fun z => D.pdC α a (t a).1 (coordC ε α z))
          {z | D.ρXC a (t a).1 (scaleC α (coordC ε α z)) ≠ 0} := g3.comp hcd.differentiableOn fun z hz => hz
        fun_prop
      · beta_reduce
        rw [coordC_toC, ArraySpec.pdC_toC hA]; push_cast; ring
end SGF
