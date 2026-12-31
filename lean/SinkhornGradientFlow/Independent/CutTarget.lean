module
public import SinkhornGradientFlow.Independent.CutRatio
public import SinkhornGradientFlow.Background.CutRowFactor
public import SinkhornGradientFlow.Background.CutRowPair
public import SinkhornGradientFlow.Background.BackgroundDensity

/-! # The density of the target of the array

Manuscript, l. 6621-6636, (eq:physical-target) (row N143): the density of `p_a` in the variable `w`, the cancellation of the transforms, and the density
in `y = Dw`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- the normalising constant `∫ g u G(D ·) dμ^R` -/
def Zt (D : Data d N) (a : ℝ) (X : Fin N × D.𝓛 → E d) : ℝ := D.SR a X fun z => g z * D.u z * D.GD a X z

theorem Zt_eq (a : ℝ) (X : Fin N × D.𝓛 → E d) [Fintype (D.ret a)] :
    Zt D a X = ∑ j : D.ret a, D.weight a X j * D.GD a X (D.pos a X j) := by
  rw [Zt, Data.SR, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Data.weight]; ring

theorem Zt_pos (hD : D.OK) {a : ℝ} (ha : 0 < a) (hne : (D.ret a).Nonempty) (X : Fin N × D.𝓛 → E d) : 0 < Zt D a X := by
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  have := hne.to_subtype
  rw [Zt_eq a X]
  exact Finset.sum_pos (fun j _ => mul_pos (hD.weight_pos ha X j) (hD.GD_pos ha hne X _)) Finset.univ_nonempty

/-- the facts about one array that the density uses -/
theorem eventually_target_facts (hF : Full D ϑ χ) (ε : Coeff) : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ (D.ret a).Nonempty ∧ ∀ X, D.IsMotion a X →
    ∀ e, D.IsInverse χ a X e → Continuous (D.cX ϑ a X e) ∧ Continuous (D.ρ a X) ∧ Continuous (D.ρR a X) ∧ (∀ y, 0 < D.ρR a X y) ∧
      (∀ y, 0 < D.ρ a X y) ∧ (∀ w, 0 < D.cX ϑ a X e w) ∧ (∀ w, 0 < D.βd ϑ a X e w) ∧ Continuous (D.βd ϑ a X e) ∧
      (∀ z, ∫ y, Real.exp (⟪D.Dz ε z, y⟫ / ε.1) ∂(D.bet ϑ ε a X e) = D.FD ϑ a X e z) ∧ ∀ z, 0 < D.FD ϑ a X e z := by
  have hD := hF.ok
  obtain ⟨-, hcf, hcu⟩ := cutoff_factor hD hF.dim hF.symϑ hF.symχ
  obtain ⟨-, U, -, -, hU⟩ := hD.exists_u_bound
  obtain ⟨_, hsums⟩ := hD.sums_facts
  filter_upwards [hcf, hcu 0 1 one_pos, hsums, hD.bet_facts ϑ ε, hD.density_analytic ϑ] with a h1 h2 h3 ⟨ha, hne, h4⟩ h5 
  refine ⟨ha, hne, fun X hX e he => ?_⟩
  obtain ⟨k1, m, hm, k2⟩ := h1 X hX e he
  have k3 (w : E d) : |D.cX ϑ a X e w| ≤ U + 1 := by
    have h6 := h2 X hX e he w
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h6
    have h7 := abs_add_le (D.cX ϑ a X e w - D.u w) (D.u w)
    rw [sub_add_cancel] at h7
    exact h7.trans (by linarith [hU w])
  have k4 (w : E d) : 0 < D.cX ϑ a X e w := hm.trans_le (k2 w)
  obtain ⟨-, -, -, k5, k6, -⟩ := h4 X hX e k1 k4 (U + 1) k3
  obtain ⟨-, m', R, hm', -, h8⟩ := h3
  obtain ⟨q1, q2, q3, q4, -⟩ := h8 X hX
  have p1 (y : E d) : 0 < D.ρR a X y := lt_of_lt_of_le (by positivity) (q3 y)
  obtain ⟨k7, k8⟩ := h5 X hX e k1 k4
  exact ⟨continuousOn_univ.1 k1.continuousOn, continuousOn_univ.1 q1.continuousOn, continuousOn_univ.1 q2.continuousOn, p1,
    fun y => (p1 y).trans_le (q4 y), k4, k8, continuousOn_univ.1 k7.continuousOn, k5, k6⟩

theorem target_density (hF : Full D ϑ χ) (ε : Coeff) {lam : Fin d → ℝ} (hlam : ∀ i, ε.1 * lam i = (1 - D.α i ^ 2) / D.α i) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p →
      p.meas = ((volume : Measure (E d)).withDensity fun w => ENNReal.ofReal (g w * D.cX ϑ a X e w * D.ρ a X (D.Az w) /
        ((D.SR a X fun z => g z * D.u z * D.GD a X z) * D.ρR a X (D.Az w)) * D.L ϑ a X e w)).map (D.Dz ε) ∧
      (∀ w, D.L₀ a X w = D.GD a X w ∧ D.GD a X w = Real.exp (‖D.Az w‖ ^ 2 / 2) * D.ρR a X (D.Az w)) ∧
      ∃ K : ℝ, 0 < K ∧ p.meas = (volume : Measure (E d)).withDensity fun y => ENNReal.ofReal (K * Real.exp (-(∑ i, lam i * y i ^ 2) / 2) *
        (D.cX ϑ a X e (dg (fun i => (√(ε.1 * D.α i))⁻¹) y) * D.ρ a X (D.Az (dg (fun i => (√(ε.1 * D.α i))⁻¹) y))) *
        (D.L ϑ a X e (dg (fun i => (√(ε.1 * D.α i))⁻¹) y) / D.L₀ a X (dg (fun i => (√(ε.1 * D.α i))⁻¹) y))) := by
  have hD := hF.ok
  filter_upwards [eventually_target_facts hF ε] with a ⟨ha, hne, hfacts⟩ X hX e he s p hp
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hfacts X hX e he
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  have hZ := Zt_pos hD ha hne X
  -- the integrals against `σ`
  have hσ (f : E d → ℝ) : ∫ y, f y ∂(D.sig ε a X) = ∑ j : D.ret a, D.weight a X j * f (D.Dz ε (D.pos a X j)) := by
    rw [hD.sig_eq]; exact Cut.integral_sites (hD.weight_pos ha X) f
  have hS : ∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂(D.sig ε a X) ∂(D.sig ε a X) = Zt D a X := by
    rw [hσ, Zt_eq a X]
    exact Finset.sum_congr rfl fun j _ => by rw [hD.integral_sig ha]
  set h : E d → ℝ := fun y => ∑ j : D.ret a, D.weight a X j * (D.GD a X (D.pos a X j) / Zt D a X / D.FD ϑ a X e (D.pos a X j) *
    Real.exp (⟪D.Dz ε (D.pos a X j), y⟫ / ε.1)) with hh
  have hhc : Continuous h := by rw [hh]; fun_prop
  have h1 : (fun y => ∫ x, (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂(D.sig ε a X)) / (∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂(D.sig ε a X) ∂(D.sig ε a X)) /
      (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂(D.bet ϑ ε a X e)) * Real.exp (⟪x, y⟫ / ε.1) ∂(D.sig ε a X)) = h := by
    funext y
    rw [hS, hσ]
    exact Finset.sum_congr rfl fun j _ => by rw [hD.integral_sig ha, c9]
  have hhL (w : E d) : h (D.Dz ε w) = D.L ϑ a X e w / Zt D a X := by
    rw [Data.L, Data.SR, tsum_fintype, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hD.inner_Dz, Data.weight, Data.Az, Data.Az, ← inner_dg]; ring
  have hL₀ (w : E d) : D.L₀ a X w = D.GD a X w := by
    rw [Data.L₀, Data.GD]
    congr 1; funext z
    rw [real_inner_comm]
  have hL₀pos (w : E d) : 0 < D.L₀ a X w := by rw [hL₀]; exact hD.GD_pos ha hne X w
  have hLc : Continuous (D.L ϑ a X e) := (contDiff_L hD ha X e).continuous
  have hL₀c : Continuous (D.L₀ a X) := (contDiff_L₀ hD ha X).continuous
  have hT : Measurable (D.Dz ε) := (hD.DzE ε).continuous.measurable
  have hAc : Continuous D.Az := (dgL D.α).continuous
  set q : E d → ℝ := fun w => g w * D.cX ϑ a X e w * D.ρ a X (D.Az w) / (Zt D a X * D.ρR a X (D.Az w)) * D.L ϑ a X e w with hq
  have hmeas : p.meas = ((volume : Measure (E d)).withDensity fun w => ENNReal.ofReal (q w)).map (D.Dz ε) := by
    have hm1 : Measurable fun w => ENNReal.ofReal (D.βd ϑ a X e w) := c8.measurable.ennreal_ofReal
    have hm2 : Measurable fun y => ENNReal.ofReal (h y) := hhc.measurable.ennreal_ofReal
    rw [hp.2]
    simp only [fun y => congrFun h1 y]
    have hm3 : Measurable fun w => ENNReal.ofReal (h (D.Dz ε w)) := hm2.comp hT
    rw [Data.bet, withDensity_map_eq hT hm2, ← withDensity_mul _ hm1 hm3]
    congr 2
    funext w
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (c7 w).le, hhL, hq]
    congr 1
    have := (c4 (D.Az w)).ne'
    have := hZ.ne'
    simp only [Data.βd]; field_simp
  refine ⟨hmeas, fun w => ⟨hL₀ w, hD.GD_eq_ρR X w⟩, ?_⟩
  obtain ⟨K₁, hK₁, hK⟩ := exists_volume_eq_map (T := rootMap ε D.α) (T' := rootInv ε D.α) (rootMap_rootInv hD.α_mem)
  have hg : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  refine ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2) / Zt D a X / K₁, by positivity, ?_⟩
  set K := (2 * Real.pi) ^ (-(d : ℝ) / 2) / Zt D a X / K₁ with hKdef
  set f : E d → ℝ := fun y => K * Real.exp (-(∑ i, lam i * y i ^ 2) / 2) *
    (D.cX ϑ a X e (rootInv ε D.α y) * D.ρ a X (D.Az (rootInv ε D.α y))) *
    (D.L ϑ a X e (rootInv ε D.α y) / D.L₀ a X (rootInv ε D.α y)) with hf
  have hfm : Measurable f := by
    have hr : Continuous (rootInv ε D.α) := (rootInv ε D.α).continuous
    have h2 : Continuous fun y => D.L ϑ a X e (rootInv ε D.α y) / D.L₀ a X (rootInv ε D.α y) :=
      (hLc.comp hr).div (hL₀c.comp hr) fun y => (hL₀pos _).ne'
    have h3 : Continuous fun y : E d => Real.exp (-(∑ i, lam i * y i ^ 2) / 2) := by fun_prop
    exact (((continuous_const.mul h3).mul ((c1.comp hr).mul (c2.comp (hAc.comp hr)))).mul h2).measurable
  change p.meas = volume.withDensity fun y => ENNReal.ofReal (f y)
  rw [hmeas, hK f hfm]
  congr 2
  funext w
  congr 1
  have hquad : ∑ i, lam i * (rootMap ε D.α w) i ^ 2 = ‖w‖ ^ 2 - ‖D.Az w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := hlam i
    rw [eq_div_iff (hD.α_mem i).1.ne'] at h2
    have h3 := Real.mul_self_sqrt (mul_pos ε.2 (hD.α_mem i).1).le
    change lam i * (√(ε.1 * D.α i) * w i) ^ 2 = ‖w i‖ ^ 2 - ‖D.α i * w i‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linear_combination (lam i * w i ^ 2) * h3 + w i ^ 2 * h2
  have hrho : (D.ρR a X (D.Az w))⁻¹ = Real.exp (‖D.Az w‖ ^ 2 / 2) / D.L₀ a X w := by
    rw [hL₀, hD.GD_eq_ρR]
    have := (c4 (D.Az w)).ne'
    field_simp
  have hexp : Real.exp (-(‖w‖ ^ 2 - ‖D.Az w‖ ^ 2) / 2) = Real.exp (-‖w‖ ^ 2 / 2) * Real.exp (‖D.Az w‖ ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [hf, hq, rootInv_rootMap hD.α_mem, hquad, hexp, hKdef, g]
  rw [div_eq_mul_inv _ (Zt D a X * _), mul_inv, hrho]
  have := hZ.ne'
  have := hK₁.ne'
  have := (hL₀pos w).ne'
  field_simp
end SGF.Arr
