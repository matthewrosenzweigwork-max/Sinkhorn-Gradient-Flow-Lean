module
public import SinkhornGradientFlow.Background.CutRowPair
public import SinkhornGradientFlow.Background.CutRowHigh
import SinkhornGradientFlow.Background.FactorJets

/-! # Truncation of the self factor

Manuscript, l. 6490-6515 (N141): the two transforms after completing the square, and the truncation error on the region where every omitted site is
far away. The constants do not depend on `B₀`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- `c_X` is analytic, positive and bounded, for small `a` -/
theorem cX_facts (hF : Full D ϑ χ) {U : ℝ} (hU : ∀ x, |D.u x| ≤ U) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    AnalyticOnNhd ℝ (D.cX ϑ a X e) univ ∧ (∀ w, 0 < D.cX ϑ a X e w) ∧ ∀ w, |D.cX ϑ a X e w| ≤ U + 1 := by
  obtain ⟨-, h1, h2⟩ := cutoff_factor hF.ok hF.dim hF.symϑ hF.symχ
  filter_upwards [h1, h2 0 1 one_pos] with a h1 h2 X hX e he
  obtain ⟨h3, m, hm, h4⟩ := h1 X hX e he
  refine ⟨h3, fun w => hm.trans_le (h4 w), fun w => ?_⟩
  have h5 := h2 X hX e he w
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h5
  have h6 := abs_add_le (D.cX ϑ a X e w - D.u w) (D.u w)
  rw [sub_add_cancel] at h6
  linarith [hU w]

/-- composition with `A` does not increase the derivatives -/
theorem norm_iteratedFDeriv_comp_Az_le (hD : D.OK) {f : E d → ℝ} {i : ℕ} (hf : ContDiff ℝ ∞ f) (z : E d) :
    ‖iteratedFDeriv ℝ i (fun z => f (D.Az z)) z‖ ≤ ‖iteratedFDeriv ℝ i f (D.Az z)‖ := by
  have hA : ‖dgL D.α‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    norm_dg_le zero_le_one (fun i => by rw [abs_of_pos (hD.α_mem i).1]; exact (hD.α_mem i).2.le) x
  have e := (dgL D.α).iteratedFDeriv_comp_right hf z (i := i) (by exact_mod_cast le_top)
  have h3 := (iteratedFDeriv ℝ i f (dgL D.α z)).norm_compContinuousLinearMap_le fun _ => dgL D.α
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  calc _ = ‖iteratedFDeriv ℝ i (f ∘ dgL D.α) z‖ := rfl
    _ ≤ ‖iteratedFDeriv ℝ i f (dgL D.α z)‖ * ‖dgL D.α‖ ^ i := by rw [e]; exact h3
    _ ≤ ‖iteratedFDeriv ℝ i f (dgL D.α z)‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hA
    _ = _ := mul_one _

/-- **l. 6490–6504**: the masses of `σ`, and the two transforms after completing the square -/
theorem truncated_transforms (hF : Full D ϑ χ) (ε : Coeff) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    (∀ j ∈ D.ret a, D.sig ε a X {D.Dz ε (D.pos a X j)} = ENNReal.ofReal (D.mass a j * g (D.pos a X j) * D.u (D.pos a X j))) ∧ ∀ z,
      ∫ y, Real.exp (⟪D.Dz ε z, y⟫ / ε.1) ∂(D.sig ε a X) = D.GD a X z ∧ ∫ y, Real.exp (⟪D.Dz ε z, y⟫ / ε.1) ∂(D.bet ϑ ε a X e) = D.FD ϑ a X e z ∧
      Real.exp (-‖D.Az z‖ ^ 2 / 2) * D.GD a X z = D.ρR a X (D.Az z) ∧
      Real.exp (-‖D.Az z‖ ^ 2 / 2) * D.FD ϑ a X e z = ∫ w, g (w - D.Az z) * D.cX ϑ a X e w * (D.ρ a X (D.Az w) / D.ρR a X (D.Az w)) := by
  classical
  have hD := hF.ok
  obtain ⟨-, U, -, -, hU⟩ := hD.exists_u_bound
  filter_upwards [hD.bet_facts ϑ ε, cX_facts hF hU, eventually_sites_injective hD, self_mem_nhdsWithin] with a h1 h2 h3 (ha : 0 < a) X hX e he
  obtain ⟨k1, k2, k3⟩ := h2 X hX e he
  obtain ⟨-, -, -, h4, -⟩ := h1.2.2 X hX e k1 k2 _ k3
  have hexp : ∀ z, Real.exp (-‖D.Az z‖ ^ 2 / 2) * Real.exp (‖D.Az z‖ ^ 2 / 2) = 1 := fun z => by
    rw [← Real.exp_add]; simp [neg_div]
  refine ⟨fun j hj => ?_, fun z => ⟨hD.integral_sig ha X z, h4 z, ?_, ?_⟩⟩
  · have := (hD.finite_ret ha).fintype
    rw [hD.sig_eq, sum_apply, Finset.sum_eq_single ⟨j, hj⟩]
    · rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_mem (by exact mem_singleton _)]
      simp only [Pi.one_apply, smul_eq_mul, mul_one, Data.weight, mul_assoc]
    · intro i _ hij
      rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_notMem, smul_zero]
      intro h5
      exact hij (Subtype.ext (h3 X hX ((hD.DzE ε).injective h5)))
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [hD.GD_eq_ρR, ← mul_assoc, hexp, one_mul]
  · rw [Data.FD, ← integral_const_mul]
    congr 1; funext w
    have h5 := g_mul_exp w (D.Az z)
    have h6 : g (D.Az z - w) = g (w - D.Az z) := by rw [g, g, norm_sub_rev]
    rw [real_inner_comm, h6] at h5
    rw [Data.βd]
    linear_combination (Real.exp (-‖D.Az z‖ ^ 2 / 2) * D.cX ϑ a X e w * (D.ρ a X (D.Az w) / D.ρR a X (D.Az w))) * h5 +
      (g (w - D.Az z) * D.cX ϑ a X e w * (D.ρ a X (D.Az w) / D.ρR a X (D.Az w))) * hexp z

/-- the sum over the omitted sites -/
theorem exists_omitted (hD : D.OK) (k : ℕ) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ B₀ : ℝ, 0 < B₀ → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, (D.withB B₀).IsMotion a X →
    ContDiff ℝ ∞ ((D.withB B₀).ρR a X) ∧ ContDiff ℝ ∞ ((D.withB B₀).ρ a X) ∧ ∀ (s : ℝ) (y : E d), 0 ≤ s →
      (∀ j ∉ (D.withB B₀).ret a, s ≤ ‖y - (D.withB B₀).pos a X j‖) → ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun y => (D.withB B₀).ρR a X y - (D.withB B₀).ρ a X y) y‖ ≤ C * Real.exp (-(c * s ^ 2)) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW⟩ := hD.exists_node
  obtain ⟨-, U, -, -, hU⟩ := hD.exists_u_bound
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  obtain ⟨C, c, hC, hc, h⟩ := Cut.omitted_sites (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W k
  refine ⟨U * C, c, by positivity, hc, fun B₀ hB => ?_⟩
  have hD' := hD.withB hB
  obtain ⟨C', hC'⟩ := hD'.sums_facts
  filter_upwards [hW, hC'] with a ⟨ha, ha1, hr, hw, _⟩ ⟨_, m, R, _, _, h2⟩ X hX
  obtain ⟨h3, h4, -⟩ := h2 X hX
  have hXa : ∀ j, ‖X j‖ ≤ a := fun j => (hX.1 j).trans hr
  refine ⟨h4.contDiff, h3.contDiff, fun s y hs hy i hi => ?_⟩
  have h5 := h (D.wt (D.t a)) a X hw ha ha1 hXa ((D.withB B₀).ret a)ᶜ D.u U s y hU hs (fun j hj => hy j hj) i hi
  have e : (fun y => (D.withB B₀).ρR a X y - (D.withB B₀).ρ a X y) = -fun y => ∑' j : ↥((D.withB B₀).ret a)ᶜ, Cut.mass D.𝓛 D.om a j.1 *
      (D.u (Cut.pos D.𝓛 (D.wt (D.t a)) a j.1 + X j.1) * g (y - (Cut.pos D.𝓛 (D.wt (D.t a)) a j.1 + X j.1))) := by
    funext y
    rw [Pi.neg_apply]
    have h6 := (h (D.wt (D.t a)) a X hw ha ha1 hXa univ D.u U 0 y hU le_rfl (fun j _ => norm_nonneg _) 0 (Nat.zero_le _)).1
    have h7 : Summable fun j => Cut.mass D.𝓛 D.om a j * (D.u (Cut.pos D.𝓛 (D.wt (D.t a)) a j + X j) * g (y - (Cut.pos D.𝓛 (D.wt (D.t a)) a j + X j))) := by
      have h8 := (Equiv.Set.univ (Fin N × D.𝓛)).symm.summable_iff.2 h6
      refine .of_norm_bounded (h8.mul_left U) fun j => ?_
      have hm := hD.mass_nonneg ha.le j
      rw [D.mass_eq] at hm
      simp only [Function.comp_apply, Equiv.Set.univ_symm_apply, norm_iteratedFDeriv_zero]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hm]
      calc _ ≤ Cut.mass D.𝓛 D.om a j * (U * ‖g (y - (Cut.pos D.𝓛 (D.wt (D.t a)) a j + X j))‖) := by gcongr; exact hU _
        _ = _ := by ring
    have h9 := h7.tsum_subtype_add_tsum_subtype_compl ((D.withB B₀).ret a)
    have h10 : (D.withB B₀).ρ a X y = ∑' j, Cut.mass D.𝓛 D.om a j * (D.u (Cut.pos D.𝓛 (D.wt (D.t a)) a j + X j) * g (y - (Cut.pos D.𝓛 (D.wt (D.t a)) a j + X j))) := rfl
    rw [h10, ← h9]
    exact sub_add_cancel_left _ _
  rw [e, iteratedFDeriv_neg_apply, norm_neg, mul_assoc]
  exact h5.2.2

/-- the largest `α_i` -/
theorem α_sup (hF : Full D ϑ χ) : (0 < ⨆ i, D.α i) ∧ (⨆ i, D.α i) < 1 ∧ ∀ i, D.α i ≤ ⨆ i, D.α i := by
  have : Nonempty (Fin d) := ⟨⟨0, hF.dim⟩⟩
  obtain ⟨i₀, h0⟩ := exists_eq_ciSup_of_finite (f := D.α)
  exact ⟨h0 ▸ (hF.ok.α_mem i₀).1, h0 ▸ (hF.ok.α_mem i₀).2, fun i => le_ciSup (Finite.bddAbove_range _) i⟩

theorem abs_apply_le_norm (x : E d) (i : Fin d) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

/-- **l. 6508–6515**: for `|w|_∞ ≤ v R` every omitted site is far from `A w`, the truncation error there is `O(e^{-cR²})` in `C²`, and `ρ_X` is bounded
below. The constants do not depend on `B₀` -/
theorem truncation_interior (hF : Full D ϑ χ) {v : ℝ} (hv : 1 < v) (hvα : ∀ i, v * D.α i < 1) : ∃ c C m : ℝ, 0 < c ∧ 0 < m ∧ ∀ B₀ : ℝ, 0 < B₀ →
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, (D.withB B₀).IsMotion a X → (∀ y, m ≤ (D.withB B₀).ρ a X y) ∧ ∀ w : E d, (∀ i, |w i| ≤ v * (D.withB B₀).R a) →
      (∀ j ∉ (D.withB B₀).ret a, (1 - v * ⨆ i, D.α i) * (D.withB B₀).R a ≤ ‖(D.withB B₀).pos a X j - D.Az w‖) ∧
      ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun w => (D.withB B₀).ρR a X (D.Az w) - (D.withB B₀).ρ a X (D.Az w)) w‖ ≤ C * Real.exp (-(c * (D.withB B₀).R a ^ 2)) := by
  have _ := hv
  have hD := hF.ok
  have : Nonempty (Fin d) := ⟨⟨0, hF.dim⟩⟩
  obtain ⟨cu, U, hcu, hu, hU⟩ := hD.exists_u_bound
  obtain ⟨ν, θ, K, hrep⟩ := hD.exists_rep
  obtain ⟨C, c, hC, hc, h⟩ := exists_omitted hD 2
  obtain ⟨hs0, -, hs⟩ := α_sup hF
  have hβ : 0 < 1 - v * ⨆ i, D.α i := by
    obtain ⟨i₀, h0⟩ := exists_eq_ciSup_of_finite (f := D.α)
    rw [← h0]; linarith [hvα i₀]
  refine ⟨c * (1 - v * ⨆ i, D.α i) ^ 2, C, cu / 2, by positivity, by positivity, fun B₀ hB => ?_⟩
  filter_upwards [h B₀ hB, (heat_array_limit (hD.withB hB) hF.symϑ).2 0 (cu / 2) (by positivity), self_mem_nhdsWithin] with a h1 h2 (ha : 0 < a) X hX
  obtain ⟨h3, h4, h5⟩ := h1 X hX
  have hR : 0 < (D.withB B₀).R a := div_pos hB ha
  refine ⟨fun y => ?_, fun w hw => ?_⟩
  · have h6 := h2 X hX y
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h6
    have h7 : cu ≤ heat 1 D.u y := (heat_mem_Icc (hrep.hasBand.contDiff (n := 0)).continuous hu hU y).1
    have h8 : heat 1 (D.withB B₀).u y = heat 1 D.u y := rfl
    have h9 := (abs_le.1 h6).1
    linarith
  · have h6 : ∀ j ∉ (D.withB B₀).ret a, (1 - v * ⨆ i, D.α i) * (D.withB B₀).R a ≤ ‖(D.withB B₀).pos a X j - D.Az w‖ := fun j hj => by
      simp only [Data.ret, mem_ofPred_eq, not_forall, not_le] at hj
      obtain ⟨i, hi⟩ := hj
      have h7 : X j = 0 := hX.2 j (by simp only [Data.ret, mem_ofPred_eq, not_forall, not_le]; exact ⟨i, hi⟩)
      have h8 := abs_apply_le_norm ((D.withB B₀).pos a X j - D.Az w) i
      have h9 : ((D.withB B₀).pos a X j - D.Az w) i = (D.withB B₀).pos0 a j i - D.α i * w i := by
        rw [Data.pos, h7, add_zero]; rfl
      rw [h9] at h8
      have h10 : |D.α i * w i| ≤ (⨆ i, D.α i) * (v * (D.withB B₀).R a) := by
        rw [abs_mul, abs_of_pos (hD.α_mem i).1]; exact mul_le_mul (hs i) (hw i) (abs_nonneg _) hs0.le
      have h11 := abs_sub_abs_le_abs_sub ((D.withB B₀).pos0 a j i) (D.α i * w i)
      nlinarith
    refine ⟨h6, fun i hi => ?_⟩
    refine (norm_iteratedFDeriv_comp_Az_le hD (f := fun y => (D.withB B₀).ρR a X y - (D.withB B₀).ρ a X y) (h3.sub h4) w).trans ?_
    refine (h5 ((1 - v * ⨆ i, D.α i) * (D.withB B₀).R a) (D.Az w) (by positivity) (fun j hj => by rw [norm_sub_rev]; exact h6 j hj) i hi).trans_eq ?_
    rw [mul_pow, mul_assoc]
end SGF.Arr
