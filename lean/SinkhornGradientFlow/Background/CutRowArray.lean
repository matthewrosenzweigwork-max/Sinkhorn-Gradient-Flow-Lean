module
public import SinkhornGradientFlow.Background.CutRowAux
public import SinkhornGradientFlow.Background.CutLow
import SinkhornGradientFlow.Background.SiteInjective

/-! # The array: parameters, sites, and the low frequencies

Manuscript, l. 6301-6399 (N138): the choice of the parameters, the limits (l. 6328–6331), the geometry of the moved sites, the estimate (eq:low), and the
bound of the kernel of `T_a`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- **l. 6301–6316**: the numbers `δ, θ₀, θ₁, θ₂`, then `B, L₁`, then `b` can be chosen; `αm = α_-` -/
theorem exists_parameters {n₀ αm Mg : ℝ} {J : ℕ} (hn : 0 ≤ n₀) (hα : 0 < αm) (hM : n₀ / αm ^ 2 < Mg) :
    ∃ δ θ₀ θ₁ θ₂ : ℝ, 0 < δ ∧ √n₀ / αm + δ < θ₀ ∧ θ₀ < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < √Mg ∧ ∀ B L₁ : ℝ, J + 2 < B → J + 2 < L₁ → ∃ b : ℝ, 0 < b ∧
      (B + 2 * L₁) * b < (θ₀ ^ 2 - (√n₀ / αm + δ) ^ 2) / 2 ∧ (J + 2 * L₁ + 1) * b < δ ^ 2 / 16 := by
  have h1 : √n₀ / αm < √Mg := by
    rw [← Real.sqrt_sq hα.le, ← Real.sqrt_div hn]; exact Real.sqrt_lt_sqrt (by positivity) hM
  have h0 : 0 ≤ √n₀ / αm := by positivity
  set L := √n₀ / αm
  set g := (√Mg - L) / 5 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  refine ⟨g, L + 2 * g, L + 3 * g, L + 4 * g, hg0, by linarith, by linarith, by linarith, by rw [hg]; linarith, fun B L₁ hB hL => ?_⟩
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hX : 0 < ((L + 2 * g) ^ 2 - (L + g) ^ 2) / 2 := by nlinarith
  have hY : 0 < g ^ 2 / 16 := by positivity
  have h2 : 0 < B + 2 * L₁ := by linarith
  have h3 : 0 < J + 2 * L₁ + 1 := by linarith
  refine ⟨min (((L + 2 * g) ^ 2 - (L + g) ^ 2) / 2 / (2 * (B + 2 * L₁))) (g ^ 2 / 16 / (2 * (J + 2 * L₁ + 1))), by positivity, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) h2.le).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) h3.le).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

theorem Data.t_rpow_sub (D : Data d N) (a p : ℝ) (J : ℕ) : D.t a ^ (p - J) = D.t a ^ p * (D.t a)⁻¹ ^ J := by
  rw [Real.rpow_sub (D.t_pos a), Real.rpow_natCast, inv_pow, div_eq_mul_inv]

/-- **l. 6328–6331** -/
theorem parameter_limits (hD : D.OK) : (∀ a : ℝ, 0 < a → D.l a * Real.exp (D.us ^ 2 / (2 * a ^ 2)) * (D.t a)⁻¹ ^ D.J = D.t a ^ (D.B - D.J) ∧
      D.r a / a * (D.t a)⁻¹ ^ D.J = D.t a ^ (D.L₁ - D.J) / a) ∧
    Tendsto (fun a => D.t a ^ (D.B - D.J)) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun a => D.t a ^ (D.L₁ - D.J) / a) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun a _ => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [D.t_rpow_sub, Data.l, mul_right_comm (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · rw [D.t_rpow_sub, Data.r]; ring
  · simpa using hD.tendsto_t_rpow 0 0 (p := D.B - D.J) (by linarith [hD.B_gt])
  · refine (hD.tendsto_t_rpow 1 0 (p := D.L₁ - D.J) (by linarith [hD.L₁_gt])).congr fun a => ?_
    simp only [Real.rpow_one, zero_div, Real.exp_zero, mul_one]; rw [div_eq_inv_mul]

/-- the moved sites are distinct, with the motions at most a multiple of the spacing -/
theorem eventually_sites_injective (hD : D.OK) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → Function.Injective (D.pos a X) := by
  have := hD.discrete
  obtain ⟨s, hs, hsep⟩ := exists_site_separation (𝓛 := D.𝓛) hD.cubature.distinct
  have hC := hD.C_pos
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), D.t a ≤ s / (8 * D.C) := (tendsto_nhdsWithin_iff.1 hD.tendsto_t).1.eventually_le_const (by positivity)
  have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a⁻¹ * D.r a ≤ s / 8 := by
    simpa using (hD.tendsto_r 1).eventually_le_const (show 0 < s / 8 by positivity)
  filter_upwards [h1, h2, hD.interp_t, self_mem_nhdsWithin] with a h1 h2 h3 (ha : 0 < a) X hX p q hpq
  by_contra hne
  have h4 := hsep p q hne
  have h5 : D.C * D.t a ≤ s / 8 := by rw [le_div_iff₀ (by positivity)] at h1; linarith
  have h6 : D.r a ≤ a * (s / 8) := by rwa [inv_mul_le_iff₀ ha] at h2
  have hp := (h3.2 p.1).1
  have hq := (h3.2 q.1).1
  have h7 : a • ((D.wt (D.t a) p.1 + (p.2 : E d)) - (D.wt (D.t a) q.1 + (q.2 : E d))) = X q - X p := by
    simp only [Data.pos, Data.pos0] at hpq
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, hpq]; abel
  have h8 : ‖(D.wt (D.t a) p.1 + (p.2 : E d)) - (D.wt (D.t a) q.1 + (q.2 : E d))‖ ≤ s / 4 := by
    have h9 := congrArg norm h7
    rw [norm_smul, Real.norm_of_nonneg ha.le] at h9
    refine le_of_mul_le_mul_left ?_ ha
    rw [h9]
    calc _ ≤ ‖X q‖ + ‖X p‖ := norm_sub_le _ _
      _ ≤ a * (s / 8) + a * (s / 8) := add_le_add ((hX.1 q).trans h6) ((hX.1 p).trans h6)
      _ = _ := by ring
  have e : (D.w p.1 + (p.2 : E d)) - (D.w q.1 + (q.2 : E d)) = ((D.wt (D.t a) p.1 + (p.2 : E d)) - (D.wt (D.t a) q.1 + (q.2 : E d))) -
      (D.wt (D.t a) p.1 - D.w p.1) + (D.wt (D.t a) q.1 - D.w q.1) := by abel
  rw [e] at h4
  have h9 := h4.trans ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _))
  linarith

/-- **l. 6335–6352**: for all small `a` the sites are distinct, a cube of side `a` carries mass at most `C a^d`, and every point of the box is within
`C a` of a retained site; uniformly in the motions -/
theorem array_geometry (hD : D.OK) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → Function.Injective (D.pos a X) ∧
    (∀ y : E d, {j | ∀ i, y i ≤ D.pos a X j i ∧ D.pos a X j i < y i + a}.Finite ∧
      ∑ᶠ j ∈ {j | ∀ i, y i ≤ D.pos a X j i ∧ D.pos a X j i < y i + a}, D.mass a j ≤ C * a ^ d) ∧
    ∀ y : E d, (∀ i, |y i| ≤ D.R a) → ∃ j ∈ D.ret a, ‖D.pos a X j - y‖ ≤ C * a := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW⟩ := hD.exists_node
  obtain ⟨C₁, hC₁, h1⟩ := Cut.mass_ball_le (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W
  obtain ⟨C₂, hC₂, h2⟩ := Cut.exists_site_near (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W
  have hB := hD.B₀_pos
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  refine ⟨C₁ * (√d + 1) ^ d + C₂ * (1 + √d) + 1, by positivity, ?_⟩
  filter_upwards [hW, eventually_sites_injective hD, eventually_small (show 0 < D.B₀ / (C₂ + D.B₀) by positivity)] with a ⟨ha, ha1, _, hw, hX1⟩ hinj ⟨_, ha2⟩ X hX
  have hXa := hX1 X hX
  refine ⟨hinj X hX, fun y => ?_, fun y hy => ?_⟩
  · set S := {j | ∀ i, y i ≤ D.pos a X j i ∧ D.pos a X j i < y i + a}
    have hS : ∀ j ∈ S, ‖D.pos a X j - y‖ ≤ √d * a := fun j hj => by
      rw [EuclideanSpace.norm_eq]
      calc _ ≤ √(∑ _ : Fin d, a ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => by
            have := hj i
            rw [PiLp.sub_apply, Real.norm_of_nonneg (by linarith)]
            exact pow_le_pow_left₀ (by linarith) (by linarith) 2)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq ha.le]
    have hfin : S.Finite := (Cut.finite_ball (𝓛 := D.𝓛) (D.wt (D.t a)) ha (√d * a + ‖y‖ + a)).subset fun j hj => by
      have h3 := hS j hj
      have e : Cut.pos D.𝓛 (D.wt (D.t a)) a j = (D.pos a X j - y) + y - X j := by rw [Data.pos_eq]; abel
      rw [mem_ofPred_eq, e]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add_left h3 _)) (hXa j))
    refine ⟨hfin, ?_⟩
    have hsum : ∑ᶠ j ∈ S, D.mass a j = ∑ j ∈ hfin.toFinset, D.mass a j := finsum_mem_eq_finite_toFinset_sum _ hfin
    refine hsum.trans_le ?_
    refine (h1 (D.wt (D.t a)) a X hw ha hXa y (√d * a) hfin.toFinset (by positivity) fun j hj => hS j (hfin.mem_toFinset.1 hj)).trans ?_
    calc _ = C₁ * (√d + 1) ^ d * a ^ d := by rw [← add_one_mul, mul_pow]; ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ C₂ * (1 + √d) by positivity]
  · have hR : 0 < D.R a := div_pos hB ha
    have h3 : C₂ * a ≤ D.R a := by
      rw [le_div_iff₀ (by positivity)] at ha2
      rw [Data.R, le_div_iff₀ ha]
      nlinarith [mul_pos hC₂ ha]
    set c := C₂ * a / D.R a
    have hc0 : 0 ≤ c := by positivity
    have hc1 : c ≤ 1 := (div_le_one hR).2 h3
    have hcR : c * D.R a = C₂ * a := div_mul_cancel₀ _ hR.ne'
    obtain ⟨j, -, hj⟩ := h2 (D.wt (D.t a)) a hw ha ((1 - c) • y)
    have hyn : ‖y‖ ≤ √d * D.R a := by
      rw [EuclideanSpace.norm_eq]
      calc _ ≤ √(∑ _ : Fin d, D.R a ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hy i) 2)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hR.le]
    refine ⟨j, fun i => ?_, ?_⟩
    · have h4 : |D.pos0 a j i - (1 - c) * y i| ≤ C₂ * a := by
        have := (PiLp.norm_apply_le (Cut.pos D.𝓛 (D.wt (D.t a)) a j - (1 - c) • y) i).trans hj
        simpa [Data.pos0_eq] using this
      have h5 : |(1 - c) * y i| ≤ (1 - c) * D.R a := by
        rw [abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_mul_of_nonneg_left (hy i) (by linarith)
      have h6 := abs_add_le (D.pos0 a j i - (1 - c) * y i) ((1 - c) * y i)
      rw [sub_add_cancel] at h6
      linarith
    · have e : D.pos a X j - y = (Cut.pos D.𝓛 (D.wt (D.t a)) a j - (1 - c) • y) + (X j - c • y) := by rw [Data.pos_eq, sub_smul, one_smul]; abel
      rw [e]
      have h7 : ‖c • y‖ ≤ C₂ * a * √d := by
        rw [norm_smul, Real.norm_of_nonneg hc0]
        calc _ ≤ c * (√d * D.R a) := by gcongr
          _ = _ := by rw [← hcR]; ring
      have h8 := (norm_add_le (Cut.pos D.𝓛 (D.wt (D.t a)) a j - (1 - c) • y) (X j - c • y)).trans (add_le_add hj ((norm_sub_le _ _).trans (add_le_add (hXa j) h7)))
      refine h8.trans ?_
      nlinarith [show 0 ≤ C₁ * (√d + 1) ^ d * a by positivity]

/-- **l. 6357–6365, (eq:low)** -/
theorem low_frequency (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (j : ℕ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ i ≤ j, ∀ y,
    ‖iteratedFDeriv ℝ i (fun y => D.Tμ ϑ a X y - 1) y‖ ≤ C * (a⁻¹ ^ j * D.t a + a⁻¹ ^ (j + 1) * D.r a) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨C, hC, h⟩ := Cut.low_frequency hD.cubature hϑ hD.θ₁_pos hD.θ₂_lt j
  obtain ⟨W, hW⟩ := hD.exists_node
  have hC' := hD.C_pos
  refine ⟨C * (D.C + 1), ?_⟩
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), D.t a ≤ D.C⁻¹ := (tendsto_nhdsWithin_iff.1 hD.tendsto_t).1.eventually_le_const (by positivity)
  filter_upwards [hW, h1, hD.interp_t] with a ⟨ha, ha1, hr, _, _⟩ h1 h2 X hX i hi y
  have ht := D.t_pos a
  have hr0 := D.r_pos a
  refine ((h a (D.C * D.t a) (D.r a) ha ha1 (by positivity) (by rwa [← le_inv_mul_iff₀ hC', mul_one]) hr0.le hr (D.wt (D.t a)) (fun k => (h2.2 k).1) X hX.1).2 i hi y).trans ?_
  have h3 : 0 ≤ a⁻¹ ^ j * D.t a := by positivity
  have h4 : 0 ≤ a⁻¹ ^ (j + 1) * D.r a := by positivity
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC.le
  nlinarith [mul_nonneg hC'.le h4]

/-- **l. 6382–6385**: the kernel of `T_a` -/
theorem kernel_bound {s s' : ℝ} {φ : E d → ℝ} (hφ : IsSymbol φ s s') (j : ℕ) : ∃ C : ℝ, ∀ a : ℝ, 0 < a → ∀ x : E d,
    ‖iteratedFDeriv ℝ (j + 1) (ker φ a) x‖ ≤ C * a⁻¹ ^ (d + j + 1) * (1 + ‖x‖ / a)⁻¹ ^ (d + 1) := by
  obtain ⟨C, -, h⟩ := Cut.ker_decay hφ (d + 1) (j + 1)
  exact ⟨C, h⟩
end SGF.Arr
