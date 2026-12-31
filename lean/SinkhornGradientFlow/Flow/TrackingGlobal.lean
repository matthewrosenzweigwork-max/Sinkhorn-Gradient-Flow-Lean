module
public import SinkhornGradientFlow.Flow.TrackingCompact
public import SinkhornGradientFlow.Empirical.Descent

/-! # Global tracking of a convergent flow

The second statement of Theorem 2.2 of the manuscript (lines 3724–3785), in a quantitative form: the bound is uniform
over all lists of points and targets near the two laws, so it serves the deterministic and the sampled statement. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p : PTwo V} {ε : Coeff} {q : ℝ → PTwo V}

theorem five_le_descentConst (N : ℕ) [NeZero N] : 5 ≤ descentConst N := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have h2 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  rw [descentConst]; linarith

theorem inv_descentConst_le_one (N : ℕ) [NeZero N] : (descentConst N)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [five_le_descentConst N])

theorem tendsto_inv_descentConst : Tendsto (fun N : ℕ => (descentConst N)⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp ?_
  unfold descentConst
  have h1 : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  exact tendsto_atTop_add_const_left _ _ ((Real.tendsto_log_atTop.comp h1).const_mul_atTop (by norm_num))

/-- with admissible steps the divergence decreases along the iteration of an empirical law -/
theorem antitone_sinkhornDiv_iterate (ε : Coeff) {N : ℕ} [NeZero N] (x : Fin N → V) (p' : PTwo V) {h : ℕ → ℝ}
    (hh : ∀ j, 0 < h j ∧ h j ≤ (descentConst N)⁻¹) : Antitone fun k => sinkhornDiv ε (iterate ε p' h (empirical x) k) p' := by
  refine antitone_nat_of_succ_le fun k => ?_
  have h1 := (empirical_descent ε (N := N) p').2 (particles ε p' h x k) (h k) (hh k).1
  rw [← step_empirical, ← iterate_empirical] at h1
  have hL : 0 < descentConst N := by linarith [five_le_descentConst N]
  have h2 : h k * descentConst N ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (hh k).2 hL.le
    rwa [inv_mul_cancel₀ hL.ne'] at this
  have h3 : 0 ≤ h k * (1 - h k * descentConst N / 2) *
      ((N : ℝ)⁻¹ * ∑ i, ‖velocity ε (iterate ε p' h (empirical x) k) p' (particles ε p' h x k i)‖ ^ 2) :=
    mul_nonneg (mul_nonneg (hh k).1.le (by linarith)) (by positivity)
  change sinkhornDiv ε (step ε p' (h k) (iterate ε p' h (empirical x) k)) p' ≤ _
  linarith

/-- the times of the iteration cannot jump over an interval of length one -/
theorem exists_time_mem {h : ℕ → ℝ} (hh : ∀ j, h j ≤ 1) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {k : ℕ} (hk : T₀ ≤ time h k) :
    ∃ j ≤ k, T₀ ≤ time h j ∧ time h j ≤ T₀ + 1 := by
  classical
  have hex : ∃ j, T₀ ≤ time h j := ⟨k, hk⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hk, Nat.find_spec hex, ?_⟩
  rcases hj : Nat.find hex with _ | j
  · simp [time]; linarith
  · have h1 := Nat.find_min hex (m := j) (by omega)
    rw [time_succ]
    linarith [hh j, not_le.1 h1]

/-- **global tracking**, uniformly over the lists of points and the targets near `q 0` and `p` -/
theorem IsFlow.exists_global_tracking (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hq : IsFlow (fun _ => ε) p q)
    (hlim : Tendsto q atTop (𝓝 p)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ (x : Fin N → V) (p' : PTwo V),
      dist (empirical x) (q 0) + dist p' p ≤ η → ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ (descentConst N)⁻¹) → ∀ k,
        dist (iterate ε p' h (empirical x) k) (q (time h k)) ≤ δ := by
  obtain ⟨K, hK, hKρ⟩ := exists_isCompact_iterate hm hp ε (q 0)
  obtain ⟨η₁, hη₁, hco⟩ := exists_dist_le_of_sinkhornDiv_le ε hK p (half_pos hδ)
  obtain ⟨A, hA⟩ := hK.bddAbove_image continuous_integral_norm_sq.continuousOn
  set cp := √(∫ y, ‖y‖ ^ 2 ∂p.meas) with hcp
  have hcp0 : 0 ≤ cp := Real.sqrt_nonneg _
  -- a common Lipschitz constant
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 * (√A + 1) + 2 * cp + 2 := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  -- a time after which the flow is near the target
  have hS : Tendsto (fun t => sinkhornDiv ε (q t) p) atTop (𝓝 0) := by
    have := ((continuous_sinkhornDiv ε p).tendsto p).comp hlim
    rwa [sinkhornDiv_self] at this
  obtain ⟨T₀, hT₀, hT₀'⟩ : ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t ≥ T₀, sinkhornDiv ε (q t) p ≤ η₁ / 2 ∧ dist (q t) p ≤ δ / 2 := by
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((hS.eventually (ge_mem_nhds (half_pos hη₁))).and
      ((tendsto_iff_dist_tendsto_zero.1 hlim).eventually (ge_mem_nhds (half_pos hδ))))
    exact ⟨max T 0, le_max_right _ _, fun t ht => hT t ((le_max_left _ _).trans ht)⟩
  obtain ⟨C, hC, hloc⟩ := hq.exists_local_tracking hm hp (T₀ + 1)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min δ (min 1 (η₁ / (8 * L))) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκδ : κ ≤ δ := hκ ▸ min_le_left _ _
  have hκ1 : κ ≤ 1 := hκ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hκL : L * κ ≤ η₁ / 8 := by
    have h1 : κ ≤ η₁ / (8 * L) := hκ ▸ (min_le_right _ _).trans (min_le_right _ _)
    calc L * κ ≤ L * (η₁ / (8 * L)) := by gcongr
      _ = η₁ / 8 := by field_simp
  obtain ⟨η₂, hη₂, hKη⟩ := hKρ (min η₁ 1) (by positivity)
  set θ := κ ^ 2 / (2 * (C + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθC : C * θ ≤ κ ^ 2 / 2 := by
    calc C * θ ≤ (C + 1) * θ := by gcongr; linarith
      _ = κ ^ 2 / 2 := by rw [hθ]; field_simp
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_inv_descentConst.eventually (ge_mem_nhds hθ0))
  refine ⟨min (min 1 η₂) (min θ κ), by positivity, N₀, fun N _ hN x p' hxp h hh k => ?_⟩
  have hd1 : 0 ≤ dist (empirical x) (q 0) := dist_nonneg
  have hd2 : 0 ≤ dist p' p := dist_nonneg
  have b1 := hxp.trans ((min_le_left _ _).trans (min_le_left _ _))
  have b2 := hxp.trans ((min_le_left _ _).trans (min_le_right _ _))
  have b3 := hxp.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b4 := hxp.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL5 := five_le_descentConst N
  have hτ : 0 < (descentConst N)⁻¹ := inv_pos.2 (by linarith)
  have hτ1 := inv_descentConst_le_one N
  -- the local estimate
  have hl (j : ℕ) (hj : time h j ≤ T₀ + 1) : dist (iterate ε p' h (empirical x) j) (q (time h j)) ≤ κ := by
    have h1 := hloc (empirical x) p' (by linarith) (by linarith) _ hτ hτ1 h (fun j => ⟨(hh j).1.le, (hh j).2⟩) j hj
    refine (pow_le_pow_iff_left₀ dist_nonneg hκ0.le two_ne_zero).1 (h1.trans ?_)
    have h2 : dist (empirical x) (q 0) ^ 2 + dist p' p ≤ θ := by nlinarith
    calc C * (dist (empirical x) (q 0) ^ 2 + dist p' p + (descentConst N)⁻¹) ≤ C * (θ + θ) := by
          gcongr; exact hN₀ N hN
      _ ≤ κ ^ 2 := by linarith
  rcases le_total (time h k) (T₀ + 1) with hk | hk
  · exact (hl k hk).trans hκδ
  -- later times
  have hq0 (i : ℕ) : ∃ s ∈ K, dist (iterate ε p' h (empirical x) i) s ≤ min η₁ 1 :=
    hKη (empirical x) p' (by linarith) (by linarith) h (fun j => ⟨(hh j).1.le, (hh j).2.trans hτ1⟩) i
  have hc (i : ℕ) : √(∫ y, ‖y‖ ^ 2 ∂(iterate ε p' h (empirical x) i).meas) ≤ √A + 1 := by
    obtain ⟨s, hs, hd⟩ := hq0 i
    refine (sqrt_integral_sq_le_add_dist _ s).trans (add_le_add (Real.sqrt_le_sqrt (hA (mem_image_of_mem _ hs)))
      (hd.trans (min_le_right _ _)))
  have hcp' : √(∫ y, ‖y‖ ^ 2 ∂p'.meas) ≤ cp + 1 := (sqrt_integral_sq_le_add_dist p' p).trans (by linarith)
  have htar (i : ℕ) : |sinkhornDiv ε (iterate ε p' h (empirical x) i) p' -
      sinkhornDiv ε (iterate ε p' h (empirical x) i) p| ≤ η₁ / 8 := by
    refine (abs_sinkhornDiv_target_sub_le ε _ p' p).trans (le_trans ?_ hκL)
    refine mul_le_mul ?_ (by linarith) dist_nonneg hL0.le
    rw [hL]
    linarith [hc i, Real.sqrt_nonneg A]
  obtain ⟨j, hjk, hj1, hj2⟩ := exists_time_mem (fun j => (hh j).2.trans hτ1) hT₀ (by linarith : T₀ ≤ time h k)
  have h1 := antitone_sinkhornDiv_iterate ε x p' hh hjk
  have h2 : |sinkhornDiv ε (iterate ε p' h (empirical x) j) p - sinkhornDiv ε (q (time h j)) p| ≤ η₁ / 8 := by
    refine (abs_sinkhornDiv_sub_le ε _ _ p).trans (le_trans ?_ hκL)
    have h3 := sqrt_integral_sq_le_add_dist (q (time h j)) (iterate ε p' h (empirical x) j)
    rw [dist_comm] at h3
    refine mul_le_mul ?_ (hl j hj2) dist_nonneg hL0.le
    rw [hL]
    linarith [hc j, hl j hj2]
  have h3 := (hT₀' _ hj1).1
  have h4 : sinkhornDiv ε (iterate ε p' h (empirical x) k) p ≤ η₁ := by
    have h5 := (abs_le.1 (htar k)).1
    have h6 := (abs_le.1 (htar j)).2
    have h7 := (abs_le.1 h2).2
    simp only at h1
    linarith
  obtain ⟨s, hs, hd⟩ := hq0 k
  have h5 := hco s hs _ (hd.trans (min_le_left _ _)) h4
  have h6 := (hT₀' (time h k) (by linarith)).2
  rw [dist_comm] at h6
  exact (dist_triangle _ p _).trans (by linarith)

end SGF
