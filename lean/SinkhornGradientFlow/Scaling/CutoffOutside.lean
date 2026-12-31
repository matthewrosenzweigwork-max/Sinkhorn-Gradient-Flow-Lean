module
public import SinkhornGradientFlow.Scaling.CutoffLimit

/-! # The cutoff potential far from the origin

l. 7543–7566: on `|x| > R/2` all derivatives of `v_R = χ_R v` and of `log P_α(e^{v_R})` of positive order tend uniformly to zero, and
`v_R(x) + v_R(αx) → 0`, `log P_α(e^{v_R})(x) = v_R(αx) + o(1)` uniformly. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {α s : ℝ} {f v : V → ℝ}

/-- the derivatives of positive order of `v_R` tend to zero, uniformly on `|x| > R/2` -/
theorem cutoff_mul_outside (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hv : IsSolution α s 1 f v)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ x, R / 2 < ‖x‖ → ‖iteratedFDeriv ℝ k (fun x => logCutoff R x * v x) x‖ ≤ δ := by
  obtain ⟨C, hC⟩ := scaling_decay (V := V) hα hα1 hs hf hfc
  obtain ⟨-, -, b3, -, b5⟩ := hC v hv
  have hvs := hv.contDiff hs hf
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (b3 0)
  -- each term of the Leibniz formula is small
  have hterm : ∀ i ∈ Finset.range (k + 1), ∀ᶠ R in atTop, ∀ x : V, R / 2 < ‖x‖ →
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (logCutoff R) x‖ * ‖iteratedFDeriv ℝ (k - i) v x‖ ≤ δ / (k + 1) := fun i hi => by
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hch : (0 : ℝ) < k.choose i := by exact_mod_cast Nat.choose_pos hik
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have h1 := (b5 k hk).norm
      rw [norm_zero] at h1
      have h2 : ∀ᶠ x in Bornology.cobounded V, ‖iteratedFDeriv ℝ k v x‖ ≤ δ / (k + 1) := h1.eventually (Iic_mem_nhds (by positivity))
      obtain ⟨r, -, hr⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : V)).eventually_iff.1 h2
      filter_upwards [eventually_ge_atTop (2 * r)] with R hR x hx
      have h3 := hr (show x ∈ (Metric.closedBall (0 : V) r)ᶜ by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith)
      rw [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero, Real.norm_of_nonneg (logCutoff_mem R x).1, Nat.sub_zero]
      exact (mul_le_of_le_one_left (norm_nonneg _) (logCutoff_mem R x).2).trans h3
    · obtain ⟨C₁, hC₁, h1⟩ := exists_logCutoff_bound (V := V) hi0
      obtain ⟨B, hB⟩ : ∃ B ≥ 0, ∀ x, ‖iteratedFDeriv ℝ (k - i) v x‖ ≤ B := by
        have h2 := IsSolution.bddJets (L := (atTop : Filter ℕ)) hs hf hfc (θ := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ => hv) (fun _ => b3) (k - i)
        obtain ⟨B, hB1, hB⟩ := h2
        obtain ⟨n, hn⟩ := Filter.Eventually.exists hB
        exact ⟨B, zero_le_one.trans hB1, fun x => hn x _ le_rfl⟩
      have h3 : Tendsto (fun R => (k.choose i : ℝ) * (C₁ / Real.log R) * B) atTop (𝓝 ((k.choose i : ℝ) * 0 * B)) :=
        ((Real.tendsto_log_atTop.const_div_atTop C₁).const_mul _).mul_const B
      rw [mul_zero, zero_mul] at h3
      filter_upwards [eventually_ge_atTop (Real.exp 1), h3.eventually (Iic_mem_nhds (show 0 < δ / (k + 1) by positivity))] with R hR hR' x _
      refine le_trans ?_ hR'
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h1 R hR x).2 hch.le) (hB.2 x) (norm_nonneg _)
        (mul_nonneg hch.le ((norm_nonneg _).trans (h1 R hR x).2))
  filter_upwards [(Finset.eventually_all _).2 hterm, eventually_gt_atTop 1] with R hR hR1 x hx
  refine (norm_iteratedFDeriv_mul_le (contDiff_logCutoff hR1) hvs x (by exact_mod_cast le_top)).trans ?_
  refine (Finset.sum_le_sum fun i hi => hR i hi x hx).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- **the region `|x| > R/2`** in the proof of (eq:approx-f) -/
theorem cutoff_outside (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hv : IsSolution α s 1 f v) :
    (∀ k : ℕ, 1 ≤ k → ∀ δ > 0, ∀ᶠ R in atTop, ∀ x, R / 2 < ‖x‖ →
      ‖iteratedFDeriv ℝ k (fun x => logCutoff R x * v x) x‖ ≤ δ ∧
      ‖iteratedFDeriv ℝ k (fun x => Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x)) x‖ ≤ δ) ∧
    ∀ δ > 0, ∀ᶠ R in atTop, ∀ x, R / 2 < ‖x‖ →
      |logCutoff R x * v x + logCutoff R (α • x) * v (α • x)| ≤ δ ∧
      |Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x) - logCutoff R (α • x) * v (α • x)| ≤ δ := by
  obtain ⟨M, hM⟩ := hv.2.1
  have hvs := hv.contDiff hs hf
  obtain ⟨Rf, hRf⟩ := hfc.isBounded.exists_norm_le
  have hnt : ∀ {R : ℝ} {x : V}, 2 * Rf < R → R / 2 < ‖x‖ → x ∉ tsupport f := fun h1 h2 h => by linarith [hRf _ h]
  constructor
  · intro k hk δ hδ
    filter_upwards [cutoff_mul_outside hα hα1 hs hf hfc hv hk (half_pos hδ), approx_f hα hα1 hs hf hfc hv k (δ / 2) (half_pos hδ),
      eventually_gt_atTop (2 * Rf), eventually_gt_atTop 1] with R h1 h2 h3 h4 x hx
    refine ⟨(h1 x hx).trans (by linarith), ?_⟩
    have hw : ContDiff ℝ ∞ fun x => logCutoff R x * v x := (contDiff_logCutoff h4).mul hvs
    have hwM : ∀ x, |logCutoff R x * v x| ≤ M := fun x => by
      rw [abs_mul, abs_of_nonneg (logCutoff_mem R x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (logCutoff_mem R x).2).trans (hM x)
    have hP := contDiff_log_avg (α := α) hs hw.continuous hwM
    have hk' : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have e1 : iteratedFDeriv ℝ k f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hnt h3 hx (tsupport_iteratedFDeriv_subset k h)
    have e2 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := k) (x := x) ((hw.add hP).of_le hk').contDiffAt (hf.of_le hk').contDiffAt
    have e3 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := k) (x := x) (hw.of_le hk').contDiffAt (hP.of_le hk').contDiffAt
    have h5 := h2 x
    have e4 : iteratedFDeriv ℝ k (fun x => Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x)) x =
        iteratedFDeriv ℝ k (fun x => logCutoff R x * v x + Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x) - f x) x -
          iteratedFDeriv ℝ k (fun x => logCutoff R x * v x) x := by
      refine (eq_sub_of_add_eq' ?_)
      refine e3.symm.trans ?_
      refine Eq.trans ?_ e2.symm
      rw [e1, sub_zero]
      rfl
    rw [e4]
    exact (norm_sub_le _ _).trans (by linarith [h1 x hx])
  · intro δ hδ
    obtain ⟨C, hC⟩ := scaling_decay (V := V) hα hα1 hs hf hfc
    obtain ⟨-, b2, b3, -, -⟩ := hC v hv
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (b3 0)
    obtain ⟨C₂, hC₂, h2⟩ := exists_logCutoff_sub_le (V := V) hα
    have l1 : Tendsto (fun R : ℝ => C / √(R / 2) + C₂ / Real.log R * C) atTop (𝓝 (0 + 0 * C)) :=
      ((Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const two_pos)).const_div_atTop C).add ((Real.tendsto_log_atTop.const_div_atTop C₂).mul_const C)
    rw [zero_mul, add_zero] at l1
    filter_upwards [l1.eventually (Iic_mem_nhds (half_pos hδ)), approx_f hα hα1 hs hf hfc hv 0 (δ / 2) (half_pos hδ), eventually_gt_atTop (2 * Rf),
      eventually_gt_atTop 1] with R h1 h3 h4 h5 x hx
    have hx0 : 0 < √(R / 2) := Real.sqrt_pos.2 (by linarith)
    have a1 : |v x + v (α • x)| ≤ C / √(R / 2) := (le_div_iff₀ hx0).2
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.le) (abs_nonneg _)).trans (b2 x))
    have a2 : |logCutoff R x * v x + logCutoff R (α • x) * v (α • x)| ≤ δ / 2 := by
      have e : logCutoff R x * v x + logCutoff R (α • x) * v (α • x) =
        logCutoff R x * (v x + v (α • x)) + (logCutoff R (α • x) - logCutoff R x) * v (α • x) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) h1)
      · rw [abs_mul, abs_of_nonneg (logCutoff_mem R x).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (logCutoff_mem R x).2).trans a1
      · rw [abs_mul]
        exact mul_le_mul (h2 R h5 x) (b3 _) (abs_nonneg _) ((abs_nonneg _).trans (h2 R h5 x))
    refine ⟨a2.trans (by linarith), ?_⟩
    have a3 := h3 x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, image_eq_zero_of_notMem_tsupport (hnt h4 hx), sub_zero] at a3
    have e : Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x) - logCutoff R (α • x) * v (α • x) =
      (logCutoff R x * v x + Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x)) -
        (logCutoff R x * v x + logCutoff R (α • x) * v (α • x)) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)

end SGF.Scaling
