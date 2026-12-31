module
public import SinkhornGradientFlow.Scaling.CutoffLimit
public import SinkhornGradientFlow.Scaling.BandLimit

/-! # Band-limited factors near a solution of the scaling equation

l. 7567–7580: for fixed `R` there are functions `u₀ → e^{v_R}` in every `C_b^j`, bounded below, with finite Fourier measure of compact support,
and `log u₀ + log P_α u₀ → v_R + log P_α e^{v_R}` in every `C_b^j`. Together with (eq:approx-f) this approximates `f`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {α s : ℝ} {f v w : V → ℝ}

/-- **the cutoff in frequency**, l. 7567–7575 -/
theorem exists_factor_family (hs : 0 < s) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ∃ U : ℕ → V → ℝ, (∀ n, ContDiff ℝ ∞ (U n)) ∧ (∃ c > 0, ∀ n x, c ≤ U n x) ∧ (∃ C, ∀ n x, U n x ≤ C) ∧
      (∀ n, ∀ c : ℝ, 0 < c → IsFactor fun y => U n (c • y)) ∧ SmallJets atTop (fun n x => U n x - Real.exp (w x)) ∧
      SmallJets atTop fun n x => Real.log (U n x) + Real.log (avg α s (U n) x) - (w x + Real.log (avg α s (fun y => Real.exp (w y)) x)) := by
  obtain ⟨M, hM⟩ := hwc.exists_bound_of_continuous hw.continuous
  have hg : ContDiff ℝ ∞ fun x => Real.exp (w x) - 1 := (Real.contDiff_exp.comp hw).sub contDiff_const
  have hgc : HasCompactSupport fun x => Real.exp (w x) - 1 := hwc.comp_left (g := fun t : ℝ => Real.exp t - 1) (by simp)
  obtain ⟨G, hG, hGs⟩ := exists_band_limited hg hgc
  set c := Real.exp (-M) / 2 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hGs 0 c hc0)
  let U : ℕ → V → ℝ := fun n x => 1 + G (n + n₀) x
  have hU : ∀ n, ContDiff ℝ ∞ (U n) := fun n => contDiff_const.add (hG _).1
  have hd : ∀ n x, |U n x - Real.exp (w x)| ≤ c := fun n x => by
    have := (hn₀ (n + n₀) (Nat.le_add_left _ _) x).abs_le
    have e : U n x - Real.exp (w x) = G (n + n₀) x - (Real.exp (w x) - 1) := by simp only [U]; ring
    rwa [e]
  have hlo : ∀ n x, c ≤ U n x := fun n x => by
    have h1 := (abs_le.1 (hd n x)).1
    have h2 : Real.exp (-M) ≤ Real.exp (w x) := Real.exp_le_exp.2 (abs_le.1 (hM x)).1
    linarith
  have hhi : ∀ n x, U n x ≤ Real.exp M + c := fun n x => by
    have h1 := (abs_le.1 (hd n x)).2
    have h2 : Real.exp (w x) ≤ Real.exp M := Real.exp_le_exp.2 (abs_le.1 (hM x)).2
    linarith
  have hS : SmallJets atTop (fun n x => U n x - Real.exp (w x)) := fun k δ hδ => by
    filter_upwards [(tendsto_add_atTop_nat n₀).eventually (hGs k δ hδ)] with n hn x
    have e : (fun x => U n x - Real.exp (w x)) = fun x => G (n + n₀) x - (Real.exp (w x) - 1) := funext fun x => by simp only [U]; ring
    rw [e]; exact hn x
  refine ⟨U, hU, ⟨c, hc0, hlo⟩, ⟨_, hhi⟩, fun n r hr => isFactor_of_bandLimited (hG _).2 hc0 (hlo n) hr, hS, ?_⟩
  -- passage to logarithms
  let F : ℕ → V → ℝ := fun n x => Real.log (U n x)
  have hFe : ∀ n, (fun y => Real.exp (F n y)) = U n := fun n => funext fun y => Real.exp_log (hc0.trans_le (hlo n y))
  have hF : ∀ n, ContDiff ℝ ∞ (F n) := fun n => contDiff_log_of_pos (hU n) fun x => hc0.trans_le (hlo n x)
  have hUb : BddJets atTop U := by
    have h1 := hS.bdd.add ((bddJets_of_hasCompactSupport hw hwc).exp (.of_forall fun _ => hw)) (.of_forall fun n => (hU n).sub (Real.contDiff_exp.comp hw))
      (.of_forall fun _ => Real.contDiff_exp.comp hw)
    simpa using h1
  have hFb : BddJets atTop F := hUb.log (.of_forall hU) hc0 (.of_forall hlo)
  set M' := max M (|Real.log c| + |Real.log (Real.exp M + c)|) with hM'
  have hFM : ∀ n x, |F n x| ≤ M' := fun n x => by
    have h1 := Real.log_le_log hc0 (hlo n x)
    have h2 := Real.log_le_log (hc0.trans_le (hlo n x)) (hhi n x)
    refine le_max_of_le_right (abs_le.2 ⟨?_, ?_⟩)
    · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log (Real.exp M + c))]
    · linarith [le_abs_self (Real.log (Real.exp M + c)), abs_nonneg (Real.log c)]
  have hFs : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |F n x - w x| ≤ δ := fun δ hδ => by
    filter_upwards [hS 0 (δ * c) (by positivity)] with n hn x
    have h1 := abs_log_sub_log_le hc0 (hlo n x) (show c ≤ Real.exp (w x) by
      have : Real.exp (-M) ≤ Real.exp (w x) := Real.exp_le_exp.2 (abs_le.1 (hM x)).1
      linarith [Real.exp_pos (-M)])
    rw [Real.log_exp] at h1
    exact h1.trans ((div_le_iff₀ hc0).2 (hn x).abs_le)
  have hP := bddJets_log_avg (L := atTop) (α := α) hs (fun n => (hF n).continuous) (.of_forall hFM)
  have hP' : ∀ n, ContDiff ℝ ∞ fun x => Real.log (avg α s (fun y => Real.exp (F n y)) x) := fun n => contDiff_log_avg hs (hF n).continuous (hFM n)
  have hQ := bddJets_log_avg (ι := ℕ) (L := atTop) (α := α) hs (fun _ => hw.continuous) (.of_forall fun _ => hM)
  have hQ' : ContDiff ℝ ∞ fun x => Real.log (avg α s (fun y => Real.exp (w y)) x) := contDiff_log_avg hs hw.continuous hM
  have hall := (hFb.add hP (.of_forall hF) (.of_forall hP')).sub ((bddJets_of_hasCompactSupport hw hwc).add hQ (.of_forall fun _ => hw) (.of_forall fun _ => hQ'))
    (.of_forall fun n => (hF n).add (hP' n)) (.of_forall fun _ => hw.add hQ')
  have hfin := SmallJets.of_bdd hall (.of_forall fun n => ((hF n).add (hP' n)).sub (hw.add hQ')) fun δ hδ => by
    filter_upwards [hFs (δ / 2) (by positivity)] with n hn x
    have h1 := abs_log_avg_sub_le (α := α) (s := s) (hF n).continuous hw.continuous (hFM n) hM hn x
    have h2 := hn x
    rw [Real.norm_eq_abs, add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith)
  simpa only [hFe] using hfin

/-- one step of the approximation: a factor whose background log-density is close to `f` with `j` derivatives -/
theorem exists_factor_near (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (j : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ U : V → ℝ, ContDiff ℝ ∞ U ∧ (∃ c > 0, ∀ x, c ≤ U x) ∧ (∃ C, ∀ x, U x ≤ C) ∧ (∀ c : ℝ, 0 < c → IsFactor fun y => U (c • y)) ∧
      ContDiff ℝ ∞ (fun x => Real.log (U x) + Real.log (avg α s U x) - f x) ∧
      ∀ x, JetLe j (fun x => Real.log (U x) + Real.log (avg α s U x) - f x) x e := by
  obtain ⟨v, hv⟩ := exists_solution_one (V := V) hα hα1 hs hf hfc
  obtain ⟨M, hM⟩ := hv.2.1
  have hvs := hv.contDiff hs hf
  have h1 : ∀ᶠ R in atTop, ∀ k ∈ Finset.range (j + 1), ∀ x, ‖iteratedFDeriv ℝ k (fun x => logCutoff R x * v x +
      Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x) - f x) x‖ ≤ e / 2 :=
    (Finset.eventually_all _).2 fun k _ => approx_f hα hα1 hs hf hfc hv k (e / 2) (by positivity)
  obtain ⟨R, hR, hR1⟩ := (h1.and (eventually_gt_atTop 1)).exists
  have hw : ContDiff ℝ ∞ fun x => logCutoff R x * v x := (contDiff_logCutoff hR1).mul hvs
  have hwc : HasCompactSupport fun x => logCutoff R x * v x := (hasCompactSupport_logCutoff hR1).mul_right
  obtain ⟨U, hU, ⟨c, hc, hlo⟩, ⟨C, hhi⟩, hfac, -, hS⟩ := exists_factor_family (α := α) hs hw hwc
  obtain ⟨n, hn⟩ := (hS j (e / 2) (by positivity)).exists
  have hUe : (fun y => Real.exp (Real.log (U n y))) = U n := funext fun y => Real.exp_log (hc.trans_le (hlo n y))
  have hUl : ContDiff ℝ ∞ fun x => Real.log (U n x) := contDiff_log_of_pos (hU n) fun x => hc.trans_le (hlo n x)
  have hUa : ContDiff ℝ ∞ fun x => Real.log (avg α s (U n) x) := by
    have := contDiff_log_avg (α := α) hs hUl.continuous (M := |Real.log c| + |Real.log C|) fun x => abs_le.2 ⟨by
      linarith [Real.log_le_log hc (hlo n x), neg_abs_le (Real.log c), abs_nonneg (Real.log C)], by
      linarith [Real.log_le_log (hc.trans_le (hlo n x)) (hhi n x), le_abs_self (Real.log C), abs_nonneg (Real.log c)]⟩
    rwa [hUe] at this
  have hwa : ContDiff ℝ ∞ fun x => Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x) := by
    obtain ⟨N, hN⟩ := hwc.exists_bound_of_continuous hw.continuous
    exact contDiff_log_avg hs hw.continuous hN
  refine ⟨U n, hU n, ⟨c, hc, hlo n⟩, ⟨C, hhi n⟩, hfac n, (hUl.add hUa).sub hf, fun x => ?_⟩
  have h2 : JetLe j (fun x => logCutoff R x * v x + Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x) - f x) x (e / 2) :=
    fun k hk => hR k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) x
  have h3 := (hn x).add h2 ((hUl.add hUa).sub (hw.add hwa)) ((hw.add hwa).sub hf)
  simpa only [sub_add_sub_cancel, add_halves] using h3

end SGF.Scaling
