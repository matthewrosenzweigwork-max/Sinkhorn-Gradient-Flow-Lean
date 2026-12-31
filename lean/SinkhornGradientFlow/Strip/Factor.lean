module
public import SinkhornGradientFlow.Strip.Avg
public import SinkhornGradientFlow.Scaling.BandLimitedApprox
public import SinkhornGradientFlow.Scaling.Solution
import SinkhornGradientFlow.Strip.BandStrip
import SinkhornGradientFlow.Scaling.CutoffLimit
import SinkhornGradientFlow.Scaling.LogCutoff

/-! # A factor with compact Fourier support, with control on a complex strip

Manuscript, l. 7770–7822: the approximation of Lemma 5.11 with a holomorphic extension of the scaling factor. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Strip

section real
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {α s : ℝ} {w : V → ℝ}

/-- passage to logarithms: factors close to `e^w` with all derivatives have close log densities -/
theorem smallJets_log_of_close (hs : 0 < s) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) {U : ℕ → V → ℝ} (hU : ∀ n, ContDiff ℝ ∞ (U n)) {c C : ℝ}
    (hc0 : 0 < c) (hcw : ∀ x, c ≤ Real.exp (w x)) (hlo : ∀ n x, c ≤ U n x) (hhi : ∀ n x, U n x ≤ C) (hS : SmallJets atTop fun n x => U n x - Real.exp (w x)) :
    SmallJets atTop fun n x => Real.log (U n x) + Real.log (avg α s (U n) x) - (w x + Real.log (avg α s (fun y => Real.exp (w y)) x)) := by
  obtain ⟨M, hM⟩ := hwc.exists_bound_of_continuous hw.continuous
  let F : ℕ → V → ℝ := fun n x => Real.log (U n x)
  have hFe : ∀ n, (fun y => Real.exp (F n y)) = U n := fun n => funext fun y => Real.exp_log (hc0.trans_le (hlo n y))
  have hF : ∀ n, ContDiff ℝ ∞ (F n) := fun n => contDiff_log_of_pos (hU n) fun x => hc0.trans_le (hlo n x)
  have hUb : BddJets atTop U := by
    have h1 := hS.bdd.add ((bddJets_of_hasCompactSupport hw hwc).exp (.of_forall fun _ => hw)) (.of_forall fun n => (hU n).sub (Real.contDiff_exp.comp hw))
      (.of_forall fun _ => Real.contDiff_exp.comp hw)
    simpa using h1
  have hFb : BddJets atTop F := hUb.log (.of_forall hU) hc0 (.of_forall hlo)
  set M' := max M (|Real.log c| + |Real.log C|) with hM'
  have hFM : ∀ n x, |F n x| ≤ M' := fun n x => by
    have h1 := Real.log_le_log hc0 (hlo n x)
    have h2 := Real.log_le_log (hc0.trans_le (hlo n x)) (hhi n x)
    refine le_max_of_le_right (abs_le.2 ⟨?_, ?_⟩)
    · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
    · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]
  have hFs : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |F n x - w x| ≤ δ := fun δ hδ => by
    filter_upwards [hS 0 (δ * c) (by positivity)] with n hn x
    have h1 := abs_log_sub_log_le hc0 (hlo n x) (hcw x)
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

end real

variable {d : ℕ} {Q Q' : Set (E d)} {α s ϱ : ℝ} {f v : E d → ℝ}

/-- **l. 7770–7822**: the solution `h = e^v` of the scaling equation, with a holomorphic extension past a strip, is replaced by a function `U` with compact
Fourier support: the logarithm of `U P_α U` stays close to `f` with `j` derivatives on the real space, and `U` and `P_α U` stay close to `h` and `P_α h` on
the smaller strip -/
theorem exists_factor_strip (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hv : IsSolution α s 1 f v)
    {W : Set (CE d)} {F : CE d → ℂ} (hW : IsOpen W) (hF : DifferentiableOn ℂ F W) (hQ : IsCompact Q) (hQ' : IsCompact Q') (hQQ : ∀ x ∈ Q, ∀ y : E d, ‖y‖ ≤ 1 → x + y ∈ Q') (hl : strip Q' ϱ ⊆ W) (hϱ : ϱ ≤ 1 / 8)
    (hvF : ∀ y ∈ Q', F (toC y) = (Real.exp (v y) : ℝ)) (j : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ (U : E d → ℝ) (𝒰 : CE d → ℂ), ContDiff ℝ ∞ U ∧ (∃ c > 0, ∀ x, c ≤ U x) ∧ (∃ C, ∀ x, U x ≤ C) ∧ (∀ c : ℝ, 0 < c → IsFactor fun y => U (c • y)) ∧
      ContDiff ℝ ∞ (fun x => Real.log (U x) + Real.log (avg α s U x) - f x) ∧ (∀ x, JetLe j (fun x => Real.log (U x) + Real.log (avg α s U x) - f x) x e) ∧
      Differentiable ℂ 𝒰 ∧ (∀ x, 𝒰 (toC x) = (U x : ℝ)) ∧ (∀ z ∈ strip Q ϱ, ‖𝒰 z - F z‖ ≤ e) ∧
      ∀ z ∈ strip Q ϱ, ‖avgZ α s U z - avgZ α s (fun y => Real.exp (v y)) z‖ ≤ e := by
  obtain ⟨M, hM⟩ := hv.2.1
  obtain ⟨B, hB⟩ := hQ'.isBounded.exists_norm_le
  have hvs := hv.contDiff hs hf
  have cv := hvs.continuous
  -- the spatial cutoff
  have h1 : ∀ᶠ R in atTop, ∀ k ∈ Finset.range (j + 1), ∀ x, ‖iteratedFDeriv ℝ k (fun x => logCutoff R x * v x +
      Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x) - f x) x‖ ≤ e / 2 :=
    (Finset.eventually_all _).2 fun k _ => approx_f hα hα1 hs hf hfc hv k (e / 2) (by positivity)
  have hwM : ∀ R x, |logCutoff R x * v x| ≤ M := fun R x => by
    rw [abs_mul, abs_of_nonneg (logCutoff_mem R x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (logCutoff_mem R x).2).trans (hM x)
  have h2 : ∀ᶠ R in atTop, 1 < R → ∀ z ∈ strip Q ϱ, ‖avgZ α s (fun y => Real.exp (logCutoff R y * v y)) z - avgZ α s (fun y => Real.exp (v y)) z‖ ≤ e / 2 := by
    let f' : ℝ → E d → ℝ := fun R y => Real.exp (logCutoff (max R 2) y * v y)
    have h3 := tendsto_avgZ_strip hQ (α := α) (s := s) (L := atTop) (f := f') (h := fun y => Real.exp (v y)) (M := Real.exp M)
      (fun R => by have := (contDiff_logCutoff (V := E d) (show 1 < max R 2 by simp)).continuous; fun_prop) (by fun_prop) (fun R x => exp_bdd (hwM _) x) (fun x => exp_bdd hM x)
      (fun x => by
        filter_upwards [eventually_ge_atTop ‖x‖] with R hR
        simp only [f']
        rw [logCutoff_eq_one (by simp) (le_max_of_le_left hR), one_mul]) ϱ (half_pos he)
    filter_upwards [h3, eventually_ge_atTop 2] with R h4 h5 _
    simpa only [f', max_eq_left h5] using h4
  obtain ⟨R, hR, hR2, hR1, hRl⟩ := (h1.and (h2.and ((eventually_gt_atTop 1).and (eventually_ge_atTop B)))).exists
  have hR2 := hR2 hR1
  set w : E d → ℝ := fun x => logCutoff R x * v x with hwd
  have hw : ContDiff ℝ ∞ w := (contDiff_logCutoff hR1).mul hvs
  have hwc : HasCompactSupport w := (hasCompactSupport_logCutoff hR1).mul_right
  have hwM' : ∀ x, |w x| ≤ M := hwM R
  -- the cutoff in frequency
  have hg : ContDiff ℝ ∞ fun x => Real.exp (w x) - 1 := (Real.contDiff_exp.comp hw).sub contDiff_const
  have hgc : HasCompactSupport fun x => Real.exp (w x) - 1 := hwc.comp_left (g := fun t : ℝ => Real.exp t - 1) (by simp)
  obtain ⟨G, GC, hG, hGs, hGF⟩ := exists_band_limited_strip hg hgc hW (hF.sub_const 1) hQ hQ' hQQ hl hϱ fun y hy => by
    rw [hvF y hy, hwd]; beta_reduce
    rw [logCutoff_eq_one hR1 ((hB y hy).trans hRl), one_mul]; push_cast; ring
  set c := Real.exp (-M) / 2 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hGs 0 c hc0)
  let U : ℕ → E d → ℝ := fun n x => 1 + G (n + n₀) x
  have hU : ∀ n, ContDiff ℝ ∞ (U n) := fun n => contDiff_const.add (hG _).1
  have hd : ∀ n x, |U n x - Real.exp (w x)| ≤ c := fun n x => by
    have := (hn₀ (n + n₀) (Nat.le_add_left _ _) x).abs_le
    have e : U n x - Real.exp (w x) = G (n + n₀) x - (Real.exp (w x) - 1) := by simp only [U]; ring
    rwa [e]
  have hcw' : ∀ x, 2 * c ≤ Real.exp (w x) := fun x => by
    rw [hc, mul_div_cancel₀ _ two_ne_zero]; exact Real.exp_le_exp.2 (abs_le.1 (hwM' x)).1
  have hlo : ∀ n x, c ≤ U n x := fun n x => by linarith [(abs_le.1 (hd n x)).1, hcw' x]
  have hhi : ∀ n x, U n x ≤ Real.exp M + c := fun n x => by
    linarith [(abs_le.1 (hd n x)).2, Real.exp_le_exp.2 (abs_le.1 (hwM' x)).2]
  have hS : SmallJets atTop (fun n x => U n x - Real.exp (w x)) := fun k δ hδ => by
    filter_upwards [(tendsto_add_atTop_nat n₀).eventually (hGs k δ hδ)] with n hn x
    have e : (fun x => U n x - Real.exp (w x)) = fun x => G (n + n₀) x - (Real.exp (w x) - 1) := funext fun x => by simp only [U]; ring
    rw [e]; exact hn x
  have hL := smallJets_log_of_close (α := α) hs hw hwc hU hc0 (fun x => by linarith [hcw' x]) hlo hhi hS
  set E := Real.exp ((α / √s) ^ 2 * ϱ ^ 2 / 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  obtain ⟨n, hn, hn1, hn2⟩ := ((hL j (e / 2) (by positivity)).and ((hS 0 (e / 2 / E) (by positivity)).and
    ((tendsto_add_atTop_nat n₀).eventually (hGF e he)))).exists
  have hUe : (fun y => Real.exp (Real.log (U n y))) = U n := funext fun y => Real.exp_log (hc0.trans_le (hlo n y))
  have hUl : ContDiff ℝ ∞ fun x => Real.log (U n x) := contDiff_log_of_pos (hU n) fun x => hc0.trans_le (hlo n x)
  have hUa : ContDiff ℝ ∞ fun x => Real.log (avg α s (U n) x) := by
    have := contDiff_log_avg (α := α) hs hUl.continuous (M := |Real.log c| + |Real.log (Real.exp M + c)|) fun x => abs_le.2 ⟨by
      linarith [Real.log_le_log hc0 (hlo n x), neg_abs_le (Real.log c), abs_nonneg (Real.log (Real.exp M + c))], by
      linarith [Real.log_le_log (hc0.trans_le (hlo n x)) (hhi n x), le_abs_self (Real.log (Real.exp M + c)), abs_nonneg (Real.log c)]⟩
    rwa [hUe] at this
  have hwa : ContDiff ℝ ∞ fun x => Real.log (avg α s (fun y => Real.exp (w y)) x) := contDiff_log_avg hs hw.continuous hwM'
  have hUM : ∀ x, |U n x| ≤ Real.exp M + c := fun x => by rw [abs_of_pos (hc0.trans_le (hlo n x))]; exact hhi n x
  refine ⟨U n, fun z => 1 + GC (n + n₀) z, hU n, ⟨c, hc0, hlo n⟩, ⟨_, hhi n⟩, fun r hr => isFactor_of_bandLimited (hG _).2.1 hc0 (hlo n) hr, (hUl.add hUa).sub hf,
    fun x => ?_, (hG _).2.2.1.const_add 1, fun x => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h3 : JetLe j (fun x => w x + Real.log (avg α s (fun y => Real.exp (w y)) x) - f x) x (e / 2) :=
      fun k hk => hR k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) x
    have h4 := (hn x).add h3 ((hUl.add hUa).sub (hw.add hwa)) ((hw.add hwa).sub hf)
    simpa only [sub_add_sub_cancel, add_halves] using h4
  · beta_reduce; rw [(hG _).2.2.2 x]; simp only [U]; push_cast; rfl
  · have := hn2 z hz
    rwa [show 1 + GC (n + n₀) z - F z = GC (n + n₀) z - (F z - 1) by ring]
  · have h3 : ‖avgZ α s (U n) z - avgZ α s (fun y => Real.exp (w y)) z‖ ≤ e / 2 := by
      refine (norm_avgZ_sub_le (hU n).continuous hUM (Real.contDiff_exp.comp hw).continuous (fun x => (exp_bdd hwM' x).trans (by linarith)) (fun x => (hn1 x).abs_le) z).trans ?_
      calc _ ≤ E * (e / 2 / E) := by
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
            have := hz.2
            gcongr
        _ = e / 2 := by field_simp
    calc _ = ‖(avgZ α s (U n) z - avgZ α s (fun y => Real.exp (w y)) z) + (avgZ α s (fun y => Real.exp (w y)) z - avgZ α s (fun y => Real.exp (v y)) z)‖ := by congr 1; ring
      _ ≤ e / 2 + e / 2 := (norm_add_le _ _).trans (add_le_add h3 (hR2 z hz))
      _ = e := add_halves e

end SGF.Strip
