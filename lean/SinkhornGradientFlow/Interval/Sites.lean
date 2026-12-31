module
public import SinkhornGradientFlow.Interval.SiteCount
import SinkhornGradientFlow.Flow.StationaryDensity
import SinkhornGradientFlow.Empirical.ConditionalCovariance
import Mathlib.Tactic

/-! # Sites of a stationary law different from the target

(sc:count) and the sentence after it, manuscript lines 10844-10879: at most `C (1 + R²)` zeros of the velocity in
`[-R,R]`; every point of the support is isolated and is an atom of `s` and of `a`. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF
variable {s p : PTwo ℝ} {f g fs : ℝ → ℝ} {U : ℝ → ℝ}

theorem IsHeatWeight.gaussian_lineMeasure {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) :
    Integrable (fun y => Real.exp (m / 8 * y ^ 2)) (lineMeasure W) := by
  obtain ⟨hc, K, hK⟩ := h.heatGrowth_weight
  have hm := h.convex.pos
  have hW := h.continuous_W
  rw [integrable_lineMeasure hW]
  refine ((integrable_exp_neg_mul_sq (b := m / 8) (by positivity)).const_mul K).mono' (by fun_prop) (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := hK y
  rw [heatWeight, abs_of_pos (Real.exp_pos _)] at h1
  have e : Real.exp (m / 8 * y ^ 2) * Real.exp (-W y) = Real.exp (y ^ 2 / 2 - W y) * Real.exp (m / 8 * y ^ 2 - y ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e]
  calc _ ≤ K * Real.exp ((1 - m / 2) * y ^ 2 / 2) * Real.exp (m / 8 * y ^ 2 - y ^ 2 / 2) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem gaussian_selfSigma (hs : IsDualPair unitCoeff s s fs fs) :
    ∃ b : ℝ, 0 < b ∧ Integrable (fun y => Real.exp (b * y ^ 2)) (selfSigma s fs) := by
  obtain ⟨b, hb, hG⟩ := hs.exists_gaussian_rowLaw (.inr rfl) 0
  refine ⟨b, hb, ?_⟩
  rw [rowLaw, integrable_tilted_iff (hs.rowFinite (.inr rfl) 0).1] at hG
  rw [selfSigma, integrable_ofReal_exp_withDensity hs.measurable_left.fun_neg]
  refine hG.congr (.of_forall fun y => ?_)
  simp only [unitCoeff, inner_zero_left, div_one, zero_sub, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  ring

/-- **(sc:count)**: the sites in `[-R,R]` are zeros of the velocity, and there are at most `C (1 + R²)` zeros -/
theorem site_count (h : IsLineStationary U s p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ,
    s.meas.support ∩ Icc (-R) R ⊆ {x ∈ Icc (-R) R | velocity unitCoeff s p x = 0} ∧
      {x ∈ Icc (-R) R | velocity unitCoeff s p x = 0}.Finite ∧
      ((s.meas.support ∩ Icc (-R) R).ncard : ℝ) ≤ {x ∈ Icc (-R) R | velocity unitCoeff s p x = 0}.ncard ∧
      ({x ∈ Icc (-R) R | velocity unitCoeff s p x = 0}.ncard : ℝ) ≤ C * (1 + R ^ 2) := by
  obtain ⟨m, C, hm, hC, hW⟩ := h.exists_isHeatWeight
  obtain ⟨f, g, hd⟩ := exists_isDualPair unitCoeff s p
  obtain ⟨fs, hs⟩ := exists_isDualPair_self unitCoeff s
  have w := hW f g hd
  obtain ⟨b, hb, hG⟩ := gaussian_selfSigma hs
  have hG1 : Integrable (fun y => Real.exp (min b (m / 8) * y ^ 2)) (selfSigma s fs) :=
    hG.mono' (by fun_prop) (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; gcongr; exact min_le_left _ _)
  have hG2 : Integrable (fun y => Real.exp (min b (m / 8) * y ^ 2)) (lineMeasure (lineW U s f)) :=
    w.gaussian_lineMeasure.mono' (by fun_prop) (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; gcongr; exact min_le_right _ _)
  set P : ℝ → ℝ := fun x => expInt (lineMeasure (lineW U s f)) (fun _ => 1) 1 x * expInt (selfSigma s fs) (fun _ => 1) 0 x -
    expInt (lineMeasure (lineW U s f)) (fun _ => 1) 0 x * expInt (selfSigma s fs) (fun _ => 1) 1 x with hP
  -- `P = F G V`
  have hPV (x : ℝ) : P x = expInt (lineMeasure (lineW U s f)) (fun _ => 1) 0 x * expInt (selfSigma s fs) (fun _ => 1) 0 x *
      velocity unitCoeff s p x := by
    simp only [hP]
    rw [velocity, condMean_cross_eq h hd, (heatU_eq hd h.potential w zero_le_one).2.1, ← w.add_weightB_one, ← condMean_self_mul hs]
    ring
  have hFG (x : ℝ) : 0 < expInt (lineMeasure (lineW U s f)) (fun _ => 1) 0 x * expInt (selfSigma s fs) (fun _ => 1) 0 x :=
    mul_pos (w.expInt_pos x) (expInt_selfSigma_pos hs x)
  have hne : ∃ z, velocity unitCoeff s p z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h.ne (eq_of_velocity_eq_zero h.hasGaussianMoment_target hcon)
  obtain ⟨z, hz⟩ := hne
  obtain ⟨C', hC', H⟩ := exists_card_zeros_le (b := min b (m / 8)) (by positivity) hG2 hG1 hP
    (z := z) (by rw [hPV]; exact mul_ne_zero (hFG z).ne' hz)
  refine ⟨C', hC', fun R => ?_⟩
  set Z := {x ∈ Icc (-R) R | velocity unitCoeff s p x = 0} with hZ
  have hsub : s.meas.support ∩ Icc (-R) R ⊆ Z := fun x hx => ⟨hx.2, h.stationary x hx.1⟩
  have hcard (T : Finset ℝ) (hT : ↑T ⊆ Z) : (T.card : ℝ) ≤ C' * (1 + R ^ 2) :=
    H R T fun x hx => ⟨(hT hx).1, by rw [hPV, (hT hx).2, mul_zero]⟩
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (C' * (1 + R ^ 2))
    obtain ⟨T, hT, hTn⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have := hcard T hT
    rw [hTn] at this
    linarith
  refine ⟨hsub, hfin, by exact_mod_cast Set.ncard_le_ncard hsub hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card Z hfin]
  exact hcard _ (by simp)

/-- every site is isolated and is an atom of `s` and of `a` -/
theorem site_isolated (h : IsLineStationary U s p) (hs : IsDualPair unitCoeff s s fs fs) {x : ℝ} (hx : x ∈ s.meas.support) :
    (∀ᶠ y in 𝓝[≠] x, y ∉ s.meas.support) ∧ 0 < s.meas {x} ∧ 0 < selfA s fs {x} := by
  obtain ⟨C, -, H⟩ := site_count h
  obtain ⟨h1, h2, -⟩ := H (|x| + 1)
  have hfin := (h2.subset h1).subset (diff_subset (t := {x}))
  have hU : (Icc (-(|x| + 1)) (|x| + 1) \ ((s.meas.support ∩ Icc (-(|x| + 1)) (|x| + 1)) \ {x})) ∈ 𝓝 x := by
    rw [diff_eq]
    refine inter_mem (Icc_mem_nhds (show -(|x| + 1) < x by linarith [neg_abs_le x]) (show x < |x| + 1 by linarith [le_abs_self x])) ?_
    exact hfin.isClosed.isOpen_compl.mem_nhds fun hcon => hcon.2 rfl
  have hiso : ∀ᶠ y in 𝓝[≠] x, y ∉ s.meas.support := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with y hy hyx hys
    exact hy.2 ⟨⟨hys, hy.1⟩, hyx⟩
  have hpos : 0 < s.meas {x} := by
    have h3 := (Measure.mem_support_iff_forall _).1 hx _ hU
    refine h3.trans_le ?_
    refine (measure_mono (t := {x} ∪ s.meas.supportᶜ) fun y hy => ?_).trans ((measure_union_le _ _).trans ?_)
    · by_cases hys : y ∈ s.meas.support
      · left; by_contra hyx; exact hy.2 ⟨⟨hys, hy.1⟩, hyx⟩
      · exact .inr hys
    · rw [Measure.measure_compl_support, add_zero]
  refine ⟨hiso, hpos, ?_⟩
  rw [selfA_eq, withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac]
  exact ENNReal.mul_pos hpos.ne' (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

end SGF
