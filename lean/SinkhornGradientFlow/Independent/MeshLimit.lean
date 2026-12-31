module
public import SinkhornGradientFlow.Independent.DerivLog

/-! # From the mesh to the bridges (N245, manuscript l. 11379–11400)

The strict negativity of a minimal gap, which the source takes from the reflection
formula, is `ae_ordered_of_monotone` -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ}

/-- right Riemann sums on meshes whose width tends to zero -/
theorem tendsto_riemann_mesh {m : ℕ → ℕ} {t : ∀ n, Fin (m n + 1) → I} (ht : ∀ n, StrictMono (t n))
    (h0 : ∀ n, t n 0 = 0) (h1 : ∀ n, t n (Fin.last _) = 1)
    (hmesh : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j : Fin (m n), (t n j.succ : ℝ) - t n j.castSucc ≤ δ)
    {f : I → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∑ j : Fin (m n), ((t n j.succ : ℝ) - t n j.castSucc) * f (t n j.succ)) atTop
      (𝓝 (∫ s : I, f s)) := by
  set F : ℝ → ℝ := fun s => f (projIcc 0 1 zero_le_one s) with hF
  have cF : Continuous F := hf.comp continuous_projIcc
  have e : ∫ s : I, f s = ∫ s in (0 : ℝ)..1, F s := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc F]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [hF, projIcc_val]
  rw [e, Metric.tendsto_atTop]
  intro ε ε0
  have u : UniformContinuousOn F (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous cF.continuousOn
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff_le.1 u (ε / 2) (half_pos ε0)
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hmesh δ δ0)
  refine ⟨n0, fun n hn => ?_⟩
  set a : ℕ → ℝ := fun k => (t n ⟨min k (m n), Nat.lt_succ_of_le (min_le_right _ _)⟩ : ℝ) with ha
  have a1 (j : Fin (m n)) : a j = t n j.castSucc := by
    have : (⟨min (j : ℕ) (m n), Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m n + 1)) = j.castSucc :=
      Fin.ext (min_eq_left j.2.le)
    simp only [ha, this]
  have a2 (j : Fin (m n)) : a (j + 1) = t n j.succ := by
    have : (⟨min ((j : ℕ) + 1) (m n), Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m n + 1)) = j.succ :=
      Fin.ext (min_eq_left j.2)
    simp only [ha, this]
  have aend : a 0 = 0 ∧ a (m n) = 1 := by
    have z : (⟨min 0 (m n), Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m n + 1)) = 0 := Fin.ext (by simp)
    have w : (⟨min (m n) (m n), Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m n + 1)) = Fin.last (m n) :=
      Fin.ext (by simp)
    simp only [ha, z, w, h0, h1]
    exact ⟨rfl, rfl⟩
  have split : ∫ s in (0 : ℝ)..1, F s = ∑ j : Fin (m n), ∫ s in (t n j.castSucc : ℝ)..t n j.succ, F s := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F) (a := a) (n := m n)
      fun k _ => cF.intervalIntegrable _ _
    rw [aend.1, aend.2] at this
    rw [← this, ← Fin.sum_univ_eq_sum_range (fun k => ∫ s in a k..a (k + 1), F s)]
    exact Finset.sum_congr rfl fun j _ => by rw [a1, a2]
  have le (j : Fin (m n)) : (t n j.castSucc : ℝ) ≤ t n j.succ := (ht n j.castSucc_lt_succ).le
  have one (j : Fin (m n)) : ‖((t n j.succ : ℝ) - t n j.castSucc) * f (t n j.succ) -
      ∫ s in (t n j.castSucc : ℝ)..t n j.succ, F s‖ ≤ ε / 2 * ((t n j.succ : ℝ) - t n j.castSucc) := by
    have v : f (t n j.succ) = F (t n j.succ) := by simp only [hF, projIcc_val]
    have c : ((t n j.succ : ℝ) - t n j.castSucc) * f (t n j.succ) =
        ∫ _ in (t n j.castSucc : ℝ)..t n j.succ, F (t n j.succ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, v]
    rw [c, ← intervalIntegral.integral_sub intervalIntegrable_const (cF.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun s hs => ?_).trans_eq ?_
    · rw [uIoc_of_le (le j)] at hs
      have hs' := Ioc_subset_Icc_self hs
      have mem : s ∈ Icc (0 : ℝ) 1 := ⟨(t n j.castSucc).2.1.trans hs'.1, hs'.2.trans (t n j.succ).2.2⟩
      have := hδ (t n j.succ) (t n j.succ).2 s mem (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs'.2)]
        exact (sub_le_sub_left hs'.1 _).trans (hn0 n hn j))
      rwa [dist_eq_norm] at this
    · rw [abs_of_nonneg (sub_nonneg.2 (le j))]
  rw [dist_eq_norm, split, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => one j)) ?_
  have tot : ∑ j : Fin (m n), ((t n j.succ : ℝ) - t n j.castSucc) = 1 := by
    rw [fin_telescope fun k => (t n k : ℝ), h0, h1]
    simp
  rw [← Finset.mul_sum, tot, mul_one]
  exact half_lt_self ε0

/-- a mesh of small width has a point near every time -/
theorem exists_mesh_near {m : ℕ} {t : Fin (m + 1) → I} (h0 : t 0 = 0) (h1 : t (Fin.last _) = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ j : Fin m, (t j.succ : ℝ) - t j.castSucc ≤ δ) (s : I) : ∃ k, |(t k : ℝ) - s| ≤ δ := by
  classical
  set T := Finset.univ.filter fun k => t k ≤ s with hT
  have ne : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h0]; exact s.2.1⟩⟩
  set k := T.max' ne with hk
  have ks : t k ≤ s := (Finset.mem_filter.1 (T.max'_mem ne)).2
  refine Fin.lastCases (motive := fun j => j = k → ∃ k, |(t k : ℝ) - s| ≤ δ) (fun e => ?_) (fun j e => ?_) k rfl
  · have : s = 1 := le_antisymm s.2.2 (by rw [← h1, e]; exact ks)
    exact ⟨Fin.last m, by rw [h1, this]; simpa using hδ⟩
  · have lt : s < t j.succ := by
      by_contra h
      have : j.succ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 h⟩
      have := T.le_max' _ this
      rw [← hk, ← e] at this
      exact absurd this (not_le.2 j.castSucc_lt_succ)
    have a : (t j.castSucc : ℝ) ≤ s := by rw [e]; exact ks
    refine ⟨j.castSucc, ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 a)]
    exact (sub_le_sub_right (show (s : ℝ) ≤ t j.succ from lt.le) _).trans (hm j)

/-- **l. 11379-11400**: the passage from the mesh to the bridges, for a bounded function of the paths. `t n` is a
mesh of `[0,1]` with `m n` intervals; order is required at its times only -/
theorem mesh_limit {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y : Fin l → ℝ} (hX : StrictMono X)
    (hY : StrictMono Y) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {m : ℕ → ℕ} {t : ∀ n, Fin (m n + 1) → I} (ht : ∀ n, StrictMono (t n))
    (h0 : ∀ n, t n 0 = 0) (h1 : ∀ n, t n (Fin.last _) = 1)
    (hmesh : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j : Fin (m n), (t n j.succ : ℝ) - t n j.castSucc ≤ δ)
    {f : (Fin l → C(I, ℝ)) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ w, |f w| ≤ M) :
    let On (n : ℕ) : Set (Fin l → C(I, ℝ)) := {w | ∀ j, StrictMono (pathAt X Y w (t n j))}
    let Hn (n : ℕ) (w : Fin l → C(I, ℝ)) : ℝ :=
      ∑ j : Fin (m n), ((t n j.succ : ℝ) - t n j.castSucc) * ∑ i, D (t n j.succ) (pathAt X Y w (t n j.succ) i)
    Tendsto (fun n => (∫ w in On n, f w * Real.exp (θ * Hn n w) ∂freeLaw l) / ∫ w in On n, Real.exp (θ * Hn n w) ∂freeLaw l)
      atTop (𝓝 (∫ w, f w ∂tiltedLaw D θ X Y)) := by
  intro On Hn
  set C' := Real.exp |(l : ℝ) * C| with hC'
  set e : (Fin l → C(I, ℝ)) → ℝ := fun w => Real.exp (θ * pathH D X Y w) with he
  have cp (s : I) (i : Fin l) : Continuous fun w : Fin l → C(I, ℝ) => pathAt X Y w s i := by
    unfold pathAt; fun_prop
  have cD (s : I) : Continuous fun x => D s x :=
    hD.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨s.2, mem_univ _⟩
  have mOn (n : ℕ) : MeasurableSet (On n) := by
    have e : On n = ⋂ j, ⋂ a : Fin l, ⋂ b : Fin l, {w | a < b → pathAt X Y w (t n j) a < pathAt X Y w (t n j) b} := by
      ext w
      simp only [On, mem_ofPred_eq, mem_iInter, StrictMono]
    rw [e]
    refine .iInter fun j => .iInter fun a => .iInter fun b => ?_
    by_cases h : a < b
    · simpa [h] using measurableSet_lt (cp (t n j) a).measurable (cp (t n j) b).measurable
    · simp [h]
  have cH (n : ℕ) : Continuous (Hn n) := continuous_finsetSum _ fun j _ => continuous_const.mul
    (continuous_finsetSum _ fun i _ => (cD _).comp (cp _ i))
  have Hle (n : ℕ) (w) : Hn n w ≤ l * C := by
    have tot : ∑ j : Fin (m n), ((t n j.succ : ℝ) - t n j.castSucc) = 1 := by
      rw [fin_telescope fun k => (t n k : ℝ), h0, h1]
      simp
    refine (Finset.sum_le_sum (g := fun j : Fin (m n) => ((t n j.succ : ℝ) - t n j.castSucc) * (l * C))
      fun j _ => ?_).trans_eq ?_
    · refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => hD.le _ (t n j.succ).2 _).trans_eq (by simp))
        (sub_nonneg.2 (show (t n j.castSucc : ℝ) ≤ t n j.succ from (ht n j.castSucc_lt_succ).le))
    · rw [← Finset.sum_mul, tot, one_mul]
  have ele (n : ℕ) (w) : Real.exp (θ * Hn n w) ≤ C' := by
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (Hle n w) hθ.1).trans ?_)
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hθ.1).trans (mul_le_of_le_one_left (abs_nonneg _) hθ.2)
  have lim : ∀ᵐ w ∂freeLaw l, Tendsto (fun n => Real.exp (θ * Hn n w)) atTop (𝓝 (e w)) ∧
      ∀ᶠ n in atTop, (w ∈ On n ↔ w ∈ ordered X Y) := by
    refine (ae_ordered_of_monotone hX hY).mono fun w hw => ⟨?_, ?_⟩
    · have c : Continuous fun s : I => ∑ i, D s (pathAt X Y w s i) :=
        continuous_finsetSum _ fun i _ => continuous_potential_time hD.continuousOn X Y w i
      exact (Real.continuous_exp.tendsto _).comp ((tendsto_riemann_mesh ht h0 h1 hmesh c).const_mul θ)
    by_cases ho : w ∈ ordered X Y
    · exact .of_forall fun n => iff_of_true (fun j => ho (t n j)) ho
    have nm : ¬∀ s : I, Monotone (pathAt X Y w s) := fun h => ho (hw h)
    simp only [Monotone, not_forall, exists_prop, not_le] at nm
    obtain ⟨s, i, j, hij, hlt⟩ := nm
    have ct (i : Fin l) : Continuous fun s : I => pathAt X Y w s i := by
      unfold pathAt; fun_prop
    have o : ∀ᶠ u in 𝓝 s, pathAt X Y w u j < pathAt X Y w u i :=
      (ct j).continuousAt.eventually_lt (ct i).continuousAt hlt
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 o
    filter_upwards [hmesh (δ / 2) (half_pos δ0)] with n hn
    refine iff_of_false (fun h => ?_) ho
    obtain ⟨k, hk⟩ := exists_mesh_near (h0 n) (h1 n) (half_pos δ0).le hn s
    have := hδ (show dist (t n k) s < δ by
      rw [Subtype.dist_eq, Real.dist_eq]; exact hk.trans_lt (half_lt_self δ0))
    exact absurd ((h k).monotone hij) (not_le.2 this)
  have dct (g : (Fin l → C(I, ℝ)) → ℝ) (mg : Measurable g) (M' : ℝ) (hg : ∀ w, |g w| ≤ M') :
      Tendsto (fun n => ∫ w in On n, g w * Real.exp (θ * Hn n w) ∂freeLaw l) atTop
        (𝓝 (∫ w in ordered X Y, g w * e w ∂freeLaw l)) := by
    have M0 : 0 ≤ M' := (abs_nonneg _).trans (hg fun _ => 0)
    simp_rw [← integral_indicator (mOn _)]
    rw [← integral_indicator (isOpen_ordered X Y).measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun _ => M' * C')
      (fun n => ((mg.mul (Real.measurable_exp.comp ((cH n).measurable.const_mul θ))).indicator
        (mOn n)).aestronglyMeasurable) (integrable_const _) (fun n => .of_forall fun w => ?_) (lim.mono fun w h => ?_)
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_mul (hg w) (ele n w) (Real.exp_pos _).le M0
    by_cases ho : w ∈ ordered X Y
    · rw [indicator_of_mem ho]
      refine (h.1.const_mul (g w)).congr' (h.2.mono fun n hn => ?_)
      exact (indicator_of_mem (hn.2 ho) fun w => g w * Real.exp (θ * Hn n w)).symm
    · rw [indicator_of_notMem ho]
      refine tendsto_const_nhds.congr' (h.2.mono fun n hn => ?_)
      exact (indicator_of_notMem (fun h' => ho (hn.1 h')) fun w => g w * Real.exp (θ * Hn n w)).symm
  have num := dct f hf M hM
  have den := dct (fun _ => 1) measurable_const 1 fun _ => by simp
  simp only [one_mul] at den
  have P := (karlin_mcgregor hD hX hY).2.1
  have ie : Integrable e (freeLaw l) := integrable_exp_pathH hD.continuousOn hD.le hθ.1 Y X
  have pos : 0 < ∫ w in ordered X Y, e w ∂freeLaw l := by
    have : NeZero ((freeLaw l).restrict (ordered X Y)) := ⟨fun h => P.ne' (Measure.restrict_eq_zero.1 h)⟩
    exact integral_exp_pos ie.restrict
  have c0 : ((freeLaw l (ordered X Y))⁻¹).toReal ≠ 0 := by
    rw [ENNReal.toReal_inv]
    exact inv_ne_zero (ENNReal.toReal_pos P.ne' (measure_ne_top _ _)).ne'
  have law (g : (Fin l → C(I, ℝ)) → ℝ) : ∫ w, g w ∂orderedLaw X Y =
      ((freeLaw l (ordered X Y))⁻¹).toReal * ∫ w in ordered X Y, g w ∂freeLaw l := by
    rw [orderedLaw, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  have val : ∫ w, f w ∂tiltedLaw D θ X Y =
      (∫ w in ordered X Y, f w * e w ∂freeLaw l) / ∫ w in ordered X Y, e w ∂freeLaw l := by
    rw [tiltedLaw, integral_tilted]
    have a : (fun w => (Real.exp (θ * pathH D X Y w) / ∫ v, Real.exp (θ * pathH D X Y v) ∂orderedLaw X Y) • f w) =
        fun w => (f w * e w) / ∫ v, e v ∂orderedLaw X Y := by
      funext w
      simp only [smul_eq_mul, he]
      ring
    rw [a, integral_div, law, law, mul_div_mul_left _ _ c0]
  rw [val]
  exact num.div den pos.ne'

end SGF.BridgeText
