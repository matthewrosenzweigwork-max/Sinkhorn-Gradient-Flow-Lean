module
public import SinkhornGradientFlow.Independent.BridgeDefs

/-! # Dyadic times, the potential along the paths and Riemann sums

Helper results of the rows N242–N247 (Appendix A, manuscript l. 11193–11238) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ}

/-- the time `j / 2ⁿ` -/
def dyad (n j : ℕ) : I := projIcc 0 1 zero_le_one ((j : ℝ) / 2 ^ n)

/-- the paths are strictly ordered at all dyadic times -/
def dyadOrdered (X Y : Fin l → ℝ) : Set (Fin l → C(I, ℝ)) :=
  {w | ∀ n, ∀ j ≤ 2 ^ n, StrictMono (pathAt X Y w (dyad n j))}

theorem coe_dyad {n j : ℕ} (h : j ≤ 2 ^ n) : (dyad n j : ℝ) = (j : ℝ) / 2 ^ n := by
  rw [dyad, projIcc_of_mem]
  refine ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast h)⟩

theorem dyad_zero (n : ℕ) : dyad n 0 = 0 := by
  apply Subtype.ext; rw [coe_dyad (Nat.zero_le _)]; simp

theorem dyad_last (n : ℕ) : dyad n (2 ^ n) = 1 := by
  apply Subtype.ext; rw [coe_dyad le_rfl]; simp

theorem continuous_pathAt_joint (Y : Fin l → ℝ) (i : Fin l) :
    Continuous fun p : ((Fin l → ℝ) × (Fin l → C(I, ℝ))) × I => pathAt p.1.1 Y p.1.2 p.2 i := by
  have t : Continuous fun p : ((Fin l → ℝ) × (Fin l → C(I, ℝ))) × I => ((p.2 : I) : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  have w : Continuous fun p : ((Fin l → ℝ) × (Fin l → C(I, ℝ))) × I => p.1.2 i p.2 :=
    continuous_eval.comp (((continuous_apply i).comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  exact ((((continuous_const (y := (1 : ℝ))).sub t).mul continuous_const).add
    (t.mul ((continuous_apply i).comp (continuous_fst.comp continuous_fst)))).add w

section potential
variable {D : ℝ → ℝ → ℝ} (hD : ContinuousOn (Function.uncurry D) (Icc 0 1 ×ˢ univ))
include hD

theorem continuous_potential_path (Y : Fin l → ℝ) (i : Fin l) :
    Continuous fun p : ((Fin l → ℝ) × (Fin l → C(I, ℝ))) × I => D p.2 (pathAt p.1.1 Y p.1.2 p.2 i) :=
  hD.comp_continuous ((continuous_subtypeVal.comp continuous_snd).prodMk (continuous_pathAt_joint Y i))
    fun p => ⟨p.2.2, mem_univ _⟩

theorem continuous_potential_time (X Y : Fin l → ℝ) (w : Fin l → C(I, ℝ)) (i : Fin l) :
    Continuous fun t : I => D t (pathAt X Y w t i) :=
  (continuous_potential_path hD Y i).comp (continuous_const.prodMk continuous_id : Continuous fun t : I => ((X, w), t))

theorem continuous_pathH (Y : Fin l → ℝ) :
    Continuous fun p : (Fin l → ℝ) × (Fin l → C(I, ℝ)) => pathH D p.1 Y p.2 := by
  have h : Continuous (Function.uncurry fun (p : (Fin l → ℝ) × (Fin l → C(I, ℝ))) (t : I) =>
      ∑ i, D t (pathAt p.1 Y p.2 t i)) :=
    continuous_finsetSum _ fun i _ => continuous_potential_path hD Y i
  set F : C(((Fin l → ℝ) × (Fin l → C(I, ℝ))) × I, ℝ) := ⟨_, h⟩ with hF
  have c := (continuous_integral (α := I) (μ := volume) (G := ℝ)).comp
    ((ContinuousMap.toLp (E := ℝ) 1 (volume : Measure I) ℝ).continuous.comp F.curry.continuous)
  refine c.congr fun p => integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure I) (F.curry p)] with t ht
  exact ht

theorem pathH_le {C : ℝ} (hC : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, D τ x ≤ C) (X Y : Fin l → ℝ) (w : Fin l → C(I, ℝ)) :
    pathH D X Y w ≤ l * C := by
  have i : Integrable (fun t : I => ∑ i, D t (pathAt X Y w t i)) :=
    (continuous_finsetSum _ fun i _ => continuous_potential_time hD X Y w i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_mono i (integrable_const ((l : ℝ) * C)) fun t => ?_).trans_eq (by simp)
  refine (Finset.sum_le_sum fun i _ => hC t t.2 _).trans_eq ?_
  simp

theorem exp_pathH_le {C θ : ℝ} (hC : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, D τ x ≤ C) (hθ : 0 ≤ θ) (X Y : Fin l → ℝ)
    (w : Fin l → C(I, ℝ)) : Real.exp (θ * pathH D X Y w) ≤ Real.exp (θ * (l * C)) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pathH_le hD hC X Y w) hθ)

end potential

/-- the right Riemann sums on the dyadic meshes -/
theorem tendsto_riemann_dyad {f : I → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∑ k ∈ Finset.range (2 ^ n), (1 / 2 ^ n) * f (dyad n (k + 1))) atTop (𝓝 (∫ t : I, f t)) := by
  set F : ℝ → ℝ := fun s => f (projIcc 0 1 zero_le_one s) with hF
  have cF : Continuous F := hf.comp continuous_projIcc
  have e : ∫ t : I, f t = ∫ s in (0 : ℝ)..1, F s := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc F]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [hF, projIcc_val]
  rw [e, Metric.tendsto_atTop]
  intro ε ε0
  have u : UniformContinuousOn F (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous cF.continuousOn
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff_le.1 u (ε / 2) (half_pos ε0)
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one δ0 (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n0, fun n hn => ?_⟩
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have small : 1 / (2 : ℝ) ^ n ≤ δ := by
    have : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ n0 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    rw [one_div_pow] at this
    exact this.trans hn0.le
  set a : ℕ → ℝ := fun k => (k : ℝ) / 2 ^ n with ha
  have step (k : ℕ) : a (k + 1) - a k = 1 / 2 ^ n := by simp only [ha, Nat.cast_add, Nat.cast_one]; ring
  have le (k : ℕ) : a k ≤ a (k + 1) := by
    rw [← sub_nonneg, step]; positivity
  have split : ∫ s in (0 : ℝ)..1, F s = ∑ k ∈ Finset.range (2 ^ n), ∫ s in a k..a (k + 1), F s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => cF.intervalIntegrable _ _]
    congr 1
    · simp [ha]
    · simp only [ha, Nat.cast_pow, Nat.cast_ofNat]; rw [div_self h2.ne']
  have one (k : ℕ) (hk : k ∈ Finset.range (2 ^ n)) :
      ‖(1 / 2 ^ n) * f (dyad n (k + 1)) - ∫ s in a k..a (k + 1), F s‖ ≤ ε / 2 * (1 / 2 ^ n) := by
    have hk' : k + 1 ≤ 2 ^ n := Finset.mem_range.1 hk
    have v : f (dyad n (k + 1)) = F (a (k + 1)) := by simp only [hF, ha, dyad]
    have c : (1 / 2 ^ n) * f (dyad n (k + 1)) = ∫ _ in a k..a (k + 1), F (a (k + 1)) := by
      rw [intervalIntegral.integral_const, step, smul_eq_mul, v]
    rw [c, ← intervalIntegral.integral_sub intervalIntegrable_const (cF.intervalIntegrable _ _)]
    have mem (s : ℝ) (hs : s ∈ Icc (a k) (a (k + 1))) : s ∈ Icc (0 : ℝ) 1 := by
      refine ⟨le_trans (by simp only [ha]; positivity) hs.1, hs.2.trans ?_⟩
      simp only [ha]
      exact (div_le_one h2).2 (by exact_mod_cast hk')
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun s hs => ?_).trans_eq ?_
    · rw [uIoc_of_le (le k)] at hs
      have hs' := Ioc_subset_Icc_self hs
      have := hδ (a (k + 1)) (mem _ ⟨le k, le_rfl⟩) s (mem s hs') (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs'.2)]
        exact (sub_le_sub_left hs'.1 _).trans ((step k).le.trans small))
      rwa [dist_eq_norm] at this
    · rw [step, abs_of_nonneg (by positivity)]
  rw [dist_eq_norm, split, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_sum one)) ?_
  have : ∑ _k ∈ Finset.range (2 ^ n), ε / 2 * (1 / 2 ^ n) = ε / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rw [this]; exact half_lt_self ε0

end SGF.BridgeText
