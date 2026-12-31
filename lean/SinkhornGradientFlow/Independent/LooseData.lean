module
public import SinkhornGradientFlow.Independent.LooseScales
import SinkhornGradientFlow.Independent.UniformLimits
import SinkhornGradientFlow.Quantizer.Balanced

/-! # N300: the coordinate, the shifts and the scales converge uniformly (manuscript, l. 13531–13551) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText
open SGF.RankData

/-- **l. 13531–13551**: with `τ` and `n` fixed, the coordinate, the shifts and the scales converge uniformly. The data `D i`, `D₀` need not have a `C²` potential -/
theorem data_converge {D : ℕ → RankData} {D₀ : RankData} (hU : Conv (fun i => (D i).U) (fun i => (D i).p) D₀.U D₀.p) (hn : 3 ≤ D₀.n) (hτ : 0 < D₀.τ)
    (hs : ∀ i, (D i).n = D₀.n ∧ (D i).τ = D₀.τ) (hP : ∀ i, IsRescaled (D i).τ (D i).p (D i).P) (hP₀ : IsRescaled D₀.τ D₀.p D₀.P)
    (hg : ∀ i, IsRankCoordinate (D i).p.meas (D i).n (D i).z (D i).g) (hg₀ : IsRankCoordinate D₀.p.meas D₀.n D₀.z D₀.g) :
    TendstoUniformlyOn (fun i => (D i).ginv) D₀.ginv atTop (Icc 0 D₀.n) ∧ TendstoUniformlyOn (fun i => (D i).g) D₀.g atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun i => (D i).F) D₀.F atTop (Icc 0 1) ∧ TendstoUniformlyOn (fun i => (D i).Fm) D₀.Fm atTop (Icc 0 1) ∧
    TendstoUniformly (fun i s => (D i).P.meas.quantile (max ((D i).cut 1) (min s ((D i).cut ((D i).n - 1)))))
      (fun s => D₀.P.meas.quantile (max (D₀.cut 1) (min s (D₀.cut (D₀.n - 1))))) atTop ∧
    TendstoUniformly (fun i => (D i).L) D₀.L atTop ∧ TendstoUniformly (fun i => (D i).mu) D₀.mu atTop := by
  have hsn (i : ℕ) := (hs i).1
  have hst (i : ℕ) := (hs i).2
  have n0 : (3 : ℝ) ≤ D₀.n := by exact_mod_cast hn
  have t1 := tendstoUniformlyOn_ginv hU hn hsn hg hg₀
  have gi {i : ℕ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (D i).g s ∈ Icc (0 : ℝ) D₀.n := by have := g_mem' (hg i) hs; rwa [hsn i] at this
  have t2 : TendstoUniformlyOn (fun i => (D i).g) D₀.g atTop (Icc 0 1) :=
    tendstoUniformlyOn_of_inverse isCompact_Icc hg₀.continuousOn t1 (fun i s hs => ⟨gi hs, ginv_g' (hg i) hs⟩) fun r hr => g_ginv' hg₀ hr
  -- the shifts
  have shift (φ : ℝ → ℝ) (hφ : Continuous φ) (hφ' : ∀ r ∈ Icc (0 : ℝ) D₀.n, φ r ∈ Icc (0 : ℝ) D₀.n) :
      TendstoUniformlyOn (fun i s => (D i).ginv (φ ((D i).g s))) (fun s => D₀.ginv (φ (D₀.g s))) atTop (Icc 0 1) :=
    tendstoUniformlyOn_comp isCompact_Icc (ginv_continuousOn' hg₀) t1
      (tendstoUniformlyOn_comp_const isCompact_Icc hφ.continuousOn t2 (.of_forall fun i s hs => gi hs) fun s hs => g_mem' hg₀ hs)
      (.of_forall fun i s hs => hφ' _ (gi hs)) fun s hs => hφ' _ (g_mem' hg₀ hs)
  have t3 := shift (fun r => min D₀.n (r + 1)) (by fun_prop) fun r hr => ⟨le_min (by linarith) (by linarith [hr.1]), min_le_left _ _⟩
  have t4 := shift (fun r => max 0 (r - 1)) (by fun_prop) fun r hr => ⟨le_max_left _ _, max_le (by linarith) (by linarith [hr.2])⟩
  -- the first and the last cut
  have cn : ((D₀.n - 1 : ℕ) : ℝ) = D₀.n - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ D₀.n)]; ring
  have m1 : ((1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) D₀.n := by constructor <;> push_cast <;> linarith
  have m2 : ((D₀.n - 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) D₀.n := by rw [cn]; constructor <;> linarith
  have lc1 : Tendsto (fun i => (D i).cut 1) atTop (𝓝 (D₀.cut 1)) := t1.tendsto_at m1
  have lc2 : Tendsto (fun i => (D i).cut ((D i).n - 1)) atTop (𝓝 (D₀.cut (D₀.n - 1))) := by simp only [hsn]; exact t1.tendsto_at m2
  have sm := ginv_strictMonoOn' hg₀
  have c1 : 0 < D₀.cut 1 := by
    rw [← ginv_zero' hg₀]; exact sm ⟨le_rfl, by linarith⟩ m1 (by norm_num)
  have c2 : D₀.cut (D₀.n - 1) < 1 := by
    rw [← ginv_n' hg₀]; exact sm m2 ⟨by linarith, le_rfl⟩ (by rw [cn]; linarith)
  have c3 : D₀.cut 1 ≤ D₀.cut (D₀.n - 1) := sm.monotoneOn m1 m2 (by rw [cn]; push_cast; linarith)
  obtain ⟨α, a1, a2⟩ := exists_between c1
  obtain ⟨β, b1, b2⟩ := exists_between c2
  have tc := tendstoUniformlyOn_clamp lc1 lc2
  have k0 (s : ℝ) : max (D₀.cut 1) (min s (D₀.cut (D₀.n - 1))) ∈ Icc α β :=
    ⟨a2.le.trans (le_max_left _ _), max_le (c3.trans b1.le) ((min_le_right _ _).trans b1.le)⟩
  have ki : ∀ᶠ i in atTop, ∀ s ∈ univ, max ((D i).cut 1) (min s ((D i).cut ((D i).n - 1))) ∈ Icc α β := by
    filter_upwards [lc1.eventually (lt_mem_nhds a2), lc1.eventually (gt_mem_nhds (c3.trans_lt b1)), lc2.eventually (gt_mem_nhds b1)] with i h1 h2 h3 s _
    exact ⟨h1.le.trans (le_max_left _ _), max_le h2.le ((min_le_right _ _).trans h3.le)⟩
  -- the quantiles
  obtain ⟨q1, q2⟩ := hU.tendstoUniformlyOn_quantile a1 b2
  have tq := tendstoUniformlyOn_comp isCompact_Icc q2 q1 tc ki fun s _ => k0 s
  obtain ⟨J, hJ⟩ := (isCompact_Icc.image_of_continuousOn q2).isBounded.subset_closedBall 0
  have j0 (s : ℝ) : D₀.p.meas.quantile (max (D₀.cut 1) (min s (D₀.cut (D₀.n - 1)))) ∈ Icc (-J) J := by
    have := hJ (mem_image_of_mem _ (k0 s)); rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at this
  have ji := eventually_mem_Icc_of_tendstoUniformlyOn tq fun s _ => j0 s
  have t5 : TendstoUniformly (fun i s => (D i).P.meas.quantile (max ((D i).cut 1) (min s ((D i).cut ((D i).n - 1)))))
      (fun s => D₀.P.meas.quantile (max (D₀.cut 1) (min s (D₀.cut (D₀.n - 1))))) atTop := by
    rw [← tendstoUniformlyOn_univ]
    refine ((tendstoUniformlyOn_comp_const isCompact_Icc (g := fun y => y / D₀.τ) (by fun_prop) tq ji fun s _ => ?_).congr ?_).congr_right ?_
    · have := j0 s; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · filter_upwards [ki] with i hi s hs
      have := hi s hs
      simp only
      rw [quantile_rescaled (by rw [hst i]; exact hτ) (hP i) (a1.trans_le this.1) (this.2.trans_lt b2), hst i]
    · intro s _
      simp only
      rw [quantile_rescaled hτ hP₀ (a1.trans_le (k0 s).1) ((k0 s).2.trans_lt b2)]
  -- the values of the potential
  have tU : TendstoUniformlyOn (fun i => (D i).U) D₀.U atTop (Icc (-J - 1) (J + 1)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1 hU.potential.tendstoLocallyUniformlyOn
  have cU : ContinuousOn D₀.U (Icc (-J - 1) (J + 1)) := hU.limit.contDiff.continuous.continuousOn
  have j1 (s : ℝ) : D₀.p.meas.quantile (max (D₀.cut 1) (min s (D₀.cut (D₀.n - 1)))) ∈ Icc (-J - 1) (J + 1) :=
    ⟨by linarith [(j0 s).1], by linarith [(j0 s).2]⟩
  have tv := tendstoUniformlyOn_comp isCompact_Icc cU tU tq ji fun s _ => j1 s
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn cU).isBounded.subset_closedBall 0
  have r0 (s : ℝ) : D₀.U (D₀.p.meas.quantile (max (D₀.cut 1) (min s (D₀.cut (D₀.n - 1))))) ∈ Icc (-R) R := by
    have := hR (mem_image_of_mem _ (j1 s)); rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at this
  have ri := eventually_mem_Icc_of_tendstoUniformlyOn tv fun s _ => r0 s
  have ev {S : RankData} (hτ : 0 < S.τ) (hP : IsRescaled S.τ S.p S.P) {t : ℝ} (ht : t ∈ Icc α β) : S.τ * S.P.meas.quantile t = S.p.meas.quantile t := by
    rw [quantile_rescaled hτ hP (a1.trans_le ht.1) (ht.2.trans_lt b2), mul_div_cancel₀ _ hτ.ne']
  have fin (φ : ℝ → ℝ) (hφ : Continuous φ) {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
      (hf₀ : ∀ s, f₀ s = φ (D₀.U (D₀.p.meas.quantile (max (D₀.cut 1) (min s (D₀.cut (D₀.n - 1)))))))
      (hf : ∀ i s, max ((D i).cut 1) (min s ((D i).cut ((D i).n - 1))) ∈ Icc α β →
        f i s = φ ((D i).U ((D i).p.meas.quantile (max ((D i).cut 1) (min s ((D i).cut ((D i).n - 1))))))) : TendstoUniformly f f₀ atTop := by
    rw [← tendstoUniformlyOn_univ]
    refine ((tendstoUniformlyOn_comp_const isCompact_Icc (g := φ) hφ.continuousOn tv ri fun s _ => ?_).congr ?_).congr_right ?_
    · have := r0 s; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · filter_upwards [ki] with i hi s hs using (hf i s (hi s hs)).symm
    · exact fun s _ => (hf₀ s).symm
  have hK (i : ℕ) : (D i).K = D₀.K := by rw [RankData.K, RankData.K, hsn i, hst i]
  have τi (i : ℕ) : 0 < (D i).τ := by rw [hst i]; exact hτ
  refine ⟨t1, t2, ?_, t4, t5, ?_, ?_⟩
  · refine t3.congr (.of_forall fun i s hs => ?_)
    simp only [RankData.F, hsn i]
  · refine fin (fun v => D₀.K * Real.exp (v / 3)) (by fun_prop) (fun s => ?_) fun i s hs => ?_
    · rw [(scales_eq hU.limit hτ s).1, ev hτ hP₀ (k0 s)]
    · rw [(scales_eq (hU.loose i) (τi i) s).1, ev (τi i) (hP i) hs, hK i]
  · refine fin (fun v => D₀.τ * D₀.K * Real.exp (-(2 * v / 3))) (by fun_prop) (fun s => ?_) fun i s hs => ?_
    · rw [(scales_eq hU.limit hτ s).2, ev hτ hP₀ (k0 s)]
    · rw [(scales_eq (hU.loose i) (τi i) s).2, ev (τi i) (hP i) hs, hK i, hst i]

end SGF.LimitText
