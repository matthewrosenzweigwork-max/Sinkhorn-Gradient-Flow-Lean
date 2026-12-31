module
public import SinkhornGradientFlow.Independent.LooseLimits
import SinkhornGradientFlow.Independent.Dilation
import SinkhornGradientFlow.Independent.UniformLimits
import SinkhornGradientFlow.Scales.LocalDensity
import SinkhornGradientFlow.Quantizer.Coordinate

/-! # N300, l. 13493: the local scales in the wider class

(sc:localder), (sc:localp) and (sc:logp). The data `(p, P, n, τ, z, g)` with a target of the wider class are limits of data with targets of the text and the
same `n`; the scale `τ` is lowered where the variance of the approximating target is smaller than `τ²`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText
open SGF.RankData

/-- `RankData.Valid` with a target of the wider class -/
structure LooseValid (S : RankData) : Prop where
  target : IsLoose S.U S.p
  three_le : 3 ≤ S.n
  tau_pos : 0 < S.τ
  tau_le : S.τ ^ 2 ≤ min 1 (totalVar S.p)
  rescaled : IsRescaled S.τ S.p S.P
  coordinate : IsRankCoordinate S.p.meas S.n S.z S.g

theorem IsLoose.totalVar_eq {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsLoose U p) : totalVar p = ∫ x in cell ⊥ ⊤, x ^ 2 ∂p.meas := by
  have e : cell ⊥ ⊤ = univ := by ext y; simp [cell]
  rw [e, setIntegral_univ, totalVar, h.centered]
  simp only [sub_zero, Real.norm_eq_abs, sq_abs]

theorem Conv.tendsto_totalVar {V : ℕ → ℝ → ℝ} {q : ℕ → PTwo ℝ} {U : ℝ → ℝ} {p : PTwo ℝ} (l : Conv V q U p) :
    Tendsto (fun i => totalVar (q i)) atTop (𝓝 (totalVar p)) := by
  rw [l.limit.totalVar_eq]
  refine (l.tendsto_setIntegral (F := fun x => x ^ 2) (by fun_prop) (fun x => ?_) le_rfl tendsto_const_nhds tendsto_const_nhds
    (.of_forall fun _ => bot_le) bot_le).congr fun i => ((l.loose i).totalVar_eq).symm
  rw [abs_of_nonneg (sq_nonneg x)]; linarith

/-- approximation of the data; the quantities of Appendix B converge at every rank -/
theorem LooseValid.exists_data {S : RankData} (hS : LooseValid S) : ∃ D : ℕ → RankData, (∀ᶠ i in atTop, (D i).Valid) ∧ (∀ i, (D i).n = S.n) ∧
    (∀ i, (D i).τ ≤ S.τ) ∧ Conv₁ (fun i => (D i).U) (fun i => (D i).p) S.U S.p ∧ Tendsto (fun i => (D i).τ) atTop (𝓝 S.τ) ∧
    Tendsto (fun i => (D i).K) atTop (𝓝 S.K) ∧
    ∀ s, Tendsto (fun i => (D i).P.meas.quantile (max ((D i).cut 1) (min s ((D i).cut ((D i).n - 1))))) atTop
        (𝓝 (S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))))) ∧
      Tendsto (fun i => (D i).L s) atTop (𝓝 (S.L s)) ∧ Tendsto (fun i => (D i).mu s) atTop (𝓝 (S.mu s)) ∧
      Tendsto (fun i => (D i).density s) atTop (𝓝 (S.density s)) := by
  obtain ⟨V, q, hV, l⟩ := exists_approx hS.target
  have hτ := hS.tau_pos
  have hn := hS.three_le
  set t : ℕ → ℝ := fun i => min S.τ √(totalVar (q i)) with ht
  have lt : Tendsto t atTop (𝓝 S.τ) := by
    have := (tendsto_const_nhds (x := S.τ)).min ((Real.continuous_sqrt.tendsto _).comp l.conv.tendsto_totalVar)
    rwa [min_eq_left (Real.le_sqrt_of_sq_le (hS.tau_le.trans (min_le_right _ _)))] at this
  have tpos : ∀ᶠ i in atTop, 0 < t i := lt.eventually (lt_mem_nhds hτ)
  choose P hP using fun i => Dil.exists_scaled (t i)⁻¹ (q i)
  have hP' (i : ℕ) : IsRescaled (t i) (q i) (P i) := by
    rw [IsRescaled, hP]; congr 1; funext x; rw [smul_eq_mul, inv_mul_eq_div]
  choose z g hg using fun i => (l.conv.loose i).potential.exists_isRankCoordinate (l.conv.loose i).strictConvexOn hn
  set D : ℕ → RankData := fun i => ⟨V i, q i, P i, S.n, t i, z i, g i⟩ with hD
  have lK : Tendsto (fun i => (D i).K) atTop (𝓝 S.K) := by
    have n0 : (0 : ℝ) < S.n := by exact_mod_cast (by omega : 0 < S.n)
    exact (tendsto_const_nhds (x := (1 : ℝ))).div (lt.const_mul (S.n : ℝ)) (by positivity)
  -- the cuts
  have hU : Conv (fun i => (D i).U) (fun i => (D i).p) S.U S.p := l.conv
  have hG := tendstoUniformlyOn_ginv hU hn (fun _ => rfl) hg hS.coordinate
  have n0 : (3 : ℝ) ≤ S.n := by exact_mod_cast hn
  have cn : ((S.n - 1 : ℕ) : ℝ) = S.n - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ S.n)]; ring
  have m1 : ((1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) S.n := by constructor <;> push_cast <;> linarith
  have m2 : ((S.n - 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) S.n := by rw [cn]; constructor <;> linarith
  have lc1 : Tendsto (fun i => (D i).cut 1) atTop (𝓝 (S.cut 1)) := hG.tendsto_at m1
  have lc2 : Tendsto (fun i => (D i).cut ((D i).n - 1)) atTop (𝓝 (S.cut (S.n - 1))) := hG.tendsto_at m2
  have sm := ginv_strictMonoOn' hS.coordinate
  have c1 : 0 < S.cut 1 := by
    rw [← ginv_zero' hS.coordinate]; exact sm ⟨le_rfl, by linarith⟩ m1 (by norm_num)
  have c2 : S.cut (S.n - 1) < 1 := by
    rw [← ginv_n' hS.coordinate]; exact sm m2 ⟨by linarith, le_rfl⟩ (by rw [cn]; linarith)
  have c3 : S.cut 1 ≤ S.cut (S.n - 1) := sm.monotoneOn m1 m2 (by rw [cn]; push_cast; linarith)
  refine ⟨D, ?_, fun _ => rfl, fun i => min_le_left _ _, l, lt, lK, fun s => ?_⟩
  · filter_upwards [tpos] with i hi
    refine ⟨hV i, hn, hi, ?_, hP' i, hg i⟩
    have h1 : t i ^ 2 ≤ S.τ ^ 2 := pow_le_pow_left₀ hi.le (min_le_left _ _) 2
    have h2 : t i ^ 2 ≤ totalVar (q i) := by
      refine (pow_le_pow_left₀ hi.le (min_le_right _ _) 2).trans (le_of_eq (Real.sq_sqrt ?_))
      exact integral_nonneg fun _ => sq_nonneg _
    exact le_min (h1.trans (hS.tau_le.trans (min_le_left _ _))) h2
  have hs : max (S.cut 1) (min s (S.cut (S.n - 1))) ∈ Ioo (0 : ℝ) 1 := ⟨c1.trans_le (le_max_left _ _), max_lt (c3.trans_lt c2) ((min_le_right _ _).trans_lt c2)⟩
  have ls := lc1.max ((tendsto_const_nhds (x := s)).min lc2)
  have lq := l.conv.tendsto_quantile ls hs
  have lP : Tendsto (fun i => (D i).P.meas.quantile (max ((D i).cut 1) (min s ((D i).cut ((D i).n - 1))))) atTop
      (𝓝 (S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))))) := by
    rw [quantile_rescaled hτ hS.rescaled hs.1 hs.2]
    refine (lq.div lt hτ.ne').congr' ?_
    filter_upwards [tpos, ls.eventually (isOpen_Ioo.mem_nhds hs)] with i h1 h2 using (quantile_rescaled h1 (hP' i) h2.1 h2.2).symm
  have lv := l.tendsto_value (lt.mul lP)
  have e0 := scales_eq hS.target hτ s
  refine ⟨lP, ?_, ?_, lt.mul (l.tendsto_density (lt.mul lP))⟩
  · rw [e0.1]
    refine (lK.mul ((Real.continuous_exp.tendsto _).comp (lv.div_const 3))).congr' ?_
    filter_upwards [tpos] with i hi using ((scales_eq (S := D i) (l.conv.loose i) hi s).1).symm
  · rw [e0.2]
    refine ((lt.mul lK).mul ((Real.continuous_exp.tendsto _).comp ((lv.const_mul 2).div_const 3).neg)).congr' ?_
    filter_upwards [tpos] with i hi using ((scales_eq (S := D i) (l.conv.loose i) hi s).2).symm

theorem LooseValid.L_pos {S : RankData} (hS : LooseValid S) (s : ℝ) : 0 < S.L s ∧ 0 < S.K := by
  have hτ := hS.tau_pos
  have n0 : (0 : ℝ) < S.n := by have := hS.three_le; exact_mod_cast (by omega : 0 < S.n)
  have hK : 0 < S.K := by rw [RankData.K]; positivity
  exact ⟨by rw [(scales_eq hS.target hτ s).1]; positivity, hK⟩

/-- **l. 12960–12980, (sc:localder)**; for the targets of the text: `local_derivatives` -/
theorem loose_local_derivatives : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, LooseValid S → N₀ ≤ S.n →
    (∀ s, S.τ * S.L s ≤ C * (√(Real.log S.n))⁻¹) ∧
    (∀ s, S.τ * |deriv S.U (S.τ * S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))))| ≤ C * (S.L s)⁻¹) ∧
    (∀ s t, |S.mu s - S.mu t| ≤ C * |s - t|) ∧
    ∀ s, s = 0 ∨ s = 1 → C⁻¹ * (S.K * S.n / √(Real.log S.n)) ≤ S.L s ∧ S.L s ≤ C * (S.K * S.n / √(Real.log S.n)) := by
  obtain ⟨C, hC, N₀, H⟩ := local_derivatives
  refine ⟨C, hC, N₀, fun S hS hn => ?_⟩
  obtain ⟨D, hv, hDn, -, l, lt, lK, ls⟩ := hS.exists_data
  have key := hv.mono fun i hi => H (D i) hi (by rw [hDn i]; exact hn)
  simp only [hDn] at key ls
  refine ⟨fun s => le_of_tendsto (lt.mul (ls s).2.1) (key.mono fun i hi => hi.1 s), fun s => ?_, fun s t => ?_, fun s hs => ?_⟩
  · exact le_of_tendsto_of_tendsto (lt.mul (l.tendsto_slope (lt.mul (ls s).1)).abs) (((ls s).2.1.inv₀ (hS.L_pos s).1.ne').const_mul C)
      (key.mono fun i hi => hi.2.1 s)
  · exact le_of_tendsto ((ls s).2.2.1.sub (ls t).2.2.1).abs (key.mono fun i hi => hi.2.2.1 s t)
  · have k := (lK.mul_const (S.n : ℝ)).div_const √(Real.log S.n)
    exact ⟨le_of_tendsto_of_tendsto (k.const_mul C⁻¹) (ls s).2.1 (key.mono fun i hi => (hi.2.2.2 s hs).1),
      le_of_tendsto_of_tendsto (ls s).2.1 (k.const_mul C) (key.mono fun i hi => (hi.2.2.2 s hs).2)⟩

/-- **l. 12993–13014, (sc:localp), (sc:logp)**; for the targets of the text: `local_density` -/
theorem loose_local_density {R : ℝ} (hR : 1 ≤ R) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, LooseValid S → N₀ ≤ S.n → 1 ≤ S.K →
    ∀ s z : ℝ, |z - S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1))))| ≤ R * S.L s →
      S.τ * lineDensity S.U (S.τ * z) ≤ C * S.density s ∧ S.density s ≤ C * (S.τ * lineDensity S.U (S.τ * z)) ∧
      S.τ * |deriv S.U (S.τ * z)| ≤ C / S.L s ∧ S.τ * |z| ≤ C * √(Real.log (2 + S.L s)) ∧
      ∀ t, |Real.log (S.τ * lineDensity S.U (S.τ * (z + t)) / (S.τ * lineDensity S.U (S.τ * z)))| ≤ C * (|t| / S.L s + S.τ ^ 2 * t ^ 2) := by
  obtain ⟨C, hC, N₀, H⟩ := local_density hR
  refine ⟨C, hC, N₀, fun S hS hn hK s z hz => ?_⟩
  obtain ⟨D, hv, hDn, hDt, l, lt, lK, ls⟩ := hS.exists_data
  obtain ⟨L0, -⟩ := hS.L_pos s
  have hτ := hS.tau_pos
  obtain ⟨lY, lL, -, ld⟩ := ls s
  set Y := S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))) with hY
  set y : ℕ → ℝ := fun i => (D i).P.meas.quantile (max ((D i).cut 1) (min s ((D i).cut ((D i).n - 1)))) with hy
  -- the points `z i` at the same relative distance
  set w : ℕ → ℝ := fun i => y i + (z - Y) * ((D i).L s / S.L s) with hw
  have lw : Tendsto w atTop (𝓝 z) := by
    have := lY.add ((lL.div_const (S.L s)).const_mul (z - Y))
    rwa [div_self L0.ne', mul_one, add_sub_cancel] at this
  have n0 : (0 : ℝ) < S.n := by have := hS.three_le; exact_mod_cast (by omega : 0 < S.n)
  have hKi (i : ℕ) (hi : (D i).Valid) : 1 ≤ (D i).K := by
    refine hK.trans ?_
    rw [RankData.K, RankData.K, hDn i]
    have := hi.tau_pos
    have := hDt i
    gcongr
  have hzi (i : ℕ) (hi : (D i).Valid) : |w i - y i| ≤ R * (D i).L s := by
    have hL := hi.L_pos s
    rw [hw]; simp only [add_sub_cancel_left]
    rw [abs_mul, abs_of_pos (div_pos hL L0), ← mul_div_assoc, div_le_iff₀ L0]
    calc _ ≤ R * S.L s * (D i).L s := by gcongr
      _ = _ := by ring
  have key := hv.mono fun i hi => H (D i) hi (by rw [hDn i]; exact hn) (hKi i hi) s (w i) (hzi i hi)
  have dz := lt.mul (l.tendsto_density (lt.mul lw))
  have pz (x : ℝ) : S.τ * lineDensity S.U x ≠ 0 := (mul_pos hτ (hS.target.density_pos x)).ne'
  refine ⟨le_of_tendsto_of_tendsto dz (ld.const_mul C) (key.mono fun i hi => hi.1), le_of_tendsto_of_tendsto ld (dz.const_mul C) (key.mono fun i hi => hi.2.1),
    le_of_tendsto_of_tendsto (lt.mul (l.tendsto_slope (lt.mul lw)).abs) ((tendsto_const_nhds (x := C)).div lL L0.ne') (key.mono fun i hi => hi.2.2.1),
    le_of_tendsto_of_tendsto (lt.mul lw.abs) (((lL.const_add 2).log (by linarith)).sqrt.const_mul C) (key.mono fun i hi => hi.2.2.2.1), fun t => ?_⟩
  have dt := lt.mul (l.tendsto_density (lt.mul (lw.add_const t)))
  exact le_of_tendsto_of_tendsto ((dt.div dz (pz _)).log (div_ne_zero (pz _) (pz _))).abs
    ((((tendsto_const_nhds (x := |t|)).div lL L0.ne').add ((lt.pow 2).mul_const (t ^ 2))).const_mul C) (key.mono fun i hi => hi.2.2.2.2 t)

end SGF.LimitText
