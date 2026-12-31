module
public import SinkhornGradientFlow.Comparison.StrictLists
public import SinkhornGradientFlow.Determinants.RepeatedEntries
import all SinkhornGradientFlow.Determinants.RepeatedExponential
import SinkhornGradientFlow.Determinants.SmoothKernel
import Mathlib.Tactic

/-! # The determinant ratio with repeated entries

Appendix A.2 (`sc:bridge`) of the manuscript: for lists with repeated entries the ratio is the limit of the ratios at
strictly increasing lists nearby. -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SGF
variable {n : ℕ}

theorem HasMixedDerivs.mixedDerivAt {K : ℝ → ℝ → ℝ} {r c : ℕ} {x y : ℝ} (h : HasMixedDerivs K r c x y) :
    MixedDerivAt (mixedDeriv K) r c x y := by
  refine ⟨h.mono fun p hp => ⟨fun j hj => ?_, fun i hi => ?_⟩, h.self_of_nhds.2.2 c le_rfl r le_rfl⟩
  · have h1 := (hp.1 j hj).hasDerivAt
    simp only [mixedDeriv, iteratedDeriv_zero]
    rw [iteratedDeriv_succ]
    exact h1
  · have h1 := (hp.2.1 c le_rfl i hi).hasDerivAt
    have e : mixedDeriv K (i + 1) c p.1 p.2 = deriv (fun x' => mixedDeriv K i c x' p.2) p.1 := by
      simp only [mixedDeriv, iteratedDeriv_succ]
    rw [e]; exact h1

/-- the determinant of the mixed derivatives at the entries -/
@[expose] noncomputable def detMixed (K : ℝ → ℝ → ℝ) (X Y : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j => mixedDeriv K (entryOrder X i) (entryOrder Y j) (X i) (Y j)).det

theorem detMixed_heat_pos {X Y : Fin n → ℝ} (hX : Monotone X) (hY : Monotone Y) : 0 < detMixed (heatPair 1) X Y :=
  det_mixedDeriv_gaussian_pos hX hY (c := (√(2 * Real.pi * 1))⁻¹) (by positivity) one_pos

/-- the nearby strictly increasing list -/
@[expose] def spreadAt (X : Fin n → ℝ) (a : ℝ) : Fin n → ℝ := fun i => X i + a * 1 * (i : ℕ)

theorem eventually_spreadAt_le {X : Fin n → ℝ} {L : ℝ} (hX : ∀ i, |X i| ≤ L) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, |spreadAt X a i| ≤ L + 1 := by
  have h1 : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 / (n + 1) := (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, self_mem_nhdsWithin] with a ha ha0 i
  have ha0 : (0 : ℝ) < a := ha0
  have hi : ((i : ℕ) : ℝ) ≤ n + 1 := by
    have : ((i : ℕ) : ℝ) < n := by exact_mod_cast i.2
    linarith
  have h2 : a * 1 * (i : ℕ) ≤ 1 := by
    rw [mul_one]
    calc a * (i : ℕ) ≤ 1 / (n + 1) * (n + 1) := by gcongr
      _ = 1 := by field_simp
  calc |spreadAt X a i| ≤ |X i| + |a * 1 * (i : ℕ)| := abs_add_le _ _
    _ ≤ L + 1 := by rw [abs_of_nonneg (by positivity : 0 ≤ a * 1 * ((i : ℕ) : ℝ))]; exact add_le_add (hX i) h2

/-- the determinant ratio as a limit -/
theorem tendsto_ratio {K : ℝ → ℝ → ℝ} {X Y : Fin n → ℝ} (hX : Monotone X) (hY : Monotone Y)
    (hK : ∀ i j, HasMixedDerivs K (entryOrder X i) (entryOrder Y j) (X i) (Y j)) :
    Tendsto (fun a => detAt K (spreadAt X a) (spreadAt Y a) / detAt (heatPair 1) (spreadAt X a) (spreadAt Y a)) (𝓝[>] 0)
      (𝓝 (detMixed K X Y / detMixed (heatPair 1) X Y)) := by
  obtain ⟨tx, mx⟩ := spread hX one_pos
  obtain ⟨ty, my⟩ := spread hY one_pos
  have hs : ∀ N : ℕ, ContDiff ℝ N fun p : ℝ × ℝ => heatPair 1 p.1 p.2 := fun N => by
    unfold heatPair heatKernel; fun_prop
  have t1 := tendsto_det_div (G := mixedDeriv K) (fun i j => (hK i j).mixedDerivAt) tx ty
    (mx.mono fun a ha i j hij _ => ha.injective.ne hij) (my.mono fun a ha i j hij _ => ha.injective.ne hij)
  have t2 := tendsto_smooth hs tx ty mx my
  have hF := factorials_pos X Y
  set F := (∏ i, ((entryOrder X i).factorial : ℝ)) * ∏ j, ((entryOrder Y j).factorial : ℝ)
  have hp := detMixed_heat_pos hX hY
  have h3 := t1.div t2 (div_pos hp hF).ne'
  have e : detMixed K X Y / F / (detMixed (heatPair 1) X Y / F) = detMixed K X Y / detMixed (heatPair 1) X Y :=
    div_div_div_cancel_right₀ hF.ne' _ _
  rw [← e]
  refine h3.congr' ?_
  filter_upwards [mx, my] with a h1 h2
  have h4 := mul_pos (groupDiff_pos (X := X) h1) (groupDiff_pos (X := Y) h2)
  simp only [Pi.div_apply, mixedDeriv_zero_zero]
  exact div_div_div_cancel_right₀ h4.ne' _ _

section
variable {C κ : ℝ} (hC : 1 ≤ C) (hκ0 : 0 ≤ κ) (hκ : 3 * C * (3 + Real.log (27 + 4 * C + 4 * κ)) ≤ κ)
  {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D)
include hC hκ0 hκ hD

/-- the lower bound with repeated entries -/
theorem exp_le_ratioMixed (N : ℕ) {L : ℝ} (hL : 2 ≤ L) (hn : n ≤ N) {X Y : Fin n → ℝ} (hX : Monotone X) (hY : Monotone Y)
    (hK : ∀ i j, HasMixedDerivs (bridgeKernel D) (entryOrder X i) (entryOrder Y j) (X i) (Y j))
    (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) :
    Real.exp (-(κ * logSize N (L + 1))) ≤ detMixed (bridgeKernel D) X Y / detMixed (heatPair 1) X Y := by
  refine ge_of_tendsto (tendsto_ratio hX hY hK) ?_
  filter_upwards [(spread hX one_pos).2, (spread hY one_pos).2, eventually_spreadAt_le bX, eventually_spreadAt_le bY]
    with a h1 h2 h3 h4
  change StrictMono (spreadAt X a) at h1
  change StrictMono (spreadAt Y a) at h2
  rw [le_div_iff₀ (detAt_heat_pos h1 h2)]
  exact detAt_bridge_ge hC hκ0 hκ hD N (by linarith) hn h1 h2 h3 h4

theorem ratioMixed_pos {X Y : Fin n → ℝ} (hX : Monotone X) (hY : Monotone Y)
    (hK : ∀ i j, HasMixedDerivs (bridgeKernel D) (entryOrder X i) (entryOrder Y j) (X i) (Y j)) :
    0 < detMixed (bridgeKernel D) X Y / detMixed (heatPair 1) X Y := by
  have h1 (i : Fin n) : |X i| ≤ ∑ i, |X i| := Finset.single_le_sum (f := fun i => |X i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 (i : Fin n) : |Y i| ≤ ∑ i, |Y i| := Finset.single_le_sum (f := fun i => |Y i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 : 0 ≤ ∑ i, |X i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h4 : 0 ≤ ∑ i, |Y i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact (Real.exp_pos _).trans_le (exp_le_ratioMixed hC hκ0 hκ hD n (L := 2 + ∑ i, |X i| + ∑ i, |Y i|) (by linarith) le_rfl hX hY hK
    (fun i => (h1 i).trans (by linarith)) fun i => (h2 i).trans (by linarith))

/-- the comparison at the nearby lists -/
theorem eventually_abs_log_le (N : ℕ) {L : ℝ} (hL : 2 ≤ L) (hn : n + 1 ≤ N) {X Y : Fin n → ℝ} {X' Y' : Fin (n + 1) → ℝ}
    (sX : Monotone X) (sY : Monotone Y) (sX' : Monotone X') (sY' : Monotone Y') (hX : ∀ i : Fin n, X' i.castSucc ≤ X i)
    (hY : ∀ i : Fin n, Y' i.castSucc ≤ Y i) (hX2 : ∀ i : Fin n, X i ≤ X' i.succ) (hY2 : ∀ i : Fin n, Y i ≤ Y' i.succ)
    (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) (bX' : ∀ i, |X' i| ≤ L) (bY' : ∀ i, |Y' i| ≤ L) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      |Real.log (detAt (bridgeKernel D) (spreadAt X' a) (spreadAt Y' a) / detAt (heatPair 1) (spreadAt X' a) (spreadAt Y' a)) -
        Real.log (detAt (bridgeKernel D) (spreadAt X a) (spreadAt Y a) / detAt (heatPair 1) (spreadAt X a) (spreadAt Y a))| ≤
        513 * C + 9 * (C * truncRadius C κ N (L + 1)) := by
  filter_upwards [(spread sX one_pos).2, (spread sY one_pos).2, (spread sX' one_pos).2, (spread sY' one_pos).2,
    eventually_spreadAt_le bX, eventually_spreadAt_le bY, eventually_spreadAt_le bX', eventually_spreadAt_le bY',
    self_mem_nhdsWithin] with a h1 h2 h3 h4 h5 h6 h7 h8 ha
  have ha : (0 : ℝ) < a := ha
  have low {A : Fin n → ℝ} {A' : Fin (n + 1) → ℝ} (h : ∀ i : Fin n, A' i.castSucc ≤ A i) (i : Fin n) :
      spreadAt A' a i.castSucc ≤ spreadAt A a i := by
    simp only [spreadAt, Fin.val_castSucc]; linarith [h i]
  have up {A : Fin n → ℝ} {A' : Fin (n + 1) → ℝ} (h : ∀ i : Fin n, A i ≤ A' i.succ) (i : Fin n) :
      spreadAt A a i ≤ spreadAt A' a i.succ := by
    simp only [spreadAt, Fin.val_succ]; push_cast; linarith [h i]
  exact abs_log_detAt_ratio_le hC hκ0 hκ hD N (by linarith) hn h1 h2 h3 h4 (low hX) (low hY) (up hX2) (up hY2) h5 h6 h7 h8

end
end SGF
