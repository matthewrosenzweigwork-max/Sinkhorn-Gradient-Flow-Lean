module
public import SinkhornGradientFlow.Comparison.MeshLimit
import Mathlib.Tactic

/-! # The determinant comparison for strictly increasing lists

Appendix A.2 (`sc:bridge`) of the manuscript, `sc:Zlower` and `sc:bridgecompare`, when no entry is repeated. -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SGF
variable {n : ℕ}

/-- `det K(X, Y)` -/
@[expose] noncomputable def detAt (K : ℝ → ℝ → ℝ) (X Y : Fin n → ℝ) : ℝ := (Matrix.of fun i j => K (X i) (Y j)).det

theorem detAt_heat_pos {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y) : 0 < detAt (heatPair 1) X Y :=
  strictTotPos_heatPair one_pos n X Y hX hY

theorem toReal_ordDet {K : ℝ → ℝ → ℝ} (hK : StrictTotPos K) {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
    (ordDet K X Y).toReal = detAt K X Y := by
  rw [ordDet_of_strictMono _ hX hY, ENNReal.toReal_ofReal (hK n X Y hX hY).le]; rfl

theorem tendsto_detAt {K : ℕ → ℝ → ℝ → ℝ} {K' : ℝ → ℝ → ℝ} (h : ∀ x y, Tendsto (fun m => K m x y) atTop (𝓝 (K' x y)))
    (X Y : Fin n → ℝ) : Tendsto (fun m => detAt (K m) X Y) atTop (𝓝 (detAt K' X Y)) := by
  have h1 : Tendsto (fun m => Matrix.of fun i j => K m (X i) (Y j)) atTop (𝓝 (Matrix.of fun i j => K' (X i) (Y j))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h (X i) (Y j)
  exact ((continuous_id.matrix_det).tendsto _).comp h1

section
variable {C κ : ℝ} (hC : 1 ≤ C) (hκ0 : 0 ≤ κ) (hκ : 3 * C * (3 + Real.log (27 + 4 * C + 4 * κ)) ≤ κ)
  {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) (N : ℕ) {L : ℝ} (hL : 2 ≤ L)
include hC hκ0 hκ hD hL

/-- one family of meshes for all lists of length at most `N` -/
theorem exists_mesh_family : ∃ K : ℕ → ℝ → ℝ → ℝ, (∀ m, StrictTotPos (K m)) ∧
    (∀ x y, Tendsto (fun m => K m x y) atTop (𝓝 (bridgeKernel D x y))) ∧
    (∀ m n, n ≤ N → ∀ X Y : Fin n → ℝ, StrictMono X → StrictMono Y → (∀ i, |X i| ≤ L) → (∀ i, |Y i| ≤ L) →
      Real.log (detAt (heatPair 1) X Y) - Real.log (detAt (K m) X Y) ≤ κ * logSize N L) ∧
    ∀ᶠ m in atTop, ∀ n, n + 1 ≤ N → ∀ (X Y : Fin n → ℝ) (X' Y' : Fin (n + 1) → ℝ), StrictMono X → StrictMono Y →
      StrictMono X' → StrictMono Y' → (∀ i : Fin n, X' i.castSucc ≤ X i) → (∀ i : Fin n, Y' i.castSucc ≤ Y i) →
      (∀ i : Fin n, X i ≤ X' i.succ) → (∀ i : Fin n, Y i ≤ Y' i.succ) → (∀ i, |X i| ≤ L) → (∀ i, |Y i| ≤ L) →
      (∀ i, |X' i| ≤ L) → (∀ i, |Y' i| ≤ L) →
      |(Real.log (detAt (K m) X' Y') - Real.log (detAt (heatPair 1) X' Y')) -
        (Real.log (detAt (K m) X Y) - Real.log (detAt (heatPair 1) X Y))| ≤ 513 * C + 9 * (C * truncRadius C κ N L) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hA := one_le_momentMax hC0 hκ0 N hL
  have hR : 1 ≤ truncRadius C κ N L := by
    rw [truncRadius]; linarith [Real.sqrt_nonneg ((C + κ + 6) * logSize N L)]
  choose T hT hcell hsum V hV0 hV hVsum using fun m : ℕ => exists_good_mesh (by linarith : 0 < C) hD hA hR (Nat.succ_pos m)
  have hMP (m) := hD.isMeshPotential (hT m)
  have hδ0 (m : ℕ) : 0 ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
  have hw (m j : ℕ) := (hMP m).isMeshWeight (hδ0 m) j
  have hmδ (m : ℕ) : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ≤ 1 := (mul_one_div_cancel (by positivity)).le
  let K : ℕ → ℝ → ℝ → ℝ := fun m => meshKernel (T m) (expWeight (1 / ((m + 1 : ℕ) : ℝ)) fun j => D (T m j)) (m + 1)
  have hK (m) : StrictTotPos (K m) := (meshKernel_spec (hT m) (hw m) (m + 1)).1
  have hlog (m : ℕ) {l : ℕ} {X Y : Fin l → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
      meshLog (T m) (expWeight (1 / ((m + 1 : ℕ) : ℝ)) fun j => D (T m j)) (m + 1) X Y = Real.log (detAt (K m) X Y) := by
    rw [meshLog, toReal_ordDet (hK m) hX hY]
  have hlog0 (m : ℕ) {l : ℕ} {X Y : Fin l → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
      meshLog (T m) (expWeight (1 / ((m + 1 : ℕ) : ℝ)) fun j => D (T m j)) 0 X Y = Real.log (detAt (heatPair 1) X Y) := by
    rw [meshLog, meshKernel, toReal_ordDet (strictTotPos_heatPair one_pos) hX hY]
  refine ⟨K, hK, tendsto_meshKernel hD hT hcell, fun m n hn X Y hX hY bX bY => ?_, ?_⟩
  · rw [← hlog0 m hX hY, ← hlog m hX hY]
    exact meshLog_loss_le (hT m) (hMP m) hC (hδ0 m) hκ0 hκ hn hL hX hY bX bY (hmδ m) (hsum m) le_rfl
  · have hlim : Tendsto (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) * (C * N * momentMax C κ N L)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (C * N * momentMax C κ N L)
      simpa using this
    filter_upwards [hlim.eventually (eventually_le_nhds one_pos)] with m hsmall n hn X Y X' Y' sX sY sX' sY' h1 h2 h3 h4 b1 b2 b3 b4
    rw [← hlog0 m sX sY, ← hlog m sX sY, ← hlog0 m sX' sY', ← hlog m sX' sY']
    exact abs_meshLog_compare_le (hT m) (hMP m) hC (hδ0 m) hκ0 hκ hn hL (hmδ m) (hsum m) hsmall (hV0 m) (hV m) (hVsum m)
      sX sY sX' sY' h1 h2 h3 h4 b1 b2 b3 b4

/-- **lower bound** -/
theorem detAt_bridge_ge (hn : n ≤ N) {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y) (bX : ∀ i, |X i| ≤ L)
    (bY : ∀ i, |Y i| ≤ L) :
    Real.exp (-(κ * logSize N L)) * detAt (heatPair 1) X Y ≤ detAt (bridgeKernel D) X Y := by
  obtain ⟨K, hK, hlim, hlow, -⟩ := exists_mesh_family hC hκ0 hκ hD N hL
  refine ge_of_tendsto' (tendsto_detAt hlim X Y) fun m => ?_
  have h := hlow m n hn X Y hX hY bX bY
  have h0 := detAt_heat_pos hX hY
  have h1 : 0 < detAt (K m) X Y := hK m n X Y hX hY
  rw [← Real.exp_log h1]
  nth_rewrite 1 [← Real.exp_log h0]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

theorem detAt_bridge_pos (hn : n ≤ N) {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y) (bX : ∀ i, |X i| ≤ L)
    (bY : ∀ i, |Y i| ≤ L) : 0 < detAt (bridgeKernel D) X Y :=
  (mul_pos (Real.exp_pos _) (detAt_heat_pos hX hY)).trans_le (detAt_bridge_ge hC hκ0 hκ hD N hL hn hX hY bX bY)

/-- **comparison under insertion of a pair** -/
theorem abs_log_detAt_ratio_le (hn : n + 1 ≤ N) {X Y : Fin n → ℝ} {X' Y' : Fin (n + 1) → ℝ} (sX : StrictMono X)
    (sY : StrictMono Y) (sX' : StrictMono X') (sY' : StrictMono Y') (hX : ∀ i : Fin n, X' i.castSucc ≤ X i)
    (hY : ∀ i : Fin n, Y' i.castSucc ≤ Y i) (hX2 : ∀ i : Fin n, X i ≤ X' i.succ) (hY2 : ∀ i : Fin n, Y i ≤ Y' i.succ)
    (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) (bX' : ∀ i, |X' i| ≤ L) (bY' : ∀ i, |Y' i| ≤ L) :
    |Real.log (detAt (bridgeKernel D) X' Y' / detAt (heatPair 1) X' Y') -
      Real.log (detAt (bridgeKernel D) X Y / detAt (heatPair 1) X Y)| ≤ 513 * C + 9 * (C * truncRadius C κ N L) := by
  obtain ⟨K, hK, hlim, -, hcmp⟩ := exists_mesh_family hC hκ0 hκ hD N hL
  have p := detAt_bridge_pos hC hκ0 hκ hD N hL ((Nat.le_succ n).trans hn) sX sY bX bY
  have p' := detAt_bridge_pos hC hκ0 hκ hD N hL hn sX' sY' bX' bY'
  rw [Real.log_div p.ne' (detAt_heat_pos sX sY).ne', Real.log_div p'.ne' (detAt_heat_pos sX' sY').ne']
  have t1 := (tendsto_detAt hlim X Y).log p.ne'
  have t2 := (tendsto_detAt hlim X' Y').log p'.ne'
  refine le_of_tendsto ((t2.sub_const _).sub (t1.sub_const _)).abs ?_
  filter_upwards [hcmp] with m h using h n hn X Y X' Y' sX sY sX' sY' hX hY hX2 hY2 bX bY bX' bY'

end
end SGF
