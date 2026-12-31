module
public import SinkhornGradientFlow.Comparison.ListPairs
import Mathlib.Tactic

/-! # The determinant comparison for lists

Appendix A.2 (`sc:bridge`) of the manuscript: one step between two pairs of lists is one insertion, or two insertions
into and out of a longer pair; and the final constants. -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SGF

theorem IsBridgePotential.mono {C C' : ℝ} (h : C ≤ C') {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) :
    IsBridgePotential C' D where
  continuousOn := hD.continuousOn
  le τ hτ x := (hD.le τ hτ x).trans h
  ge_sq τ hτ x := (neg_le_neg (mul_le_mul_of_nonneg_right h (by positivity))).trans (hD.ge_sq τ hτ x)
  ge_inv τ hτ x := (neg_le_neg (div_le_div_of_nonneg_right h hτ.1.le)).trans (hD.ge_inv τ hτ x)
  variation L hL := (hD.variation L hL).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (by linarith)))

theorem detRatio_eq {n : ℕ} (D : ℝ → ℝ → ℝ) {X Y : List ℝ} (hX : X.length = n) (hY : Y.length = n) :
    detRatio D X Y = detMixed (bridgeKernel D) (entries n X) (entries n Y) / detMixed (heatPair 1) (entries n X) (entries n Y) := by
  rw [detRatio, det_listKernel hX hY, det_listKernel hX hY]; rfl

section
variable {C κ : ℝ} (hC : 1 ≤ C) (hκ0 : 0 ≤ κ) (hκ : 3 * C * (3 + Real.log (27 + 4 * C + 4 * κ)) ≤ κ)
  {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D)
include hC hκ0 hκ hD

/-- the constant of one insertion -/
theorem eventually_insert_le (N : ℕ) {L : ℝ} (hL : 2 ≤ L) {n : ℕ} (hn : n + 1 ≤ N) {X Y X' Y' : List ℝ} {a b : ℝ}
    (lX : X.length = n) (lY : Y.length = n) (sX : X.Pairwise (· ≤ ·)) (sY : Y.Pairwise (· ≤ ·)) (sX' : X'.Pairwise (· ≤ ·))
    (sY' : Y'.Pairwise (· ≤ ·)) (pX : X'.Perm (a :: X)) (pY : Y'.Perm (b :: Y)) (bX : ∀ x ∈ X', x ∈ Icc (-L) L)
    (bY : ∀ x ∈ Y', x ∈ Icc (-L) L) : ∀ᶠ e : ℝ in 𝓝[>] 0,
      |Real.log (detAt (bridgeKernel D) (spreadAt (entries (n + 1) X') e) (spreadAt (entries (n + 1) Y') e) /
            detAt (heatPair 1) (spreadAt (entries (n + 1) X') e) (spreadAt (entries (n + 1) Y') e)) -
        Real.log (detAt (bridgeKernel D) (spreadAt (entries n X) e) (spreadAt (entries n Y) e) /
            detAt (heatPair 1) (spreadAt (entries n X) e) (spreadAt (entries n Y) e))| ≤
        513 * C + 9 * (C * truncRadius C κ N (L + 1)) := by
  have lX' : X'.length = n + 1 := by rw [pX.length_eq, List.length_cons, lX]
  have lY' : Y'.length = n + 1 := by rw [pY.length_eq, List.length_cons, lY]
  have iX := interlace lX sX sX' pX
  have iY := interlace lY sY sY' pY
  exact eventually_abs_log_le hC hκ0 hκ hD N hL hn (monotone_entries lX sX) (monotone_entries lY sY) (monotone_entries lX' sX')
    (monotone_entries lY' sY') iX.1 iY.1 iX.2 iY.2
    (abs_entries_le lX fun x hx => bX x (pX.mem_iff.2 (List.mem_cons_of_mem _ hx)))
    (abs_entries_le lY fun x hx => bY x (pY.mem_iff.2 (List.mem_cons_of_mem _ hx))) (abs_entries_le lX' bX) (abs_entries_le lY' bY)

theorem tendsto_log_ratio {n : ℕ} {X Y : List ℝ} (h : IsListPair (bridgeKernel D) X Y) (lX : X.length = n) :
    Tendsto (fun e => Real.log (detAt (bridgeKernel D) (spreadAt (entries n X) e) (spreadAt (entries n Y) e) /
      detAt (heatPair 1) (spreadAt (entries n X) e) (spreadAt (entries n Y) e))) (𝓝[>] 0) (𝓝 (Real.log (detRatio D X Y))) := by
  have lY : Y.length = n := h.1.symm.trans lX
  have mX := monotone_entries lX h.2.1
  have mY := monotone_entries lY h.2.2.1
  rw [detRatio_eq D lX lY]
  exact (tendsto_ratio mX mY (h.hasMixedDerivs lX)).log (ratioMixed_pos hC hκ0 hκ hD mX mY (h.hasMixedDerivs lX)).ne'

/-- insertion of one pair -/
theorem abs_log_insert_le (N : ℕ) {L : ℝ} (hL : 2 ≤ L) {X Y X' Y' : List ℝ} (hn : X.length + 1 ≤ N) {a b : ℝ}
    (h : IsListPair (bridgeKernel D) X Y) (h' : IsListPair (bridgeKernel D) X' Y') (pX : X'.Perm (a :: X))
    (pY : Y'.Perm (b :: Y)) (bX : ∀ x ∈ X', x ∈ Icc (-L) L) (bY : ∀ x ∈ Y', x ∈ Icc (-L) L) :
    |Real.log (detRatio D X' Y') - Real.log (detRatio D X Y)| ≤ 513 * C + 9 * (C * truncRadius C κ N (L + 1)) :=
  le_of_tendsto ((tendsto_log_ratio hC hκ0 hκ hD h' (by rw [pX.length_eq]; rfl)).sub
    (tendsto_log_ratio hC hκ0 hκ hD h rfl)).abs
    (eventually_insert_le hC hκ0 hκ hD N hL hn rfl h.1.symm h.2.1 h.2.2.1 h'.2.1 h'.2.2.1 pX pY bX bY)

/-- two pairs that arise from one longer pair by removing one entry of each list -/
theorem abs_log_two_le (N : ℕ) {L : ℝ} (hL : 2 ≤ L) {X Y X' Y' M M' : List ℝ} (hn : X.length + 1 ≤ N) {a b a' b' : ℝ}
    (h : IsListPair (bridgeKernel D) X Y) (h' : IsListPair (bridgeKernel D) X' Y') (sM : M.Pairwise (· ≤ ·))
    (sM' : M'.Pairwise (· ≤ ·)) (pX : M.Perm (a :: X)) (pY : M'.Perm (b :: Y)) (pX' : M.Perm (a' :: X'))
    (pY' : M'.Perm (b' :: Y')) (bM : ∀ x ∈ M, x ∈ Icc (-L) L) (bM' : ∀ x ∈ M', x ∈ Icc (-L) L) :
    |Real.log (detRatio D X' Y') - Real.log (detRatio D X Y)| ≤ 2 * (513 * C + 9 * (C * truncRadius C κ N (L + 1))) := by
  have hl : X'.length = X.length := by
    have := pX.length_eq.symm.trans pX'.length_eq
    simpa using this.symm
  refine le_of_tendsto ((tendsto_log_ratio hC hκ0 hκ hD h' hl).sub (tendsto_log_ratio hC hκ0 hκ hD h rfl)).abs ?_
  filter_upwards [eventually_insert_le hC hκ0 hκ hD N hL hn rfl h.1.symm h.2.1 h.2.2.1 sM sM' pX pY bM bM',
    eventually_insert_le hC hκ0 hκ hD N hL hn hl (h'.1.symm.trans hl) h'.2.1 h'.2.2.1 sM sM' pX' pY' bM bM'] with e h1 h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- **one step between two pairs** -/
theorem abs_log_oneStep_le {n : ℕ} {L : ℝ} (hL : 2 ≤ L) {X Y X' Y' : List ℝ} (h : IsListPair (bridgeKernel D) X Y)
    (h' : IsListPair (bridgeKernel D) X' Y') (hb : ∀ x ∈ X ++ Y ++ X' ++ Y', x ∈ Icc (-L) L) (hn : X.length ≤ n)
    (hs : IsOneStep X Y X' Y') :
    |Real.log (detRatio D X' Y') - Real.log (detRatio D X Y)| ≤ 2 * (513 * C + 9 * (C * truncRadius C κ (n + 1) (L + 1))) := by
  simp only [List.mem_append] at hb
  have hbX : ∀ x ∈ X, x ∈ Icc (-L) L := fun x hx => hb x (.inl (.inl (.inl hx)))
  have hbY : ∀ x ∈ Y, x ∈ Icc (-L) L := fun x hx => hb x (.inl (.inl (.inr hx)))
  have hbX' : ∀ x ∈ X', x ∈ Icc (-L) L := fun x hx => hb x (.inl (.inr hx))
  have hbY' : ∀ x ∈ Y', x ∈ Icc (-L) L := fun x hx => hb x (.inr hx)
  have hLm : L ∈ Icc (-L) L := ⟨by linarith, le_rfl⟩
  -- a longer list, sorted
  have srt (l : List ℝ) : (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b)) (fun a b c h1 h2 => by simp_all; linarith)
      (fun a b => by simpa using le_total a b) l
  have prm (l : List ℝ) : (l.mergeSort (· ≤ ·)).Perm l := List.mergeSort_perm l _
  rcases hs with ⟨a, b, pX, pY⟩ | ⟨l, a, a', pX, pX', rfl⟩ | ⟨l, b, b', pY, pY', rfl⟩
  · have h1 := abs_log_insert_le hC hκ0 hκ hD (n + 1) hL (by lia) h h' pX pY hbX' hbY'
    have h2 := (abs_nonneg _).trans h1
    linarith
  · refine abs_log_two_le hC hκ0 hκ hD (n + 1) hL (by lia) h h' (srt (a' :: X)) (srt (L :: Y')) (prm _) (prm _)
      ((prm _).trans (((pX.cons a').trans (List.Perm.swap _ _ _)).trans (pX'.symm.cons a))) (prm _) (fun x hx => ?_) fun x hx => ?_
    · rcases List.mem_cons.1 ((prm _).mem_iff.1 hx) with rfl | hx
      · exact hbX' _ (pX'.mem_iff.2 List.mem_cons_self)
      · exact hbX x hx
    · rcases List.mem_cons.1 ((prm _).mem_iff.1 hx) with rfl | hx
      · exact hLm
      · exact hbY x hx
  · refine abs_log_two_le hC hκ0 hκ hD (n + 1) hL (by lia) h h' (srt (L :: X')) (srt (b' :: Y)) (prm _) (prm _) (prm _)
      ((prm _).trans (((pY.cons b').trans (List.Perm.swap _ _ _)).trans (pY'.symm.cons b))) (fun x hx => ?_) fun x hx => ?_
    · rcases List.mem_cons.1 ((prm _).mem_iff.1 hx) with rfl | hx
      · exact hLm
      · exact hbX x hx
    · rcases List.mem_cons.1 ((prm _).mem_iff.1 hx) with rfl | hx
      · exact hbY' _ (pY'.mem_iff.2 List.mem_cons_self)
      · exact hbY x hx

end

theorem log_shift_le (n : ℕ) {L : ℝ} (hL : 2 ≤ L) : Real.log (4 + n + L) ≤ 2 * Real.log (2 + n + L) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [← Real.log_rpow (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine Real.log_le_log (by linarith) ?_
  push_cast
  nlinarith

/-- the final constant for one step -/
theorem oneStep_const {C κ : ℝ} (hC : 1 ≤ C) (hκ0 : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 2 ≤ L) :
    2 * (513 * C + 9 * (C * truncRadius C κ (n + 1) (L + 1))) ≤
      (585 * C + 144 * (C * √(C + κ + 6))) * (L + √(n * Real.log (2 + n + L))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set q := n * Real.log (2 + n + L) with hq
  have h1 : logSize (n + 1) (L + 1) ≤ 4 * q := by
    rw [logSize, hq]
    have e : 2 + ((n + 1 : ℕ) : ℝ) + (L + 1) = 4 + n + L := by push_cast; ring
    rw [e]
    have h2 := log_shift_le n hL
    have h3 : 0 ≤ Real.log (2 + n + L) := Real.log_nonneg (by linarith)
    push_cast
    calc ((n : ℝ) + 1) * Real.log (4 + n + L) ≤ (2 * n) * (2 * Real.log (2 + n + L)) :=
          mul_le_mul (by linarith) h2 (Real.log_nonneg (by linarith)) (by linarith)
      _ = _ := by ring
  have h2 : √((C + κ + 6) * logSize (n + 1) (L + 1)) ≤ √(C + κ + 6) * (2 * √q) := by
    rw [Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc _ ≤ √(4 * q) := Real.sqrt_le_sqrt h1
      _ = 2 * √q := by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set s := √(C + κ + 6)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr : 0 ≤ √q := Real.sqrt_nonneg _
  have h3 : truncRadius C κ (n + 1) (L + 1) ≤ 4 * L + 8 * (s * √q) := by
    rw [truncRadius]; linarith
  have h4 : 0 ≤ C * √q := by positivity
  have h5 : 0 ≤ C * s * L := by positivity
  have h6 : C * 2 ≤ C * L := by gcongr
  calc _ ≤ 2 * (513 * C + 9 * (C * (4 * L + 8 * (s * √q)))) := by gcongr
    _ ≤ _ := by nlinarith

/-- the final constant for the lower bound -/
theorem lower_const {κ : ℝ} (hκ0 : 0 ≤ κ) (n : ℕ) {L : ℝ} (hL : 2 ≤ L) :
    κ * logSize n (L + 1) ≤ 2 * κ * n * Real.log (2 + n + L) := by
  have h := log_shift_le n hL
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : Real.log (2 + n + (L + 1)) ≤ 2 * Real.log (2 + n + L) :=
    (Real.log_le_log (by linarith) (by linarith)).trans h
  rw [logSize]
  calc κ * (n * Real.log (2 + n + (L + 1))) ≤ κ * (n * (2 * Real.log (2 + n + L))) := by gcongr
    _ = _ := by ring

end SGF
