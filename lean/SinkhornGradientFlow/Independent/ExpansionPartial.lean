module
public import Mathlib
public import SinkhornGradientFlow.Independent.DerivImplicit

/-!
# Partial derivatives in one of two variables, and commutation with Taylor remainders
-/

public section
open Set Metric Filter Topology
open scoped ContDiff Nat
noncomputable section
namespace SGF.Partial
open SGF.Bnd

section symm

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {O : Set E} {f : E → G}

lemma dir_smooth (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (e : E) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z e) O :=
  (hf.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

/-- directional derivatives commute -/
lemma dir_comm (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (a b : E) {z : E} (hz : z ∈ O) :
    fderiv ℝ (fun z => fderiv ℝ f z a) z b = fderiv ℝ (fun z => fderiv ℝ f z b) z a := by
  have c : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hO.mem_nhds hz)
  have d : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_of_isOpen hO (m := ∞) (by simp)).contDiffAt (hO.mem_nhds hz)).differentiableAt
      (by simp)
  have h2 : ∀ a b : E, fderiv ℝ (fun z => fderiv ℝ f z a) z b = fderiv ℝ (fderiv ℝ f) z b a := by
    intro a b
    rw [fderiv_clm_apply d (differentiableAt_const a)]
    simp
  rw [h2, h2]
  have s : IsSymmSndFDerivAt ℝ f z := c.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)
  exact s.eq b a

/-- a directional derivative has the bounds of one higher order -/
lemma dir_bound (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (e : E) {z : E} (hz : z ∈ O) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => fderiv ℝ f z e) z‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f z‖ * ‖e‖ := by
  have c : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
    (hf.fderiv_of_isOpen hO (m := ∞) (by simp)).contDiffAt (hO.mem_nhds hz)
  have e1 : (fun z => fderiv ℝ f z e) = (ContinuousLinearMap.apply ℝ G e) ∘ fderiv ℝ f := rfl
  rw [e1]
  refine ((ContinuousLinearMap.apply ℝ G e).norm_iteratedFDeriv_comp_left c
    (WithTop.coe_le_coe.2 le_top)).trans ?_
  rw [norm_iteratedFDeriv_fderiv, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L => ?_
  rw [ContinuousLinearMap.apply_apply, mul_comm]
  exact L.le_opNorm e

end symm

/-! ### derivatives in the second variable -/

section partialx

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {S : Set (A × E)} {R : A × E → ℝ}

/-- `j` derivatives in the second variable -/
def Dx : (j : ℕ) → (Fin j → E) → (A × E → ℝ) → A × E → ℝ
  | 0, _, R => R
  | j + 1, v, R => fun z => fderiv ℝ (Dx j (Fin.tail v) R) z (0, v 0)

lemma Dx_smooth (hS : IsOpen S) (hR : ContDiffOn ℝ ∞ R S) (j : ℕ) (v : Fin j → E) :
    ContDiffOn ℝ ∞ (Dx j v R) S := by
  induction j with
  | zero => exact hR
  | succ j ih => exact dir_smooth hS (ih (Fin.tail v)) _

lemma Dx_bound (hS : IsOpen S) (hR : ContDiffOn ℝ ∞ R S) (j : ℕ) (v : Fin j → E) {z : A × E}
    (hz : z ∈ S) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (Dx j v R) z‖ ≤ ‖iteratedFDeriv ℝ (k + j) R z‖ * ∏ i, ‖v i‖ := by
  induction j generalizing k with
  | zero => simp [Dx]
  | succ j ih =>
    refine (dir_bound hS (Dx_smooth hS hR j (Fin.tail v)) _ hz k).trans ?_
    have n : ‖((0 : A), v 0)‖ = ‖v 0‖ := by simp [Prod.norm_def]
    rw [n, Fin.prod_univ_succ]
    have h := ih (Fin.tail v) (k + 1)
    have e : k + 1 + j = k + (j + 1) := by omega
    rw [e] at h
    refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq ?_
    simp only [Fin.tail]
    ring

lemma Dx_eq {T : Set A} {U : Set E} (hT : IsOpen T) (hU : IsOpen U)
    (hR : ContDiffOn ℝ ∞ R (T ×ˢ U)) (j : ℕ) (v : Fin j → E) {a : A} (ha : a ∈ T) :
    ∀ x ∈ U, iteratedFDeriv ℝ j (fun x => R (a, x)) x v = Dx j v R (a, x) := by
  have O : IsOpen (T ×ˢ U) := hT.prod hU
  have mt : MapsTo (fun x : E => (a, x)) U (T ×ˢ U) := fun x hx => ⟨ha, hx⟩
  have cf : ContDiffOn ℝ ∞ (fun x => R (a, x)) U :=
    hR.comp (contDiff_const.prodMk contDiff_id).contDiffOn mt
  induction j with
  | zero => intro x _; simp [Dx]
  | succ j ih =>
    intro x hx
    have d : DifferentiableAt ℝ (iteratedFDeriv ℝ j (fun x => R (a, x))) x := by
      have c := cf.contDiffAt (hU.mem_nhds hx)
      exact (c.iteratedFDeriv_right (m := 1) (i := j)
        (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
    rw [iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply d]
    have ev : (fun x => iteratedFDeriv ℝ j (fun x => R (a, x)) x (Fin.tail v))
        =ᶠ[𝓝 x] fun x => Dx j (Fin.tail v) R (a, x) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih (Fin.tail v) y hy
    rw [ev.fderiv_eq]
    have dH : DifferentiableAt ℝ (Dx j (Fin.tail v) R) (a, x) :=
      ((Dx_smooth O hR j (Fin.tail v)).contDiffAt (O.mem_nhds (mt hx))).differentiableAt (by simp)
    have h := dH.hasFDerivAt.comp x (hasFDerivAt_prodMk_right a x)
    exact congrArg (fun L : E →L[ℝ] ℝ => L (v 0)) h.fderiv

/-- derivatives in the two variables commute -/
lemma Dx_comm (hS : IsOpen S) (hR : ContDiffOn ℝ ∞ R S) (j : ℕ) (v : Fin j → E) (h : A) :
    ∀ z ∈ S, fderiv ℝ (Dx j v R) z (h, 0)
      = Dx j v (fun z => fderiv ℝ R z (h, 0)) z := by
  induction j with
  | zero => intro z _; rfl
  | succ j ih =>
    intro z hz
    change fderiv ℝ (fun z => fderiv ℝ (Dx j (Fin.tail v) R) z (0, v 0)) z (h, 0) = _
    rw [dir_comm hS (Dx_smooth hS hR j (Fin.tail v)) (0, v 0) (h, 0) hz]
    have ev : (fun z => fderiv ℝ (Dx j (Fin.tail v) R) z (h, 0))
        =ᶠ[𝓝 z] Dx j (Fin.tail v) (fun z => fderiv ℝ R z (h, 0)) := by
      filter_upwards [hS.mem_nhds hz] with y hy
      exact ih (Fin.tail v) y hy
    rw [ev.fderiv_eq]
    rfl

end partialx

/-! ### commutation with the Taylor remainder -/

section taylor

variable {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {w u : ℝ × E → G} {s : Set E} {β t : ℝ}

lemma db_congr (hs : IsOpen s) (h : EqOn w u (Ioo (-β) β ×ˢ s)) (n : ℕ) :
    EqOn (db n w) (db n u) (Ioo (-β) β ×ˢ s) := by
  have O : IsOpen (Ioo (-β) β ×ˢ s) := isOpen_Ioo.prod hs
  induction n with
  | zero => exact h
  | succ n ih =>
    intro y hy
    rw [db_succ, db_succ]
    change fderiv ℝ (db n w) y (1, 0) = fderiv ℝ (db n u) y (1, 0)
    have ev : db n w =ᶠ[𝓝 y] db n u := by
      filter_upwards [O.mem_nhds hy] with x hx
      exact ih hx
    rw [ev.fderiv_eq]

lemma db_dir (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w (Ioo (-β) β ×ˢ s)) (e : ℝ × E) (n : ℕ) :
    EqOn (db n fun y => fderiv ℝ w y e) (fun y => fderiv ℝ (db n w) y e)
      (Ioo (-β) β ×ˢ s) := by
  have O : IsOpen (Ioo (-β) β ×ˢ s) := isOpen_Ioo.prod hs
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro y hy
    rw [db_succ]
    change fderiv ℝ (db n fun y => fderiv ℝ w y e) y (1, 0) = _
    have ev : db n (fun y => fderiv ℝ w y e) =ᶠ[𝓝 y] fun y => fderiv ℝ (db n w) y e := by
      filter_upwards [O.mem_nhds hy] with x hx
      exact ih hx
    rw [ev.fderiv_eq]
    change _ = fderiv ℝ (db (n + 1) w) y e
    rw [db_succ]
    exact dir_comm O (db_contDiffOn hs hw n) e (1, 0) hy

lemma db_clm (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w (Ioo (-β) β ×ˢ s)) (L : G →L[ℝ] H) (n : ℕ) :
    EqOn (db n fun y => L (w y)) (fun y => L (db n w y)) (Ioo (-β) β ×ˢ s) := by
  have O : IsOpen (Ioo (-β) β ×ˢ s) := isOpen_Ioo.prod hs
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro y hy
    rw [db_succ]
    change fderiv ℝ (db n fun y => L (w y)) y (1, 0) = _
    have ev : db n (fun y => L (w y)) =ᶠ[𝓝 y] fun y => L (db n w y) := by
      filter_upwards [O.mem_nhds hy] with x hx
      exact ih hx
    rw [ev.fderiv_eq]
    have d : DifferentiableAt ℝ (db n w) y :=
      ((db_contDiffOn hs hw n).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)
    have h : HasFDerivAt (fun y => L (db n w y)) (L.comp (fderiv ℝ (db n w) y)) y :=
      L.hasFDerivAt.comp y d.hasFDerivAt
    rw [h.fderiv, db_succ]
    rfl

lemma Rtay_clm (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w (Ioo (-β) β ×ˢ s)) (L : G →L[ℝ] H)
    (ht : 0 < t) (htβ : t < β) {z : E} (hz : z ∈ s) :
    Rtay (fun y => L (w y)) t z = L (Rtay w t z) := by
  have m0 : ((0 : ℝ), z) ∈ Ioo (-β) β ×ˢ s := ⟨⟨by linarith, ht.trans htβ⟩, hz⟩
  unfold Rtay
  rw [map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, db_clm hs hw L n m0]

lemma Rtay_congr (hs : IsOpen s) (h : EqOn w u (Ioo (-β) β ×ˢ s)) (ht : 0 < t) (htβ : t < β)
    {z : E} (hz : z ∈ s) : Rtay w t z = Rtay u t z := by
  have m0 : ((0 : ℝ), z) ∈ Ioo (-β) β ×ˢ s := ⟨⟨by linarith, ht.trans htβ⟩, hz⟩
  have mt : (t, z) ∈ Ioo (-β) β ×ˢ s := ⟨⟨by linarith, htβ⟩, hz⟩
  unfold Rtay
  rw [h mt]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [db_congr hs h n m0]

/-- differentiating the remainder in the parameter -/
lemma fderiv_Rtay (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w (Ioo (-β) β ×ˢ s)) (ht : 0 < t)
    (htβ : t < β) {z : E} (hz : z ∈ s) (e : E) :
    fderiv ℝ (Rtay w t) z e = Rtay (fun y => fderiv ℝ w y (0, e)) t z := by
  have O : IsOpen (Ioo (-β) β ×ˢ s) := isOpen_Ioo.prod hs
  have m0 : ((0 : ℝ), z) ∈ Ioo (-β) β ×ˢ s := ⟨⟨by linarith, ht.trans htβ⟩, hz⟩
  have mt : (t, z) ∈ Ioo (-β) β ×ˢ s := ⟨⟨by linarith, htβ⟩, hz⟩
  have part : ∀ (u : ℝ × E → G), ContDiffOn ℝ ∞ u (Ioo (-β) β ×ˢ s) → ∀ b : ℝ,
      (b, z) ∈ Ioo (-β) β ×ˢ s →
      HasFDerivAt (fun x => u (b, x))
        ((fderiv ℝ u (b, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z := by
    intro u hu b hb
    have d : DifferentiableAt ℝ u (b, z) :=
      (hu.contDiffAt (O.mem_nhds hb)).differentiableAt (by simp)
    exact d.hasFDerivAt.comp z (hasFDerivAt_prodMk_right b z)
  have H : HasFDerivAt (fun x => w (t, x)
      - ∑ n ∈ Finset.range 50, (t ^ n / (n ! : ℝ)) • db n w (0, x))
      ((fderiv ℝ w (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)
        - ∑ n ∈ Finset.range 50, (t ^ n / (n ! : ℝ))
          • (fderiv ℝ (db n w) (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z := by
    refine HasFDerivAt.sub (part w hw t mt) ?_
    refine HasFDerivAt.fun_sum fun n _ => ?_
    exact (part (db n w) (db_contDiffOn hs hw n) 0 m0).const_smul (t ^ n / (n ! : ℝ))
  have e1 : Rtay w t = fun x => w (t, x)
      - ∑ n ∈ Finset.range 50, (t ^ n / (n ! : ℝ)) • db n w (0, x) := rfl
  rw [e1, H.fderiv]
  unfold Rtay
  rw [_root_.sub_apply, _root_.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [db_dir hs hw (0, e) n m0]
  rfl

end taylor

end SGF.Partial
