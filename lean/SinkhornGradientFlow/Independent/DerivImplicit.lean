module
public import Mathlib
public import SinkhornGradientFlow.Independent.DerivBounds

/-!
# Implicit equations and Taylor remainders with derivative bounds
-/

@[expose] public section
open Set Metric Filter Topology MeasureTheory Asymptotics
open scoped ContDiff Nat
noncomputable section
namespace SGF.Bnd

/-! ### linear equations `u = r + B(a, u)` -/

def Klin (Kr Ka : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + 2 + Kr n + Ks Ka n + ∑ i ∈ (Finset.range n).attach, Klin Kr Ka i.1
termination_by n
decreasing_by exact Finset.mem_range.1 i.2

lemma Klin_eq (Kr Ka : ℕ → ℕ) (n : ℕ) :
    Klin Kr Ka n = n + 2 + Kr n + Ks Ka n + ∑ i ∈ Finset.range n, Klin Kr Ka i := by
  rw [Klin, Finset.sum_attach (Finset.range n) (fun i => Klin Kr Ka i)]

section lin

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : G →L[ℝ] F →L[ℝ] F} {a : E → G} {r u : E → F} {s : Set E} {z : E} {M : ℝ}

lemma lin_contDiffOn [CompleteSpace F] (ha : ContDiffOn ℝ ∞ a s) (hr : ContDiffOn ℝ ∞ r s)
    (hsmall : ∀ x ∈ s, ‖B (a x)‖ ≤ 1 / 2) (hu : ∀ x ∈ s, u x = r x + B (a x) (u x))
    {N : ℕ∞ω} (hN : N ≤ ∞) : ContDiffOn ℝ N u s := by
  have unit : ∀ x ∈ s, IsUnit (1 - B (a x)) := fun x hx =>
    isUnit_one_sub_of_norm_lt_one ((hsmall x hx).trans_lt (by norm_num))
  have e : ∀ x ∈ s, u x = Ring.inverse (1 - B (a x)) (r x) := by
    intro x hx
    have h : (1 - B (a x)) (u x) = r x := by
      change u x - B (a x) (u x) = r x
      exact sub_eq_of_eq_add (hu x hx)
    have k : (Ring.inverse (1 - B (a x)) * (1 - B (a x))) (u x) = u x := by
      rw [Ring.inverse_mul_cancel _ (unit x hx)]; rfl
    rw [← h]
    exact k.symm
  refine ContDiffOn.congr (fun x hx => ?_) e
  have h1 : ContDiffWithinAt ℝ N (fun x => 1 - B (a x)) s x :=
    contDiffWithinAt_const.sub ((ContDiffOn.continuousLinearMap_comp B ha).contDiffWithinAt hx
      |>.of_le hN)
  have h2 : ContDiffAt ℝ N Ring.inverse (1 - B (a x)) := by
    obtain ⟨w, hw⟩ := unit x hx
    rw [← hw]
    exact contDiffAt_ringInverse ℝ w
  exact (h2.comp_contDiffWithinAt x h1).clm_apply ((hr.contDiffWithinAt hx).of_le hN)

lemma norm_le_two_mul_sub (A : F →L[ℝ] F) (hA : ‖A‖ ≤ 1 / 2) {n : ℕ}
    (m : E [×n]→L[ℝ] F) : ‖m‖ ≤ 2 * ‖(1 - A).compContinuousMultilinearMap m‖ := by
  have e : m = (1 - A).compContinuousMultilinearMap m + A.compContinuousMultilinearMap m := by
    refine ContinuousMultilinearMap.ext fun v => ?_
    rw [add_apply]
    simp [sub_apply]
  have h1 : ‖m‖ ≤ ‖(1 - A).compContinuousMultilinearMap m‖ + 1 / 2 * ‖m‖ := by
    conv_lhs => rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (A.norm_compContinuousMultilinearMap_le m).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  linarith

lemma lin_bound [CompleteSpace F] (hs : IsOpen s) (hz : z ∈ s) (ha : ContDiffOn ℝ ∞ a s)
    (hr : ContDiffOn ℝ ∞ r s) (hB : ‖B‖ ≤ 1) (hsmall : ∀ x ∈ s, ‖B (a x)‖ ≤ 1 / 2)
    (hu : ∀ x ∈ s, u x = r x + B (a x) (u x)) (hM : 2 ≤ M) {Kr Ka : ℕ → ℕ} (n : ℕ)
    (h1 : ∀ i ≤ n, ‖iteratedFDeriv ℝ i r z‖ ≤ M ^ Kr i)
    (h2 : ∀ i ≤ n, ‖iteratedFDeriv ℝ i a z‖ ≤ M ^ Ka i) :
    ‖iteratedFDeriv ℝ n u z‖ ≤ M ^ Klin Kr Ka n := by
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have cu : ContDiffOn ℝ ∞ u s := lin_contDiffOn ha hr hsmall hu le_rfl
    set A0 := B (a z) with hA0
    set da : E → G := fun x => a x - a z with hda
    have cda : ContDiffOn ℝ ∞ da s := ha.sub contDiffOn_const
    set w : E → F := fun x => B (da x) (u x) with hw
    have cw : ContDiffOn ℝ ∞ w s := (ContDiffOn.continuousLinearMap_comp B cda).clm_apply cu
    have eq : ∀ x ∈ s, (1 - A0) (u x) = r x + w x := by
      intro x hx
      have h := hu x hx
      change u x - A0 (u x) = r x + B (a x - a z) (u x)
      rw [map_sub]
      change u x - A0 (u x) = r x + (B (a x) (u x) - A0 (u x))
      conv_lhs => arg 1; rw [h]
      abel
    have D : (1 - A0).compContinuousMultilinearMap (iteratedFDeriv ℝ n u z)
        = iteratedFDeriv ℝ n r z + iteratedFDeriv ℝ n w z := by
      have e1 := (1 - A0).iteratedFDeriv_comp_left (f := u) (x := z) (n := ∞)
        (cu.contDiffAt (hs.mem_nhds hz)) (i := n) (WithTop.coe_le_coe.2 le_top)
      have e2 : (⇑(1 - A0) ∘ u) =ᶠ[𝓝 z] (fun x => r x + w x) := by
        filter_upwards [hs.mem_nhds hz] with x hx using eq x hx
      rw [← e1, (e2.iteratedFDeriv ℝ n).eq_of_nhds]
      exact iteratedFDeriv_add_apply (contDiffAt_of_on hs hz hr n) (contDiffAt_of_on hs hz cw n)
    set S := ∑ i ∈ Finset.range n, Klin Kr Ka i with hS
    have bw : ‖iteratedFDeriv ℝ n w z‖ ≤ M ^ (n + (Ks Ka n + S)) := by
      have h := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one (f := da) (g := u) (s := s)
        (x := z) (N := (n : ℕ∞ω)) (n := n) (cda.of_le (WithTop.coe_le_coe.2 le_top))
        (cu.of_le (WithTop.coe_le_coe.2 le_top)) hs.uniqueDiffOn hz le_rfl hB
      simp only [iFD_eq hs hz] at h
      refine h.trans ?_
      have hC : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i da z‖
          * ‖iteratedFDeriv ℝ (n - i) u z‖ ≤ (n.choose i : ℝ) * M ^ (Ks Ka n + S) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · have : ‖iteratedFDeriv ℝ i da z‖ = 0 := by
            rw [h0, norm_iteratedFDeriv_zero, hda]
            simp
          rw [this, mul_zero, zero_mul]
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM0 _)
        rw [mul_assoc, pow_add]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (pow_nonneg hM0 _))
          (Nat.cast_nonneg _)
        · have e : iteratedFDeriv ℝ i da z = iteratedFDeriv ℝ i a z := by
            have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i) (x := z) (f := a)
              (g := fun _ => a z) (contDiffAt_of_on hs hz ha i) contDiffAt_const
            change iteratedFDeriv ℝ i (a - fun _ => a z) z = _
            rw [h, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
          rw [e]
          exact (h2 i (by omega)).trans (pow_le_pow_right₀ hM1 (le_Ks _ (by omega)))
        · have lt : n - i < n := by omega
          refine (ih (n - i) lt (fun j hj => h1 j (by omega)) (fun j hj => h2 j (by omega))).trans
            (pow_le_pow_right₀ hM1 ?_)
          exact Finset.single_le_sum (f := fun i => Klin Kr Ka i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 lt)
      refine (Finset.sum_le_sum hC).trans ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, pow_add M n, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hM) n)
        (pow_nonneg hM0 _)
    have main := norm_le_two_mul_sub (E := E) A0 (hsmall z hz) (iteratedFDeriv ℝ n u z)
    rw [D] at main
    refine main.trans ?_
    have t1 : ‖iteratedFDeriv ℝ n r z‖ ≤ M ^ (Kr n + (n + (Ks Ka n + S))) :=
      (h1 n le_rfl).trans (pow_le_pow_right₀ hM1 (Nat.le_add_right _ _))
    have t2 := bw.trans (pow_le_pow_right₀ hM1 (Nat.le_add_left (n + (Ks Ka n + S)) (Kr n)))
    have t3 : ‖iteratedFDeriv ℝ n r z + iteratedFDeriv ℝ n w z‖
        ≤ M ^ (Kr n + (n + (Ks Ka n + S)) + 1) := by
      refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
      rw [← two_mul]
      exact two_mul_pow_le hM _
    refine (mul_le_mul_of_nonneg_left t3 (by norm_num)).trans ((two_mul_pow_le hM _).trans
      (pow_le_pow_right₀ hM1 ?_))
    rw [Klin_eq, ← hS]
    omega

end lin

/-! ### nonlinear equations `v = T(z, v)` -/

def Rimp (KT : ℕ → ℕ) (n S : ℕ) : ℕ := 2 + n ! + ∑ j ∈ Finset.range (n + 1), KT (j + 1) + n * (2 + S)

def Kimp (K0 : ℕ) (KT : ℕ → ℕ) : ℕ → ℕ
  | 0 => K0
  | n + 1 =>
    let S := ∑ j ∈ (Finset.range (n + 1)).attach, Kimp K0 KT j.1
    Klin (fun _ => Rimp KT n S) (fun _ => Rimp KT n S) n
termination_by n => n
decreasing_by exact Finset.mem_range.1 j.2

lemma Kimp_succ (K0 : ℕ) (KT : ℕ → ℕ) (n : ℕ) :
    Kimp K0 KT (n + 1) = Klin (fun _ => Rimp KT n (∑ j ∈ Finset.range (n + 1), Kimp K0 KT j))
      (fun _ => Rimp KT n (∑ j ∈ Finset.range (n + 1), Kimp K0 KT j)) n := by
  rw [Kimp]
  simp only [Finset.sum_attach (Finset.range (n + 1)) (fun i => Kimp K0 KT i)]

section nonlin

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]
  {T : E × F → F} {v : E → F} {s : Set E} {W : Set (E × F)}

omit [CompleteSpace F] in
lemma inl_norm : ‖ContinuousLinearMap.inl ℝ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]

omit [CompleteSpace F] in
lemma inr_norm : ‖ContinuousLinearMap.inr ℝ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]

/-- the derivative of a continuous solution -/
lemma hasFDerivAt_of_fixed (hs : IsOpen s) (hW : IsOpen W) (hT : ContDiffOn ℝ ∞ T W)
    (hv : ContinuousOn v s) (hmem : ∀ x ∈ s, (x, v x) ∈ W) (hfix : ∀ x ∈ s, v x = T (x, v x))
    (hsmall : ∀ x ∈ s, ‖(fderiv ℝ T (x, v x)).comp (.inr ℝ E F)‖ ≤ 1 / 2) {z : E} (hz : z ∈ s) :
    HasFDerivAt v (Ring.inverse (1 - (fderiv ℝ T (z, v z)).comp (.inr ℝ E F)) ∘L
      (fderiv ℝ T (z, v z)).comp (.inl ℝ E F)) z := by
  set a := (fderiv ℝ T (z, v z)).comp (.inr ℝ E F) with ha
  set r := (fderiv ℝ T (z, v z)).comp (.inl ℝ E F) with hr
  have unit : IsUnit (1 - a) :=
    isUnit_one_sub_of_norm_lt_one ((hsmall z hz).trans_lt (by norm_num))
  have dT : HasFDerivAt T (fderiv ℝ T (z, v z)) (z, v z) :=
    ((hT.contDiffAt (hW.mem_nhds (hmem z hz))).differentiableAt (by simp)).hasFDerivAt
  set Δ : E → E × F := fun h => (h, v (z + h) - v z) with hΔ
  have cv : ContinuousAt v z := hv.continuousAt (hs.mem_nhds hz)
  have ev : ∀ᶠ h in 𝓝 (0 : E), z + h ∈ s := by
    have : Tendsto (fun h : E => z + h) (𝓝 0) (𝓝 (z + 0)) := tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.eventually (hs.mem_nhds hz)
  have tΔ : Tendsto Δ (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : E => v (z + h)) (𝓝 0) (𝓝 (v z)) := by
      have : Tendsto (fun h : E => z + h) (𝓝 0) (𝓝 (z + 0)) := tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact cv.tendsto.comp this
    have h2 := h1.sub_const (v z)
    rw [sub_self] at h2
    exact tendsto_id.prodMk_nhds h2
  set e : E → F := fun h => (v (z + h) - v z) - a (v (z + h) - v z) - r h with he
  have eo : e =o[𝓝 0] Δ := by
    have h := (hasFDerivAt_iff_isLittleO_nhds_zero.1 dT).comp_tendsto tΔ
    refine h.congr' ?_ EventuallyEq.rfl
    filter_upwards [ev] with h hh
    have s1 : (z, v z) + Δ h = (z + h, v (z + h)) := by
      rw [hΔ, Prod.mk_add_mk, add_sub_cancel]
    have s2 : fderiv ℝ T (z, v z) (Δ h) = r h + a (v (z + h) - v z) := by
      rw [hr, ha, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
      congr 1
      simp [hΔ]
    change T ((z, v z) + Δ h) - T (z, v z) - _ = _
    rw [s1, s2, ← hfix _ hh, ← hfix _ hz, he]
    abel
  have dvO : (fun h => v (z + h) - v z) =O[𝓝 0] fun h : E => h := by
    refine IsBigO.of_bound (4 * ‖r‖ + 1) ?_
    filter_upwards [eo.bound (show (0 : ℝ) < 1 / 4 by norm_num)] with h hb
    set d := v (z + h) - v z with hd
    have n1 : ‖Δ h‖ ≤ ‖h‖ + ‖d‖ := by
      rw [hΔ, Prod.norm_def]
      exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    have n2 : ‖d‖ ≤ ‖e h‖ + ‖a d‖ + ‖r h‖ := by
      have : d = e h + a d + r h := by rw [he]; simp only [← hd]; abel
      conv_lhs => rw [this]
      exact norm_add₃_le
    have n3 : ‖a d‖ ≤ 1 / 2 * ‖d‖ :=
      (a.le_opNorm d).trans (mul_le_mul_of_nonneg_right (hsmall z hz) (norm_nonneg _))
    have n4 := r.le_opNorm h
    have n5 : ‖e h‖ ≤ 1 / 4 * (‖h‖ + ‖d‖) := hb.trans (by linarith)
    nlinarith [norm_nonneg h, norm_nonneg d, norm_nonneg r]
  have ΔO : Δ =O[𝓝 0] fun h : E => h := (isBigO_refl _ _).prod_left dvO
  have eo' : e =o[𝓝 0] fun h : E => h := eo.trans_isBigO ΔO
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have main : (fun h => Ring.inverse (1 - a) (e h)) =o[𝓝 0] fun h : E => h :=
    ((Ring.inverse (1 - a)).isBigO_comp e _).trans_isLittleO eo'
  refine main.congr' (Eventually.of_forall fun h => ?_) EventuallyEq.rfl
  have k : (1 - a) (v (z + h) - v z) = e h + r h := by
    change (v (z + h) - v z) - a (v (z + h) - v z) = _
    rw [he]
    dsimp only
    abel
  have i : Ring.inverse (1 - a) ((1 - a) (v (z + h) - v z)) = v (z + h) - v z := by
    have k' : (Ring.inverse (1 - a) * (1 - a)) (v (z + h) - v z) = v (z + h) - v z := by
      rw [Ring.inverse_mul_cancel _ unit]; rfl
    exact k'
  rw [k, map_add] at i
  change Ring.inverse (1 - a) (e h) = v (z + h) - v z - Ring.inverse (1 - a) (r h)
  rw [← i, add_sub_cancel_right]

/-- the linear equation satisfied by the derivative -/
lemma fderiv_fixed (hs : IsOpen s) (hW : IsOpen W) (hT : ContDiffOn ℝ ∞ T W)
    (hv : ContinuousOn v s) (hmem : ∀ x ∈ s, (x, v x) ∈ W) (hfix : ∀ x ∈ s, v x = T (x, v x))
    (hsmall : ∀ x ∈ s, ‖(fderiv ℝ T (x, v x)).comp (.inr ℝ E F)‖ ≤ 1 / 2) :
    ∀ x ∈ s, fderiv ℝ v x = (fderiv ℝ T (x, v x)).comp (.inl ℝ E F)
      + ContinuousLinearMap.compL ℝ E F F ((fderiv ℝ T (x, v x)).comp (.inr ℝ E F))
        (fderiv ℝ v x) := by
  intro x hx
  have h := hasFDerivAt_of_fixed hs hW hT hv hmem hfix hsmall hx
  set a := (fderiv ℝ T (x, v x)).comp (.inr ℝ E F) with ha
  set r := (fderiv ℝ T (x, v x)).comp (.inl ℝ E F) with hr
  have unit : IsUnit (1 - a) :=
    isUnit_one_sub_of_norm_lt_one ((hsmall x hx).trans_lt (by norm_num))
  rw [h.fderiv, ContinuousLinearMap.compL_apply]
  have k : (1 - a) ∘L (Ring.inverse (1 - a) ∘L r) = r := by
    rw [← ContinuousLinearMap.comp_assoc]
    have : (1 - a) ∘L Ring.inverse (1 - a) = ContinuousLinearMap.id ℝ F :=
      Ring.mul_inverse_cancel _ unit
    rw [this, ContinuousLinearMap.id_comp]
  rw [ContinuousLinearMap.sub_comp] at k
  have i : (1 : F →L[ℝ] F) ∘L (Ring.inverse (1 - a) ∘L r) = Ring.inverse (1 - a) ∘L r :=
    ContinuousLinearMap.id_comp _
  rw [i] at k
  exact sub_eq_iff_eq_add.1 k

lemma fixed_contDiffOn (hs : IsOpen s) (hW : IsOpen W) (hT : ContDiffOn ℝ ∞ T W)
    (hv : ContinuousOn v s) (hmem : ∀ x ∈ s, (x, v x) ∈ W) (hfix : ∀ x ∈ s, v x = T (x, v x))
    (hsmall : ∀ x ∈ s, ‖(fderiv ℝ T (x, v x)).comp (.inr ℝ E F)‖ ≤ 1 / 2) :
    ContDiffOn ℝ ∞ v s := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n with
  | zero => rw [Nat.cast_zero, contDiffOn_zero]; exact hv
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hasFDerivAt_of_fixed hs hW hT hv hmem hfix hsmall
      hx).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    have g : ContDiffOn ℝ ∞ (fderiv ℝ T) W := hT.fderiv_of_isOpen hW (by norm_num)
    have pair : ContDiffOn ℝ n (fun x => (x, v x)) s := contDiffOn_id.prodMk ih
    have D : ContDiffOn ℝ n (fun x => fderiv ℝ T (x, v x)) s :=
      (g.of_le (WithTop.coe_le_coe.2 le_top)).comp pair hmem
    have ca : ContDiffOn ℝ n (fun x => (fderiv ℝ T (x, v x)).comp (.inr ℝ E F)) s :=
      D.clm_comp contDiffOn_const
    have cr : ContDiffOn ℝ n (fun x => (fderiv ℝ T (x, v x)).comp (.inl ℝ E F)) s :=
      D.clm_comp contDiffOn_const
    have eq := fderiv_fixed hs hW hT hv hmem hfix hsmall
    have res : ContDiffOn ℝ n (fun x => Ring.inverse (1 - (fderiv ℝ T (x, v x)).comp
        (.inr ℝ E F)) ∘L (fderiv ℝ T (x, v x)).comp (.inl ℝ E F)) s := by
      refine ContDiffOn.clm_comp (fun x hx => ?_) cr
      have unit : IsUnit (1 - (fderiv ℝ T (x, v x)).comp (.inr ℝ E F)) :=
        isUnit_one_sub_of_norm_lt_one ((hsmall x hx).trans_lt (by norm_num))
      have h2 : ContDiffAt ℝ n Ring.inverse (1 - (fderiv ℝ T (x, v x)).comp (.inr ℝ E F)) := by
        obtain ⟨w, hw⟩ := unit
        rw [← hw]
        exact contDiffAt_ringInverse ℝ w
      exact h2.comp_contDiffWithinAt x (contDiffWithinAt_const.sub (ca x hx))
    exact res.congr fun x hx =>
      (hasFDerivAt_of_fixed hs hW hT hv hmem hfix hsmall hx).fderiv

lemma fixed_bound (hs : IsOpen s) (hW : IsOpen W) (hT : ContDiffOn ℝ ∞ T W)
    (hv : ContinuousOn v s) (hmem : ∀ x ∈ s, (x, v x) ∈ W) (hfix : ∀ x ∈ s, v x = T (x, v x))
    (hsmall : ∀ x ∈ s, ‖(fderiv ℝ T (x, v x)).comp (.inr ℝ E F)‖ ≤ 1 / 2)
    {M : ℝ} (hM : 2 ≤ M) {K0 : ℕ} {KT : ℕ → ℕ} {z : E} (hz : z ∈ s)
    (h0 : ‖v z‖ ≤ M ^ K0) (hb : Bd KT M T (z, v z)) : Bd (Kimp K0 KT) M v z := by
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have cv := fixed_contDiffOn hs hW hT hv hmem hfix hsmall
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [norm_iteratedFDeriv_zero, Kimp]; exact h0
    rw [← norm_iteratedFDeriv_fderiv, Kimp_succ]
    set S := ∑ j ∈ Finset.range (n + 1), Kimp K0 KT j with hS
    have g : ContDiffOn ℝ ∞ (fderiv ℝ T) W := hT.fderiv_of_isOpen hW (by norm_num)
    have pair : ContDiffOn ℝ ∞ (fun x => (x, v x)) s := contDiffOn_id.prodMk cv
    have D : ContDiffOn ℝ ∞ (fun x => fderiv ℝ T (x, v x)) s := g.comp pair hmem
    have bpair : ∀ j, 1 ≤ j → j ≤ n →
        ‖iteratedFDeriv ℝ j (fun x => (x, v x)) z‖ ≤ M ^ (1 + S) := by
      intro j _ hj
      have e : (fun x => (x, v x))
          = fun x => ContinuousLinearMap.inl ℝ E F x + ContinuousLinearMap.inr ℝ E F (v x) := by
        funext x; simp
      have c1 : ContDiffAt ℝ j (fun x => ContinuousLinearMap.inl ℝ E F x) z :=
        (ContinuousLinearMap.inl ℝ E F).contDiff.contDiffAt
      have c2 : ContDiffAt ℝ j (fun x => ContinuousLinearMap.inr ℝ E F (v x)) z :=
        (ContinuousLinearMap.inr ℝ E F).contDiff.contDiffAt.comp z (contDiffAt_of_on hs hz cv j)
      have ad : iteratedFDeriv ℝ j (fun x => ContinuousLinearMap.inl ℝ E F x
            + ContinuousLinearMap.inr ℝ E F (v x)) z
          = iteratedFDeriv ℝ j (fun x => ContinuousLinearMap.inl ℝ E F x) z
            + iteratedFDeriv ℝ j (fun x => ContinuousLinearMap.inr ℝ E F (v x)) z :=
        iteratedFDeriv_add_apply c1 c2
      rw [e, ad]
      refine (norm_add_le _ _).trans ?_
      have l1 : ‖iteratedFDeriv ℝ j (fun x => ContinuousLinearMap.inl ℝ E F x) z‖ ≤ 1 := by
        have h := (ContinuousLinearMap.inl ℝ E F).norm_iteratedFDeriv_comp_left
          (f := fun x : E => x) (x := z) (N := (j : ℕ∞ω)) (n := j) contDiffAt_id le_rfl
        refine h.trans ?_
        have : ‖iteratedFDeriv ℝ j (fun x : E => x) z‖ ≤ 1 := by
          rcases j with _ | j
          · omega
          rw [← norm_iteratedFDeriv_fderiv]
          have d : fderiv ℝ (fun x : E => x) = fun _ => ContinuousLinearMap.id ℝ E :=
            funext fun x => fderiv_id
          rw [d]
          rcases j with _ | j
          · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
          · rw [iteratedFDeriv_const_of_ne (by omega)]
            simp
        exact (mul_le_mul inl_norm this (norm_nonneg _) zero_le_one).trans (one_mul 1).le
      have l2 : ‖iteratedFDeriv ℝ j (fun x => ContinuousLinearMap.inr ℝ E F (v x)) z‖
          ≤ M ^ S := by
        have h := (ContinuousLinearMap.inr ℝ E F).norm_iteratedFDeriv_comp_left
          (f := v) (x := z) (N := (j : ℕ∞ω)) (n := j) (contDiffAt_of_on hs hz cv j) le_rfl
        refine h.trans ?_
        have b := (ih j (by omega)).trans (pow_le_pow_right₀ hM1
          (Finset.single_le_sum (f := fun i => Kimp K0 KT i) (s := Finset.range (n + 1))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : j < n + 1))))
        exact (mul_le_mul inr_norm b (norm_nonneg _) zero_le_one).trans (one_mul _).le
      refine (add_le_add (l1.trans (one_le_pow₀ hM1 : (1 : ℝ) ≤ M ^ S)) l2).trans ?_
      rw [← two_mul, add_comm 1 S]
      exact two_mul_pow_le hM _
    have bD : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun x => fderiv ℝ T (x, v x)) z‖
        ≤ M ^ (Rimp KT n S - 1) := by
      intro i hi
      have h := norm_iteratedFDerivWithin_comp_le (g := fderiv ℝ T) (f := fun x => (x, v x))
        (s := s) (t := W) (x := z) (N := (i : ℕ∞ω)) (n := i)
        (g.of_le (WithTop.coe_le_coe.2 le_top)) (pair.of_le (WithTop.coe_le_coe.2 le_top)) le_rfl
        hW.uniqueDiffOn hs.uniqueDiffOn hmem hz
        (C := M ^ (∑ j ∈ Finset.range (n + 1), KT (j + 1))) (D := M ^ (1 + S))
        (fun j hj => by
          rw [iFD_eq hW (hmem z hz), norm_iteratedFDeriv_fderiv]
          refine (hb (j + 1)).trans (pow_le_pow_right₀ hM1 ?_)
          exact Finset.single_le_sum (f := fun j => KT (j + 1)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega : j < n + 1)))
        (fun j hj1 hj => by
          rw [iFD_eq hs hz]
          exact (bpair j hj1 (hj.trans hi)).trans (le_self_pow₀ (one_le_pow₀ hM1) (by omega)))
      rw [iFD_eq hs hz] at h
      refine h.trans ?_
      have f1 : (i ! : ℝ) ≤ M ^ n ! :=
        (by exact_mod_cast Nat.factorial_le hi : (i ! : ℝ) ≤ (n ! : ℝ)).trans (nat_le_pow hM _)
      have f2 : (M ^ (1 + S)) ^ i ≤ M ^ (n * (2 + S)) := by
        rw [← pow_mul]
        refine pow_le_pow_right₀ hM1 ?_
        rw [mul_comm]
        exact Nat.mul_le_mul hi (by omega)
      have e : M ^ (Rimp KT n S - 1) = M ^ 1 * M ^ n ! * M ^ (∑ j ∈ Finset.range (n + 1), KT (j + 1))
          * M ^ (n * (2 + S)) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        unfold Rimp
        omega
      rw [e]
      refine mul_le_mul (mul_le_mul (f1.trans ?_) le_rfl (pow_nonneg hM0 _) (by positivity)) f2
        (by positivity) (by positivity)
      rw [pow_one]
      exact le_mul_of_one_le_left (pow_nonneg hM0 _) hM1
    have Rpos : 1 ≤ Rimp KT n S := by unfold Rimp; omega
    have eq := fderiv_fixed hs hW hT hv hmem hfix hsmall
    have comp : ∀ (L : (E × F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F)), ‖L‖ ≤ 1 → ∀ i ≤ n,
        ‖iteratedFDeriv ℝ i (fun x => L (fderiv ℝ T (x, v x))) z‖ ≤ M ^ Rimp KT n S := by
      intro L hL i hi
      have h := L.norm_iteratedFDeriv_comp_left (f := fun x => fderiv ℝ T (x, v x)) (x := z)
        (N := (i : ℕ∞ω)) (n := i) (contDiffAt_of_on hs hz D i) le_rfl
      refine h.trans ((mul_le_mul hL (bD i hi) (norm_nonneg _) zero_le_one).trans ?_)
      rw [one_mul]
      exact pow_le_pow_right₀ hM1 (Nat.sub_le _ _)
    have comp' : ∀ (L : (E × F →L[ℝ] F) →L[ℝ] (E →L[ℝ] F)), ‖L‖ ≤ 1 → ∀ i ≤ n,
        ‖iteratedFDeriv ℝ i (fun x => L (fderiv ℝ T (x, v x))) z‖ ≤ M ^ Rimp KT n S := by
      intro L hL i hi
      have h := L.norm_iteratedFDeriv_comp_left (f := fun x => fderiv ℝ T (x, v x)) (x := z)
        (N := (i : ℕ∞ω)) (n := i) (contDiffAt_of_on hs hz D i) le_rfl
      refine h.trans ((mul_le_mul hL (bD i hi) (norm_nonneg _) zero_le_one).trans ?_)
      rw [one_mul]
      exact pow_le_pow_right₀ hM1 (Nat.sub_le _ _)
    set La : (E × F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ F (E × F) F).flip (.inr ℝ E F) with hLa
    set Lr : (E × F →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ E (E × F) F).flip (.inl ℝ E F) with hLr
    have nLa : ‖La‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
      change ‖A.comp (.inr ℝ E F)‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact (A.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) inr_norm)
    have nLr : ‖Lr‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
      change ‖A.comp (.inl ℝ E F)‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact (A.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) inl_norm)
    exact lin_bound (B := ContinuousLinearMap.compL ℝ E F F)
      (a := fun x => La (fderiv ℝ T (x, v x))) (r := fun x => Lr (fderiv ℝ T (x, v x)))
      (u := fderiv ℝ v) hs hz (ContDiffOn.continuousLinearMap_comp La D)
      (ContDiffOn.continuousLinearMap_comp Lr D) (ContinuousLinearMap.norm_compL_le ℝ E F F)
      (fun x hx => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact hsmall x hx)
      eq hM n (fun i hi => comp' Lr nLr i hi) (fun i hi => comp La nLa i hi)

end nonlin

/-! ### Taylor remainder in one variable, uniformly in the others -/

section taylor

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G] {w : ℝ × E → G} {s : Set E} {β t : ℝ}

/-- one derivative in `b` -/
def db1 (w : ℝ × E → G) (y : ℝ × E) : G := fderiv ℝ w y (1, 0)

/-- the `b`-derivative of order `n` as a function of `(b, z)` -/
def db (n : ℕ) (w : ℝ × E → G) : ℝ × E → G := db1^[n] w

lemma db_succ (n : ℕ) (w : ℝ × E → G) : db (n + 1) w = db1 (db n w) := by
  unfold db; rw [Function.iterate_succ_apply']

lemma db_contDiffOn (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w (Ioo (-β) β ×ˢ s)) (n : ℕ) :
    ContDiffOn ℝ ∞ (db n w) (Ioo (-β) β ×ˢ s) := by
  have O : IsOpen (Ioo (-β) β ×ˢ s) := isOpen_Ioo.prod hs
  induction n with
  | zero => exact hw
  | succ n ih =>
    rw [db_succ]
    exact (ih.fderiv_of_isOpen O (by norm_num)).clm_apply contDiffOn_const

lemma hasDerivAt_db (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w (Ioo (-β) β ×ˢ s)) (n : ℕ)
    {b : ℝ} {z : E} (hb : b ∈ Ioo (-β) β) (hz : z ∈ s) :
    HasDerivAt (fun b => db n w (b, z)) (db (n + 1) w (b, z)) b := by
  have O : IsOpen (Ioo (-β) β ×ˢ s) := isOpen_Ioo.prod hs
  have d : HasFDerivAt (db n w) (fderiv ℝ (db n w) (b, z)) (b, z) :=
    (((db_contDiffOn hs hw n).contDiffAt (O.mem_nhds ⟨hb, hz⟩)).differentiableAt
      (by simp)).hasFDerivAt
  have line : HasDerivAt (fun b : ℝ => (b, z)) ((1 : ℝ), (0 : E)) b :=
    (hasDerivAt_id b).prodMk (hasDerivAt_const b z)
  rw [db_succ]
  exact d.comp_hasDerivAt b line

lemma norm_db_le (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w (Ioo (-β) β ×ˢ s)) (k m : ℕ)
    {y : ℝ × E} (hy : y ∈ Ioo (-β) β ×ˢ s) :
    ‖iteratedFDeriv ℝ m (db k w) y‖ ≤ ‖iteratedFDeriv ℝ (m + k) w y‖ := by
  have O : IsOpen (Ioo (-β) β ×ˢ s) := isOpen_Ioo.prod hs
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih =>
    have c : ContDiffOn ℝ ∞ (fderiv ℝ (db k w)) (Ioo (-β) β ×ˢ s) :=
      (db_contDiffOn hs hw k).fderiv_of_isOpen O (by norm_num)
    set A : (ℝ × E →L[ℝ] G) →L[ℝ] G := ContinuousLinearMap.apply ℝ G ((1 : ℝ), (0 : E))
    have e : db (k + 1) w = fun y => A (fderiv ℝ (db k w) y) := by
      rw [db_succ]; rfl
    have nA : ‖A‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
      rw [one_mul]
      exact (f.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (by simp [Prod.norm_def]))
    rw [e]
    have h := A.norm_iteratedFDeriv_comp_left (f := fderiv ℝ (db k w)) (x := y)
      (N := (m : ℕ∞ω)) (n := m) (contDiffAt_of_on O hy c m) le_rfl
    refine h.trans ((mul_le_of_le_one_left (norm_nonneg _) nA).trans ?_)
    rw [norm_iteratedFDeriv_fderiv, show m + (k + 1) = m + 1 + k by omega]
    exact ih (m + 1)

lemma iteratedDeriv_db (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w (Ioo (-β) β ×ˢ s)) {z : E}
    (hz : z ∈ s) (n : ℕ) : ∀ b ∈ Ioo (-β) β,
    iteratedDeriv n (fun b => w (b, z)) b = db n w (b, z) := by
  induction n with
  | zero => intro b _; rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    intro b hb
    rw [iteratedDeriv_succ]
    have e : iteratedDeriv n (fun b => w (b, z)) =ᶠ[𝓝 b] fun b => db n w (b, z) := by
      filter_upwards [isOpen_Ioo.mem_nhds hb] with x hx using ih x hx
    rw [e.deriv_eq]
    exact (hasDerivAt_db hs hw n hb hz).deriv

/-- the Taylor remainder of order `50` -/
def Rtay (w : ℝ × E → G) (t : ℝ) (z : E) : G :=
  w (t, z) - ∑ n ∈ Finset.range 50, (t ^ n / (n ! : ℝ)) • db n w (0, z)

lemma Rtay_eq (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w (Ioo (-β) β ×ˢ s)) (ht : 0 < t)
    (htβ : t < β) {z : E} (hz : z ∈ s) :
    Rtay w t z = ∫ σ in Ioc 0 t, ((t - σ) ^ 49 / (49 ! : ℝ)) • db 50 w (σ, z) := by
  have sub : uIcc 0 t ⊆ Ioo (-β) β := by
    rw [uIcc_of_le ht.le]
    exact fun x hx => ⟨by linarith [hx.1], hx.2.trans_lt htβ⟩
  have cf : ContDiffOn ℝ ∞ (fun b => w (b, z)) (Ioo (-β) β) :=
    hw.comp (contDiffOn_id.prodMk contDiffOn_const) fun b hb => ⟨hb, hz⟩
  have h := taylor_integral_remainder (f := fun b => w (b, z)) (x := t) (x₀ := 0) (n := 49)
    ((cf.mono sub).of_le (WithTop.coe_le_coe.2 le_top))
  have u : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc ht.ne
  have idw : ∀ n, ∀ b ∈ uIcc 0 t,
      iteratedDerivWithin n (fun b => w (b, z)) (uIcc 0 t) b = db n w (b, z) := by
    intro n b hb
    rw [iteratedDerivWithin_eq_iteratedDeriv u
      (contDiffAt_of_on isOpen_Ioo (sub hb) cf n) hb]
    exact iteratedDeriv_db hs hw hz n b (sub hb)
  rw [intervalIntegral.integral_of_le ht.le] at h
  have e1 : taylorWithinEval (fun b => w (b, z)) 49 (uIcc 0 t) 0 t
      = ∑ n ∈ Finset.range 50, (t ^ n / (n ! : ℝ)) • db n w (0, z) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [idw n 0 left_mem_uIcc, sub_zero]
    congr 1
    ring
  rw [e1] at h
  rw [Rtay, h]
  refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
  have m : σ ∈ uIcc 0 t := by
    rw [uIcc_of_le ht.le]; exact Ioc_subset_Icc_self hσ
  simp only [idw 50 σ m]

/-- exponents of the Taylor remainder -/
def Ktay (K : ℕ → ℕ) (m : ℕ) : ℕ := K (m + 50) + 1

lemma Rtay_bound (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w (Ioo (-β) β ×ˢ s)) (ht : 0 < t)
    (htβ : t < β) {M : ℝ} (hM : 2 ≤ M) {K : ℕ → ℕ}
    (hb : ∀ σ ∈ Ioc 0 t, ∀ z ∈ s, Bd K M w (σ, z)) :
    ContDiffOn ℝ ∞ (Rtay w t) s ∧
      ∀ m, ∀ z ∈ s, ‖iteratedFDeriv ℝ m (Rtay w t) z‖ ≤ t ^ 50 * M ^ K (m + 50) := by
  have hM0 : 0 ≤ M := by linarith
  have O : IsOpen (Ioo (-β) β ×ˢ s) := isOpen_Ioo.prod hs
  have sub : ∀ σ ∈ Ioc 0 t, σ ∈ Ioo (-β) β := fun σ hσ =>
    ⟨by linarith [hσ.1], hσ.2.trans_lt htβ⟩
  set f : E → ℝ → G := fun z σ => if σ ∈ Ioc 0 t then
    ((t - σ) ^ 49 / (49 ! : ℝ)) • db 50 w (σ, z) else 0 with hf
  set C : ℕ → ℝ := fun m => t ^ 49 * M ^ K (m + 50) with hC
  have cd := db_contDiffOn hs hw 50
  have cf : ∀ σ, ContDiffOn ℝ ∞ (fun z => f z σ) s := by
    intro σ
    by_cases h : σ ∈ Ioc 0 t
    · simp only [hf, ite_eq_left h]
      exact (cd.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun z hz => ⟨sub σ h, hz⟩).const_smul _
    · simp only [hf, ite_eq_right h]
      exact contDiffOn_const
  have bd : ∀ m σ, ∀ z ∈ s, ‖iteratedFDeriv ℝ m (fun z => f z σ) z‖ ≤ C m := by
    intro m σ z hz
    by_cases h : σ ∈ Ioc 0 t
    swap
    · simp only [hf, ite_eq_right h]
      rw [show (fun _ : E => (0 : G)) = 0 from rfl, iteratedFDeriv_zero]
      simp only [Pi.zero_apply, norm_zero, hC]
      positivity
    simp only [hf, ite_eq_left h]
    have c1 : ContDiffAt ℝ m (fun z => db 50 w (σ, z)) z :=
      contDiffAt_of_on hs hz (cd.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun z hz => ⟨sub σ h, hz⟩) m
    have sm : iteratedFDeriv ℝ m (fun z => ((t - σ) ^ 49 / (49 ! : ℝ)) • db 50 w (σ, z)) z
        = ((t - σ) ^ 49 / (49 ! : ℝ)) • iteratedFDeriv ℝ m (fun z => db 50 w (σ, z)) z :=
      iteratedFDeriv_const_smul_apply' c1
    rw [sm, norm_smul]
    have s1 : ‖(t - σ) ^ 49 / (49 ! : ℝ)‖ ≤ t ^ 49 := by
      have h0 : 0 ≤ t - σ := by linarith [h.2]
      rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg h0 _) (Nat.cast_nonneg _))]
      refine (div_le_self (pow_nonneg h0 _) ?_).trans (pow_le_pow_left₀ h0 (by linarith [h.1]) _)
      exact_mod_cast Nat.factorial_pos 49
    refine mul_le_mul s1 ?_ (norm_nonneg _) (pow_nonneg ht.le _)
    -- derivatives in `z` of `db 50 w (σ, ·)`
    have W : ContDiffOn ℝ ∞ (fun y : ℝ × E => db 50 w ((σ, 0) + y))
        ((fun y : ℝ × E => (σ, 0) + y) ⁻¹' (Ioo (-β) β ×ˢ s)) :=
      cd.comp (contDiffOn_const.add contDiffOn_id) fun y hy => hy
    have e : (fun z => db 50 w (σ, z))
        = (fun y => db 50 w ((σ, 0) + y)) ∘ ContinuousLinearMap.inr ℝ ℝ E := by
      funext x; simp
    have O' : IsOpen ((fun y : ℝ × E => (σ, 0) + y) ⁻¹' (Ioo (-β) β ×ˢ s)) :=
      O.preimage (by fun_prop)
    have pre : IsOpen (ContinuousLinearMap.inr ℝ ℝ E ⁻¹'
        ((fun y : ℝ × E => (σ, 0) + y) ⁻¹' (Ioo (-β) β ×ˢ s))) :=
      O'.preimage (ContinuousLinearMap.inr ℝ ℝ E).continuous
    have mz : ContinuousLinearMap.inr ℝ ℝ E z
        ∈ (fun y : ℝ × E => (σ, 0) + y) ⁻¹' (Ioo (-β) β ×ˢ s) := by
      simp only [mem_preimage, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add,
        mem_prod]
      exact ⟨sub σ h, hz⟩
    have cr := (ContinuousLinearMap.inr ℝ ℝ E).iteratedFDerivWithin_comp_right W O'.uniqueDiffOn
      pre.uniqueDiffOn mz (i := m) (WithTop.coe_le_coe.2 le_top)
    rw [iFD_eq pre mz, iFD_eq O' mz] at cr
    rw [e, cr]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have p1 : ∏ _i : Fin m, ‖ContinuousLinearMap.inr ℝ ℝ E‖ ≤ 1 := by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) inr_norm
    refine (mul_le_of_le_one_right (norm_nonneg _) p1).trans ?_
    rw [iteratedFDeriv_comp_add_left]
    have pt : ((σ, 0) : ℝ × E) + ContinuousLinearMap.inr ℝ ℝ E z = (σ, z) := by simp
    rw [pt]
    -- and derivatives of `db 50 w` from those of `w`
    have h2 := norm_db_le hs hw 50 m (y := (σ, z)) ⟨sub σ h, hz⟩
    exact h2.trans (hb σ h z hz (m + 50))
  have mes : ∀ m, ∀ z ∈ s, AEStronglyMeasurable
      (fun σ => iteratedFDeriv ℝ m (fun z => f z σ) z) (volume.restrict (Ioc 0 t)) := by
    intro m z hz
    have e : (fun σ => iteratedFDeriv ℝ m (fun z => f z σ) z) =ᵐ[volume.restrict (Ioc 0 t)]
        fun σ => ((t - σ) ^ 49 / (49 ! : ℝ)) •
          (iteratedFDeriv ℝ m (db 50 w) (σ, z)).compContinuousLinearMap
            fun _ => ContinuousLinearMap.inr ℝ ℝ E := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      simp only [hf, ite_eq_left hσ]
      have c1 : ContDiffAt ℝ m (fun z => db 50 w (σ, z)) z :=
        contDiffAt_of_on hs hz (cd.comp (contDiffOn_const.prodMk contDiffOn_id)
          fun z hz => ⟨sub σ hσ, hz⟩) m
      have sm : iteratedFDeriv ℝ m (fun z => ((t - σ) ^ 49 / (49 ! : ℝ)) • db 50 w (σ, z)) z
          = ((t - σ) ^ 49 / (49 ! : ℝ)) • iteratedFDeriv ℝ m (fun z => db 50 w (σ, z)) z :=
        iteratedFDeriv_const_smul_apply' c1
      rw [sm]
      congr 1
      have W : ContDiffOn ℝ ∞ (fun y : ℝ × E => db 50 w ((σ, 0) + y))
          ((fun y : ℝ × E => (σ, 0) + y) ⁻¹' (Ioo (-β) β ×ˢ s)) :=
        cd.comp (contDiffOn_const.add contDiffOn_id) fun y hy => hy
      have e : (fun z => db 50 w (σ, z))
          = (fun y => db 50 w ((σ, 0) + y)) ∘ ContinuousLinearMap.inr ℝ ℝ E := by
        funext x; simp
      have O' : IsOpen ((fun y : ℝ × E => (σ, 0) + y) ⁻¹' (Ioo (-β) β ×ˢ s)) :=
        O.preimage (by fun_prop)
      have pre : IsOpen (ContinuousLinearMap.inr ℝ ℝ E ⁻¹'
          ((fun y : ℝ × E => (σ, 0) + y) ⁻¹' (Ioo (-β) β ×ˢ s))) :=
        O'.preimage (ContinuousLinearMap.inr ℝ ℝ E).continuous
      have mz : ContinuousLinearMap.inr ℝ ℝ E z
          ∈ (fun y : ℝ × E => (σ, 0) + y) ⁻¹' (Ioo (-β) β ×ˢ s) := by
        simp only [mem_preimage, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero,
          zero_add, mem_prod]
        exact ⟨sub σ hσ, hz⟩
      have cr := (ContinuousLinearMap.inr ℝ ℝ E).iteratedFDerivWithin_comp_right W
        O'.uniqueDiffOn pre.uniqueDiffOn mz (i := m) (WithTop.coe_le_coe.2 le_top)
      rw [iFD_eq pre mz, iFD_eq O' mz] at cr
      rw [e, cr, iteratedFDeriv_comp_add_left]
      congr 2
      simp
    refine AEStronglyMeasurable.congr ?_ e.symm
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    have c0 : Continuous fun σ : ℝ => (t - σ) ^ 49 / (49 ! : ℝ) :=
      ((continuous_const.sub continuous_id).pow 49).div_const _
    refine ContinuousOn.smul c0.continuousOn ?_
    have c1 : ContinuousOn (fun σ => iteratedFDeriv ℝ m (db 50 w) (σ, z)) (Ioc 0 t) := by
      have h1 : ContinuousOn (iteratedFDeriv ℝ m (db 50 w)) (Ioo (-β) β ×ˢ s) :=
        ((cd.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top)
          O.uniqueDiffOn).congr fun y hy => (iFD_eq O hy _ m).symm)
      exact h1.comp (by fun_prop) fun σ hσ => ⟨sub σ hσ, hz⟩
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      fun _ : Fin m => ContinuousLinearMap.inr ℝ ℝ E).continuous.comp_continuousOn c1
  have fin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have I := integral_contDiffOn (μ := volume.restrict (Ioc (0 : ℝ) t)) hs (f := f)
    (b := fun m _ => C m) (fun _ => integrable_const _) cf mes (fun i a x hx => bd i a x hx)
  have eq : ∀ z ∈ s, Rtay w t z = ∫ σ, f z σ ∂(volume.restrict (Ioc 0 t)) := by
    intro z hz
    rw [Rtay_eq hs hw ht htβ hz]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
    simp only [hf, ite_eq_left hσ]
  refine ⟨I.1.congr eq, fun m z hz => ?_⟩
  have ev : Rtay w t =ᶠ[𝓝 z] fun z => ∫ σ, f z σ ∂(volume.restrict (Ioc 0 t)) := by
    filter_upwards [hs.mem_nhds hz] with y hy using eq y hy
  rw [(ev.iteratedFDeriv ℝ m).eq_of_nhds]
  refine (I.2 m z hz).trans_eq ?_
  rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal ht.le, hC]
  ring

end taylor

end SGF.Bnd
