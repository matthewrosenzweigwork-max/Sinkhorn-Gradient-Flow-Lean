module
public import Mathlib
public import SinkhornGradientFlow.Independent.ExpansionBound
public import SinkhornGradientFlow.Flow.Realize

/-!
# The bounds on the remainder, its derivatives in the label and its `W₂` modulus
-/

@[expose] public section
open Set Metric Filter Topology MeasureTheory TauCeti
open scoped ContDiff Nat RealInnerProductSpace ENNReal
noncomputable section
set_option maxSynthPendingDepth 3
namespace SGF.Ident
open SGF.Pot SGF.Bnd SGF.Fml SGF.Mom SGF.Partial

attribute [local irreducible] N0 N1 Kw KGam Ks0 Kc0 mc0

variable {ι : Type} [Fintype ι] {a C₁ : ℝ} (T : Target ι a C₁) {t L : ℝ} (ε : Coeff)

/-- the `j`-th derivative of the remainder, as a function of the label -/
def Gj {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {j : ℕ}
    (v : Fin j → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (Y : Lp (EuclideanSpace ℝ ι) ⊤ P) : ℝ :=
  iteratedFDeriv ℝ j (remainderJ (EnU ι) ε (lawOfBdd Y) T.p) x v

lemma Gj_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (d : Data P (EuclideanSpace ℝ ι)) (ht : 0 < t) (hε : ε.1 = t⁻¹)
    (hs : Small a C₁ d.L t) {j : ℕ} (v : Fin j → EuclideanSpace ℝ ι)
    {x : EuclideanSpace ℝ ι} (hx : ‖x‖ < d.L + 1) {Y : Lp (EuclideanSpace ℝ ι) ⊤ P}
    (hY : Y ∈ ball d.X 1) : Gj T ε v x Y = Dx j v (Rem T d t) (Y, x) := by
  have xm : x ∈ ball (0 : EuclideanSpace ℝ ι) (d.L + 1) := mem_ball_zero_iff.2 hx
  have ev : remainderJ (EnU ι) ε (lawOfBdd Y) T.p =ᶠ[𝓝 x] fun x' => Rem T d t (Y, x') := by
    filter_upwards [isOpen_ball.mem_nhds xm] with x' hx'
    exact remainder_eq ε ht hε hs hY (mem_ball_zero_iff.1 hx')
  unfold Gj
  rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]
  exact Dx_eq isOpen_ball isOpen_ball (Rem_smooth ht hs) j v hY x xm

lemma smooth_Dx {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (d : Data P (EuclideanSpace ℝ ι))
    {R : Lp (EuclideanSpace ℝ ι) ⊤ P × EuclideanSpace ℝ ι → ℝ} (hR : ContDiffOn ℝ ∞ R (dom2 d))
    (j : ℕ) (v : Fin j → EuclideanSpace ℝ ι) : ContDiffOn ℝ ∞ (Dx j v R) (dom2 d) :=
  Dx_smooth (A := Lp (EuclideanSpace ℝ ι) ⊤ P) (E := EuclideanSpace ℝ ι) (S := dom2 d) (R := R)
    isOpen_dom2 hR j v

lemma bound_Dx {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (d : Data P (EuclideanSpace ℝ ι))
    {R : Lp (EuclideanSpace ℝ ι) ⊤ P × EuclideanSpace ℝ ι → ℝ} (hR : ContDiffOn ℝ ∞ R (dom2 d))
    (j : ℕ) (v : Fin j → EuclideanSpace ℝ ι)
    {z : Lp (EuclideanSpace ℝ ι) ⊤ P × EuclideanSpace ℝ ι} (hz : z ∈ dom2 d) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (Dx j v R) z‖ ≤ ‖iteratedFDeriv ℝ (k + j) R z‖ * ∏ i, ‖v i‖ :=
  Dx_bound (A := Lp (EuclideanSpace ℝ ι) ⊤ P) (E := EuclideanSpace ℝ ι) (S := dom2 d) (R := R)
    isOpen_dom2 hR j v hz k

/-- the exponent that majorizes all those used for `j` derivatives -/
def Ej (a C₁ : ℝ) (j : ℕ) : ℕ :=
  (∑ k ∈ Finset.range 3, (Kw Ks0 5 (k + j + 50) + Kw (Kc0 a C₁) (mc0 a C₁) (k + j + 50)))
    + (KGam Ks0 5 (j + 50) + KGam (Kc0 a C₁) (mc0 a C₁) (j + 50))

def Cj (a C₁ : ℝ) (j : ℕ) : ℝ := 2 * 6 ^ Ej a C₁ j + Ej a C₁ j

lemma two_pow_le (hL : 1 ≤ L) {j A B : ℕ} (hA : A ≤ Ej a C₁ j) (hB : B ≤ Ej a C₁ j) :
    (3 * (L + 3)) ^ A + (3 * (L + 3)) ^ B ≤ Cj a C₁ j * (1 + L) ^ Cj a C₁ j := by
  set E := Ej a C₁ j with hE
  have M1 : 1 ≤ 3 * (L + 3) := by linarith
  have h6 : 3 * (L + 3) ≤ 6 * (1 + L) := by linarith
  have one : ∀ A ≤ E, (3 * (L + 3)) ^ A ≤ 6 ^ E * (1 + L) ^ E := fun A hA => by
    rw [← mul_pow]
    exact (pow_le_pow_right₀ M1 hA).trans (pow_le_pow_left₀ (by linarith) h6 _)
  have C0 : (0 : ℝ) ≤ 6 ^ E := by positivity
  have le1 : (2 : ℝ) * 6 ^ E ≤ Cj a C₁ j := by
    unfold Cj; rw [← hE]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have le2 : (E : ℝ) ≤ Cj a C₁ j := by
    unfold Cj; rw [← hE]; exact le_add_of_nonneg_left (by positivity)
  have pw : (1 + L) ^ E ≤ (1 + L) ^ Cj a C₁ j := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) le2
  calc (3 * (L + 3)) ^ A + (3 * (L + 3)) ^ B
      ≤ 6 ^ E * (1 + L) ^ E + 6 ^ E * (1 + L) ^ E := add_le_add (one A hA) (one B hB)
    _ = (2 * 6 ^ E) * (1 + L) ^ E := by ring
    _ ≤ Cj a C₁ j * (1 + L) ^ Cj a C₁ j :=
      mul_le_mul le1 pw (pow_nonneg (by linarith) _)
        (le_trans (by positivity) le1)

lemma Ej_w {j k : ℕ} (hk : k ≤ 2) :
    Kw Ks0 5 (k + j + 50) ≤ Ej a C₁ j ∧ Kw (Kc0 a C₁) (mc0 a C₁) (k + j + 50) ≤ Ej a C₁ j := by
  have h := Finset.single_le_sum
    (f := fun k => Kw Ks0 5 (k + j + 50) + Kw (Kc0 a C₁) (mc0 a C₁) (k + j + 50))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : k < 3))
  unfold Ej
  constructor <;> omega

lemma Ej_G (j : ℕ) :
    KGam Ks0 5 (j + 50) ≤ Ej a C₁ j ∧ KGam (Kc0 a C₁) (mc0 a C₁) (j + 50) ≤ Ej a C₁ j := by
  unfold Ej
  constructor <;> omega

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {j : ℕ} (v : Fin j → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι}
  {X : Lp (EuclideanSpace ℝ ι) ⊤ P}

lemma Gj_contDiffAt (ht : 0 < t) (hε : ε.1 = t⁻¹) (hL : 1 ≤ L) (hs : Small a C₁ L t)
    (hX : ‖X‖ ≤ L) (hx : ‖x‖ ≤ L) : ContDiffAt ℝ 2 (Gj (P := P) T ε v x) X := by
  set d : Data P (EuclideanSpace ℝ ι) := ⟨L, hL, X, hX⟩ with hd
  have hx' : ‖x‖ < d.L + 1 := lt_of_le_of_lt hx (lt_add_one L)
  have Xm : X ∈ ball d.X 1 := mem_ball_self one_pos
  have ev : Gj (P := P) T ε v x =ᶠ[𝓝 X] fun Y => Dx j v (Rem T d t) (Y, x) := by
    filter_upwards [isOpen_ball.mem_nhds Xm] with Y hY
    exact Gj_eq T ε d ht hε hs v hx' hY
  refine ContDiffAt.congr_of_eventuallyEq ?_ ev
  have z : (X, x) ∈ dom2 d := ⟨Xm, mem_ball_zero_iff.2 hx'⟩
  have c := (smooth_Dx d (Rem_smooth (T := T) (d := d) ht hs) j v).contDiffAt
    (isOpen_dom2.mem_nhds z)
  exact (c.comp X (contDiffAt_id.prodMk contDiffAt_const)).of_le
    (WithTop.coe_le_coe.2 le_top)

lemma Gj_bound (ht : 0 < t) (hε : ε.1 = t⁻¹) (hL : 1 ≤ L) (hs : Small a C₁ L t)
    (hX : ‖X‖ ≤ L) (hx : ‖x‖ ≤ L) {k : ℕ} (hk : k ≤ 2)
    (h : Fin k → Lp (EuclideanSpace ℝ ι) ⊤ P) :
    |iteratedFDeriv ℝ k (Gj (P := P) T ε v x) X h|
      ≤ Cj a C₁ j * t ^ 49 * (1 + L) ^ Cj a C₁ j * (∏ i, ‖h i‖) * ∏ i, ‖v i‖ := by
  set d : Data P (EuclideanSpace ℝ ι) := ⟨L, hL, X, hX⟩ with hd
  have hx' : ‖x‖ < d.L + 1 := lt_of_le_of_lt hx (lt_add_one L)
  have Xm : X ∈ ball d.X 1 := mem_ball_self one_pos
  have ev : Gj (P := P) T ε v x =ᶠ[𝓝 X] fun Y => Dx j v (Rem T d t) (Y, x) := by
    filter_upwards [isOpen_ball.mem_nhds Xm] with Y hY
    exact Gj_eq T ε d ht hε hs v hx' hY
  have z : (X, x) ∈ dom2 d := ⟨Xm, mem_ball_zero_iff.2 hx'⟩
  have cR := Rem_smooth (T := T) (d := d) ht hs
  have cD := smooth_Dx d cR j v
  have nD : ‖iteratedFDeriv ℝ k (Gj (P := P) T ε v x) X‖
      ≤ ‖iteratedFDeriv ℝ k (Dx j v (Rem T d t)) (X, x)‖ := by
    rw [(ev.iteratedFDeriv ℝ k).eq_of_nhds]
    have e : (fun Y => Dx j v (Rem T d t) (Y, x)) = fun Y => Dx j v (Rem T d t)
        (ContinuousLinearMap.inl ℝ (Lp (EuclideanSpace ℝ ι) ⊤ P) (EuclideanSpace ℝ ι) Y
          + (0, x)) := by
      funext Y; congr 1; simp
    have q : ContinuousLinearMap.inl ℝ (Lp (EuclideanSpace ℝ ι) ⊤ P) (EuclideanSpace ℝ ι) X
        + (0, x) = (X, x) := by simp
    rw [e]
    have h := norm_iFD_affine
      (ContinuousLinearMap.inl ℝ (Lp (EuclideanSpace ℝ ι) ⊤ P) (EuclideanSpace ℝ ι))
      (ContinuousLinearMap.norm_inl_le_one _ _ _) (0, x) (f := Dx j v (Rem T d t))
      (s := dom2 d) isOpen_dom2 cD (a := X) (by rw [q]; exact z) k
    rwa [q] at h
  have nR := (bound_Dx d cR j v z k).trans
    (mul_le_mul_of_nonneg_right (Rem_bound ht hs (k + j) z)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have E := Ej_w (a := a) (C₁ := C₁) (j := j) hk
  have P2 := two_pow_le (a := a) (C₁ := C₁) hL E.1 E.2
  have Md : d.M = 3 * (L + 3) := rfl
  rw [Md] at nR
  have t49 : 0 ≤ t ^ 49 := pow_nonneg ht.le _
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have main := (nD.trans nR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left P2 t49) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  refine (mul_le_mul_of_nonneg_right main
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans_eq ?_
  ring

lemma Gj_lip (ht : 0 < t) (hε : ε.1 = t⁻¹) (hL : 1 ≤ L) (hs : Small a C₁ L t)
    {X' : Lp (EuclideanSpace ℝ ι) ⊤ P} (hX : ‖X‖ ≤ L) (hX' : ‖X'‖ ≤ L) (hx : ‖x‖ ≤ L) :
    |Gj (P := P) T ε v x X - Gj (P := P) T ε v x X'|
      ≤ Cj a C₁ j * t ^ 49 * (1 + L) ^ Cj a C₁ j * dist (lawOfBdd X) (lawOfBdd X')
        * ∏ i, ‖v i‖ := by
  obtain ⟨γ, hγ, Z, Z', hπ, e1, e2, -, -, hn⟩ :=
    exists_isCoupling_norm_eq_dist (lawOfBdd X) (lawOfBdd X')
  have law : ∀ W : Lp (EuclideanSpace ℝ ι) ⊤ P, ‖W‖ ≤ L →
      ∀ᵐ y ∂(lawOfBdd W).meas, ‖y‖ ≤ L := by
    intro W hW
    rw [lawOfBdd_meas, ae_map_iff (Lp.aestronglyMeasurable W).aemeasurable
      (measurableSet_le measurable_norm measurable_const)]
    filter_upwards [ae_le_norm W] with w hw
    exact hw.trans hW
  have b1 : ∀ᵐ z ∂γ, ‖z.1‖ ≤ L := hπ.measurePreserving_fst.quasiMeasurePreserving.ae (law X hX)
  have b2 : ∀ᵐ z ∂γ, ‖z.2‖ ≤ L :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae (law X' hX')
  have m1 : MemLp (Prod.fst : _ × _ → EuclideanSpace ℝ ι) ⊤ γ :=
    memLp_top_of_bound measurable_fst.aestronglyMeasurable L b1
  have m2 : MemLp (Prod.snd : _ × _ → EuclideanSpace ℝ ι) ⊤ γ :=
    memLp_top_of_bound measurable_snd.aestronglyMeasurable L b2
  set Y0 := m1.toLp _ with hY0
  set Y1 := m2.toLp _ with hY1
  have L0 : 0 ≤ L := zero_le_one.trans hL
  have n0 : ‖Y0‖ ≤ L := by
    refine norm_le_of_ae L0 ?_
    filter_upwards [m1.coeFn_toLp, b1] with z h1 h2
    rw [h1]; exact h2
  have n1 : ‖Y1‖ ≤ L := by
    refine norm_le_of_ae L0 ?_
    filter_upwards [m2.coeFn_toLp, b2] with z h1 h2
    rw [h1]; exact h2
  have l0 : lawOfBdd Y0 = lawOfBdd X := PTwo.ext_meas <| by
    rw [lawOfBdd_meas, Measure.map_congr m1.coeFn_toLp]
    exact hπ.measurePreserving_fst.map_eq
  have l1 : lawOfBdd Y1 = lawOfBdd X' := PTwo.ext_meas <| by
    rw [lawOfBdd_meas, Measure.map_congr m2.coeFn_toLp]
    exact hπ.measurePreserving_snd.map_eq
  have G0 : Gj (P := P) T ε v x X = Gj (P := γ) T ε v x Y0 := by
    unfold Gj; rw [l0]
  have G1 : Gj (P := P) T ε v x X' = Gj (P := γ) T ε v x Y1 := by
    unfold Gj; rw [l1]
  have dn : ‖incl γ (EuclideanSpace ℝ ι) (Y1 - Y0)‖ = dist (lawOfBdd X) (lawOfBdd X') := by
    have e : incl γ (EuclideanSpace ℝ ι) (Y1 - Y0) = Z' - Z := by
      refine Lp.ext ?_
      filter_upwards [coe_incl (P := γ) (Y1 - Y0), Lp.coeFn_sub Y1 Y0, Lp.coeFn_sub Z' Z,
        m1.coeFn_toLp, m2.coeFn_toLp, e1, e2] with z h1 h2 h3 h4 h5 h6 h7
      rw [h1, h2, h3, Pi.sub_apply, Pi.sub_apply, hY0, hY1, h4, h5, h6, h7]
    rw [e, norm_sub_rev, hn]
  set Ys : ℝ → Lp (EuclideanSpace ℝ ι) ⊤ γ := fun s => Y0 + s • (Y1 - Y0) with hYs
  have ns : ∀ s ∈ Icc (0 : ℝ) 1, ‖Ys s‖ ≤ L := fun s hs' => by
    have h := (convex_closedBall (0 : Lp (EuclideanSpace ℝ ι) ⊤ γ) L).add_smul_sub_mem
      (mem_closedBall_zero_iff.2 n0) (mem_closedBall_zero_iff.2 n1) hs'
    exact mem_closedBall_zero_iff.1 h
  have hx' : ‖x‖ < L + 1 := lt_of_le_of_lt hx (lt_add_one L)
  set C := t ^ 49 * ((3 * (L + 3)) ^ KGam Ks0 5 (j + 50)
      + (3 * (L + 3)) ^ KGam (Kc0 a C₁) (mc0 a C₁) (j + 50))
    * dist (lawOfBdd X) (lawOfBdd X') * ∏ i, ‖v i‖ with hC
  have der : ∀ s ∈ Icc (0 : ℝ) 1, ∃ D : ℝ,
      HasDerivAt (fun s => Gj (P := γ) T ε v x (Ys s)) D s ∧ |D| ≤ C := by
    intro s hs'
    set d : Data γ (EuclideanSpace ℝ ι) := ⟨L, hL, Ys s, ns s hs'⟩ with hd
    have Ym : Ys s ∈ ball d.X 1 := mem_ball_self one_pos
    have z : (Ys s, x) ∈ dom2 d := ⟨Ym, mem_ball_zero_iff.2 hx'⟩
    have cY : Continuous Ys := by rw [hYs]; fun_prop
    have ev : (fun s => Gj (P := γ) T ε v x (Ys s))
        =ᶠ[𝓝 s] fun s => Dx j v (Rem T d t) (Ys s, x) := by
      filter_upwards [cY.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds Ym)] with r hr
      exact Gj_eq T ε d ht hε hs v hx' hr
    have cD := smooth_Dx d (Rem_smooth (T := T) (d := d) ht hs) j v
    have dD : DifferentiableAt ℝ (Dx j v (Rem T d t)) (Ys s, x) :=
      (cD.contDiffAt (isOpen_dom2.mem_nhds z)).differentiableAt (by simp)
    have dY : HasDerivAt (fun s => (Ys s, x))
        (Y1 - Y0, (0 : EuclideanSpace ℝ ι)) s := by
      have h := ((hasDerivAt_id s).smul_const (Y1 - Y0)).const_add Y0
      rw [one_smul] at h
      exact h.prodMk (hasDerivAt_const s x)
    refine ⟨_, (dD.hasFDerivAt.comp_hasDerivAt s dY).congr_of_eventuallyEq ev, ?_⟩
    have h := dY_Dx (T := T) (d := d) ht hs v (Y1 - Y0) z
    rw [dn] at h
    exact h
  choose! D hD using der
  have mv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
    (f := fun s => Gj (P := γ) T ε v x (Ys s)) (f' := D)
    (fun s hs' => (hD s hs').1.hasDerivWithinAt)
    (fun s hs' => by rw [Real.norm_eq_abs]; exact (hD s hs').2)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have y0 : Ys 0 = Y0 := by rw [hYs]; simp
  have y1 : Ys 1 = Y1 := by rw [hYs]; simp
  rw [y0, y1, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at mv
  rw [G0, G1, abs_sub_comm]
  refine mv.trans ?_
  rw [hC]
  have E := Ej_G (a := a) (C₁ := C₁) j
  have P2 := two_pow_le (a := a) (C₁ := C₁) hL E.1 E.2
  have t49 : 0 ≤ t ^ 49 := pow_nonneg ht.le _
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left P2 t49).trans_eq ?_
  ring

end

end SGF.Ident
