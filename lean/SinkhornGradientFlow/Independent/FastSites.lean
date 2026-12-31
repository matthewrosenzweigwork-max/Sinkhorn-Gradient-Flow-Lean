module

public import SinkhornGradientFlow.DefsB.Rest4

/-! # Lemma `ng:lem:fast` (line 16777): the space of odd tuples, `Σ(Z)`, the projection `P` and `F₀`

A tuple is stored as `U_i = √a_i Z_i`, so that the Euclidean norm is `|Z|_a`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Finset SGF
open scoped NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Fast

variable {J e : ℕ} [NeZero J] (S : SiteArray J e)

/-- all tuples, with the weighted norm in the variable `U_i = √a_i Z_i` -/
abbrev Tup : Type := PiLp 2 fun _ : Fin S.n => Blk J e

/-- the tuples with `Z_{opp i} = -Z_i` -/
def oddSub : Submodule ℝ (Tup S) where
  carrier := {U | ∀ i, U (S.opp i) = -U i}
  add_mem' {a b} ha hb i := by
    rw [PiLp.add_apply, PiLp.add_apply, ha i, hb i, neg_add]
  zero_mem' i := by
    rw [PiLp.zero_apply, PiLp.zero_apply, neg_zero]
  smul_mem' c U h i := by
    rw [PiLp.smul_apply, PiLp.smul_apply, h i, smul_neg]

abbrev Odd : Type := oddSub S

variable {S}

lemma odd_apply (U : Odd S) (i : Fin S.n) : (U : Tup S) (S.opp i) = -(U : Tup S) i := U.2 i

/-- the component `U_i` -/
def comp (i : Fin S.n) : Odd S →L[ℝ] Blk J e :=
  (PiLp.proj 2 (fun _ : Fin S.n => Blk J e) i).comp (oddSub S).subtypeL

lemma comp_apply (i : Fin S.n) (U : Odd S) : comp i U = (U : Tup S) i := rfl

lemma norm_sq_eq (U : Odd S) : ‖U‖ ^ 2 = ∑ i, ‖comp i U‖ ^ 2 := by
  have := PiLp.norm_sq_eq_of_L2 (fun _ : Fin S.n => Blk J e) (U : Tup S)
  exact this

lemma norm_comp_le (i : Fin S.n) (U : Odd S) : ‖comp i U‖ ≤ ‖U‖ := by
  have h : ‖comp i U‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [norm_sq_eq]
    exact single_le_sum (f := fun i => ‖comp i U‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma inner_eq (U W : Odd S) : ⟪U, W⟫ = ∑ i, ⟪comp i U, comp i W⟫ := by
  have := PiLp.inner_apply (𝕜 := ℝ) (U : Tup S) (W : Tup S)
  exact this

lemma ext_comp {U W : Odd S} (h : ∀ i, comp i U = comp i W) : U = W :=
  Subtype.ext (PiLp.ext h)

lemma comp_opp (U : Odd S) (i : Fin S.n) : comp (S.opp i) U = -comp i U := odd_apply U i

/-! ### the cross second moments -/

/-- `Σ_i U_i ⟪U'_i, ·⟫` with `U' = U`, `U = W`: `Cr U W v = Σ_i ⟪U_i, v⟫ W_i` -/
def Cr (U W : Odd S) : Blk J e →L[ℝ] Blk J e := ∑ i, (innerSL ℝ (comp i U)).smulRight (comp i W)

lemma Cr_apply (U W : Odd S) (v : Blk J e) : Cr U W v = ∑ i, ⟪comp i U, v⟫ • comp i W := by
  simp [Cr, sum_apply, ContinuousLinearMap.smulRight_apply]

lemma norm_Cr_le (U W : Odd S) : ‖Cr U W‖ ≤ ‖U‖ * ‖W‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [Cr_apply]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i, ‖⟪comp i U, v⟫ • comp i W‖ ≤ (‖comp i U‖ * ‖comp i W‖) * ‖v‖ := fun i => by
    rw [norm_smul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  rw [← norm_sq_eq, ← norm_sq_eq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma Cr_add_left (U U' W : Odd S) : Cr (U + U') W = Cr U W + Cr U' W := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [add_apply, Cr_apply, map_add, inner_add_left, add_smul, sum_add_distrib]

lemma Cr_add_right (U W W' : Odd S) : Cr U (W + W') = Cr U W + Cr U W' := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [add_apply, Cr_apply, map_add, smul_add, sum_add_distrib]

lemma Cr_smul_left (c : ℝ) (U W : Odd S) : Cr (c • U) W = c • Cr U W := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [smul_apply, Cr_apply, map_smul, real_inner_smul_left, smul_sum, smul_smul]

lemma Cr_smul_right (c : ℝ) (U W : Odd S) : Cr U (c • W) = c • Cr U W := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [smul_apply, Cr_apply, map_smul, smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

lemma Cr_sub_left (U U' W : Odd S) : Cr (U - U') W = Cr U W - Cr U' W := by
  have h := Cr_add_left (U - U') U' W
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

lemma Cr_sub_right (U W W' : Odd S) : Cr U (W - W') = Cr U W - Cr U W' := by
  have h := Cr_add_right U (W - W') W'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- a linear map applied to every entry -/
def mapAll (A : Blk J e →L[ℝ] Blk J e) (U : Odd S) : Odd S :=
  ⟨WithLp.toLp 2 fun i => A (comp i U), fun i => by
    change A (comp (S.opp i) U) = -A (comp i U)
    rw [comp_opp, map_neg]⟩

lemma comp_mapAll (A : Blk J e →L[ℝ] Blk J e) (U : Odd S) (i : Fin S.n) : comp i (mapAll A U) = A (comp i U) := rfl

lemma norm_mapAll_le (A : Blk J e →L[ℝ] Blk J e) (U : Odd S) : ‖mapAll A U‖ ≤ ‖A‖ * ‖U‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, norm_sq_eq, norm_sq_eq U, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

lemma mapAll_add_left (A B : Blk J e →L[ℝ] Blk J e) (U : Odd S) : mapAll (A + B) U = mapAll A U + mapAll B U :=
  ext_comp fun i => by simp only [map_add, comp_mapAll, add_apply]

lemma mapAll_sub_left (A B : Blk J e →L[ℝ] Blk J e) (U : Odd S) : mapAll (A - B) U = mapAll A U - mapAll B U :=
  ext_comp fun i => by simp only [map_sub, comp_mapAll, sub_apply]

lemma mapAll_add_right (A : Blk J e →L[ℝ] Blk J e) (U W : Odd S) : mapAll A (U + W) = mapAll A U + mapAll A W :=
  ext_comp fun i => by simp only [map_add, comp_mapAll]

lemma mapAll_sub_right (A : Blk J e →L[ℝ] Blk J e) (U W : Odd S) : mapAll A (U - W) = mapAll A U - mapAll A W :=
  ext_comp fun i => by simp only [map_sub, comp_mapAll]

lemma mapAll_smul_left (c : ℝ) (A : Blk J e →L[ℝ] Blk J e) (U : Odd S) : mapAll (c • A) U = c • mapAll A U :=
  ext_comp fun i => by simp only [map_smul, comp_mapAll, smul_apply]

lemma mapAll_smul_right (c : ℝ) (A : Blk J e →L[ℝ] Blk J e) (U : Odd S) : mapAll A (c • U) = c • mapAll A U :=
  ext_comp fun i => by simp only [map_smul, comp_mapAll]

/-! ### the sites -/

variable {v : ZMod J → E (J - 1)} {η : ℝ} (hS : S.IsCode v η)
include hS

lemma sqrt_opp (i : Fin S.n) : √(S.a (S.opp i)) = √(S.a i) := by rw [(hS.opposite i).2.2.1]

/-- the sites as an odd tuple -/
def site : Odd S :=
  ⟨WithLp.toLp 2 fun i => √(S.a i) • S.x i, fun i => by
    change √(S.a (S.opp i)) • S.x (S.opp i) = -(√(S.a i) • S.x i)
    rw [sqrt_opp hS, (hS.opposite i).2.1, smul_neg]⟩

lemma comp_site (i : Fin S.n) : comp i (site hS) = √(S.a i) • S.x i := rfl

/-- **`Σ(x) = I`** -/
lemma Cr_site : Cr (site hS) (site hS) = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine ext_inner_right ℝ fun w => ?_
  have h := hS.covariance v w
  rw [Cr_apply, sum_inner]
  simp only [comp_site, real_inner_smul_left, ContinuousLinearMap.id_apply]
  rw [← h]
  refine sum_congr rfl fun i _ => ?_
  have s := Real.mul_self_sqrt (hS.pos i).le
  rw [show √(S.a i) * ⟪S.x i, v⟫ * (√(S.a i) * ⟪S.x i, w⟫)
      = (√(S.a i) * √(S.a i)) * ⟪S.x i, v⟫ * ⟪S.x i, w⟫ by ring, s]

/-- `A_W = (DΣ_x[W]) / 2` -/
def AW (W : Odd S) : Blk J e →L[ℝ] Blk J e := (1 / 2 : ℝ) • (Cr (site hS) W + Cr W (site hS))

lemma AW_symm (W : Odd S) (u w : Blk J e) : ⟪AW hS W u, w⟫ = ⟪u, AW hS W w⟫ := by
  simp only [AW, smul_apply, add_apply, Cr_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, sum_inner, inner_sum]
  congr 1
  rw [add_comm]
  congr 1
  · exact sum_congr rfl fun i _ => by simp only [real_inner_comm, mul_comm]
  · exact sum_congr rfl fun i _ => by simp only [real_inner_comm, mul_comm]

/-- **the projection** `P W = A_W x` -/
def Pm : Odd S →L[ℝ] Odd S :=
  LinearMap.mkContinuous
    { toFun := fun W => mapAll (AW hS W) (site hS)
      map_add' := fun U W => by
        change mapAll (AW hS (U + W)) (site hS) = _
        have : AW hS (U + W) = AW hS U + AW hS W := by
          unfold AW
          rw [Cr_add_left, Cr_add_right]
          module
        rw [this, mapAll_add_left]
      map_smul' := fun c W => by
        change mapAll (AW hS (c • W)) (site hS) = _
        have : AW hS (c • W) = c • AW hS W := by
          unfold AW
          rw [Cr_smul_left, Cr_smul_right]
          module
        rw [this, mapAll_smul_left]
        rfl }
    (‖site hS‖ * ‖site hS‖) fun W => by
      change ‖mapAll (AW hS W) (site hS)‖ ≤ _
      refine (norm_mapAll_le _ _).trans ?_
      have h : ‖AW hS W‖ ≤ ‖site hS‖ * ‖W‖ := by
        unfold AW
        rw [norm_smul]
        have a := norm_Cr_le (site hS) W
        have b := norm_Cr_le W (site hS)
        have c := norm_add_le (Cr (site hS) W) (Cr W (site hS))
        rw [mul_comm ‖W‖] at b
        rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq ?_
      ring

lemma Pm_apply (W : Odd S) : Pm hS W = mapAll (AW hS W) (site hS) := rfl

/-- `P (A x) = A x` for symmetric `A` -/
lemma Pm_mapAll {A : Blk J e →L[ℝ] Blk J e} (sym : ∀ u w, ⟪A u, w⟫ = ⟪u, A w⟫) :
    Pm hS (mapAll A (site hS)) = mapAll A (site hS) := by
  have id : ∀ v, Cr (site hS) (site hS) v = v := fun v => by rw [Cr_site]; rfl
  have l : Cr (site hS) (mapAll A (site hS)) = A := by
    refine ContinuousLinearMap.ext fun v => ?_
    conv_rhs => rw [← id v]
    simp only [Cr_apply, comp_mapAll, map_sum, map_smul]
  have r : Cr (mapAll A (site hS)) (site hS) = A := by
    refine ContinuousLinearMap.ext fun v => ?_
    conv_rhs => rw [← id (A v)]
    simp only [Cr_apply, comp_mapAll]
    exact sum_congr rfl fun i _ => by rw [sym]
  rw [Pm_apply]
  have : AW hS (mapAll A (site hS)) = A := by
    rw [AW, l, r, ← two_smul ℝ A, smul_smul]
    norm_num
  rw [this]

lemma Pm_site : Pm hS (site hS) = site hS := by
  have e : mapAll (ContinuousLinearMap.id ℝ _) (site hS) = site hS := ext_comp fun _ => rfl
  have := Pm_mapAll hS (A := ContinuousLinearMap.id ℝ _) fun _ _ => rfl
  rwa [e] at this

lemma Pm_idem (W : Odd S) : Pm hS (Pm hS W) = Pm hS W := by
  rw [Pm_apply hS W]
  exact Pm_mapAll hS (AW_symm hS W)

/-- `⟨A x, W - P W⟩ = 0` -/
lemma inner_mapAll_sub {A : Blk J e →L[ℝ] Blk J e} (sym : ∀ u w, ⟪A u, w⟫ = ⟪u, A w⟫) (W : Odd S) :
    ⟪mapAll A (site hS), Pm hS W⟫ = ⟪mapAll A (site hS), W⟫ := by
  have id : ∀ v, ∑ i, ⟪comp i (site hS), v⟫ • comp i (site hS) = v := fun v => by
    rw [← Cr_apply, Cr_site]; rfl
  set y := fun i => comp i (site hS) with hy
  set z := fun i => comp i W with hz
  have first : ∑ i, ∑ j, ⟪y j, y i⟫ * ⟪A (y i), z j⟫ = ∑ j, ⟪A (y j), z j⟫ := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have h : ∑ i, ⟪y j, y i⟫ • A (y i) = A (y j) := by
      conv_rhs => rw [← id (y j)]
      rw [map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul, real_inner_comm]
    conv_rhs => rw [← h]
    rw [sum_inner]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]
  have second : ∑ i, ∑ j, ⟪z j, y i⟫ * ⟪A (y i), y j⟫ = ∑ j, ⟪A (y j), z j⟫ := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have h : ∑ i, ⟪y i, A (y j)⟫ • y i = A (y j) := id _
    conv_rhs => rw [real_inner_comm, ← h]
    rw [inner_sum]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_right, sym, mul_comm]
  rw [inner_eq, inner_eq]
  have e : ∀ i, ⟪comp i (mapAll A (site hS)), comp i (Pm hS W)⟫
      = (1 / 2) * ((∑ j, ⟪y j, y i⟫ * ⟪A (y i), z j⟫) + ∑ j, ⟪z j, y i⟫ * ⟪A (y i), y j⟫) := by
    intro i
    rw [Pm_apply, comp_mapAll, comp_mapAll, AW]
    simp only [smul_apply, add_apply, Cr_apply, real_inner_smul_right, inner_add_right, inner_sum, hy, hz]
  rw [sum_congr rfl fun i _ => e i, ← mul_sum, sum_add_distrib, first, second]
  simp only [comp_mapAll, hy, hz]
  ring

lemma inner_Pm (W W' : Odd S) : ⟪Pm hS W, Pm hS W'⟫ = ⟪Pm hS W, W'⟫ := by
  rw [Pm_apply hS W]
  exact inner_mapAll_sub hS (AW_symm hS W) W'

lemma norm_Pm_le (W : Odd S) : ‖Pm hS W‖ ≤ ‖W‖ := by
  have h : ‖Pm hS W‖ ^ 2 ≤ ‖Pm hS W‖ * ‖W‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_Pm]
    exact real_inner_le_norm _ _
  rcases (norm_nonneg (Pm hS W)).eq_or_lt with z | p
  · rw [← z]; exact norm_nonneg _
  · rw [sq] at h
    exact le_of_mul_le_mul_left h p

lemma norm_sub_Pm_le (W : Odd S) : ‖W - Pm hS W‖ ≤ ‖W‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h : ⟪Pm hS W, W⟫ = ‖Pm hS W‖ ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner_Pm]
  rw [norm_sub_sq_real, real_inner_comm, h]
  nlinarith [sq_nonneg ‖Pm hS W‖]

omit hS
/-! ### `F₀(Z) = (I - Σ(Z)) Z` -/

/-- `F₀(U) = U - Σ(U) U` -/
def F0 (U : Odd S) : Odd S := U - mapAll (Cr U U) U

lemma comp_F0 (U : Odd S) (i : Fin S.n) : comp i (F0 U) = comp i U - Cr U U (comp i U) := by
  unfold F0
  rw [map_sub, comp_mapAll]

/-- the quadratic and cubic remainder of `F₀` at the sites -/
def N0 (hS : S.IsCode v η) (W : Odd S) : Odd S :=
  -(mapAll (Cr (site hS) W + Cr W (site hS)) W) - mapAll (Cr W W) (site hS + W)

include hS
/-- **`F₀(x + W) = -2 P W + N₀(W)`** -/
lemma F0_site_add (W : Odd S) : F0 (site hS + W) = -(2 : ℝ) • Pm hS W + N0 hS W := by
  have P2 : (2 : ℝ) • Pm hS W = mapAll (Cr (site hS) W + Cr W (site hS)) (site hS) := by
    rw [Pm_apply, ← mapAll_smul_left, AW, smul_smul]
    norm_num
  have C : Cr (site hS + W) (site hS + W)
      = ContinuousLinearMap.id ℝ _ + (Cr (site hS) W + Cr W (site hS)) + Cr W W := by
    rw [Cr_add_left, Cr_add_right, Cr_add_right, Cr_site]
    abel
  have I : mapAll (ContinuousLinearMap.id ℝ _) (site hS + W) = site hS + W := ext_comp fun _ => rfl
  rw [F0, C, mapAll_add_left, mapAll_add_left, I, neg_smul, P2, N0,
    mapAll_add_right (Cr (site hS) W + Cr W (site hS))]
  abel

lemma F0_site : F0 (site hS) = 0 := by
  have h := F0_site_add hS 0
  have z : Cr (0 : Odd S) 0 = 0 := ContinuousLinearMap.ext fun v => by
    rw [Cr_apply]
    simp
  have m : ∀ (A : Blk J e →L[ℝ] Blk J e), mapAll A (0 : Odd S) = 0 := fun A => ext_comp fun i => by
    rw [comp_mapAll, map_zero, map_zero]
  have m0 : ∀ U : Odd S, mapAll (0 : Blk J e →L[ℝ] Blk J e) U = 0 := fun U => ext_comp fun i => by
    rw [comp_mapAll, map_zero]
    rfl
  rw [add_zero, map_zero, smul_zero, zero_add, N0, m, z, m0] at h
  simpa using h

/-- `N₀` is Lipschitz of constant `O(r)` on the ball of radius `r ≤ 1` -/
lemma N0_lip {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (W W' : Odd S) (h : ‖W‖ ≤ r) (h' : ‖W'‖ ≤ r) :
    ‖N0 hS W - N0 hS W'‖ ≤ (7 * ‖site hS‖ + 3) * r * ‖W - W'‖ := by
  set x := site hS with hx
  set L : Odd S → Blk J e →L[ℝ] Blk J e := fun W => Cr x W + Cr W x with hL
  have Ln : ∀ W : Odd S, ‖L W‖ ≤ 2 * ‖x‖ * ‖W‖ := fun W => by
    refine (norm_add_le _ _).trans ?_
    have a := norm_Cr_le x W
    have b := norm_Cr_le W x
    rw [mul_comm ‖W‖] at b
    linarith
  have Ld : L W - L W' = L (W - W') := by
    simp only [hL, Cr_sub_left, Cr_sub_right]; abel
  have Qd : Cr W W - Cr W' W' = Cr W (W - W') + Cr (W - W') W' := by
    rw [Cr_sub_left, Cr_sub_right]; abel
  have Qn : ‖Cr W W‖ ≤ r * r := (norm_Cr_le _ _).trans (mul_le_mul h h (norm_nonneg _) r0)
  have Qdn : ‖Cr W W - Cr W' W'‖ ≤ 2 * r * ‖W - W'‖ := by
    rw [Qd]
    refine (norm_add_le _ _).trans ?_
    have a := (norm_Cr_le W (W - W')).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have b := (norm_Cr_le (W - W') W').trans (mul_le_mul_of_nonneg_left h' (norm_nonneg _))
    rw [mul_comm ‖W - W'‖] at b
    linarith
  have d : N0 hS W - N0 hS W' = -(mapAll (L (W - W')) W + mapAll (L W') (W - W'))
      - (mapAll (Cr W W - Cr W' W') (x + W) + mapAll (Cr W' W') (W - W')) := by
    rw [N0, N0, ← Ld, Qd, ← hx]
    simp only [hL, Cr_sub_left, Cr_sub_right, mapAll_add_left, mapAll_sub_left, mapAll_add_right, mapAll_sub_right]
    abel
  have n1 : ‖mapAll (L (W - W')) W‖ ≤ 2 * ‖x‖ * r * ‖W - W'‖ := by
    refine (norm_mapAll_le _ _).trans ((mul_le_mul (Ln _) h (norm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have n2 : ‖mapAll (L W') (W - W')‖ ≤ 2 * ‖x‖ * r * ‖W - W'‖ := by
    refine (norm_mapAll_le _ _).trans (mul_le_mul_of_nonneg_right ((Ln _).trans ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  have n3 : ‖mapAll (Cr W W - Cr W' W') (x + W)‖ ≤ 2 * r * (‖x‖ + 1) * ‖W - W'‖ := by
    have xW : ‖x + W‖ ≤ ‖x‖ + 1 := (norm_add_le _ _).trans (by linarith)
    refine (norm_mapAll_le _ _).trans ((mul_le_mul Qdn xW (norm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have n4 : ‖mapAll (Cr W' W') (W - W')‖ ≤ r * ‖W - W'‖ := by
    refine (norm_mapAll_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : ‖Cr W' W'‖ ≤ r * r := (norm_Cr_le _ _).trans (mul_le_mul h' h' (norm_nonneg _) r0)
    exact this.trans (mul_le_of_le_one_right r0 r1)
  rw [d]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  have a := norm_add_le (mapAll (L (W - W')) W) (mapAll (L W') (W - W'))
  have b := norm_add_le (mapAll (Cr W W - Cr W' W') (x + W)) (mapAll (Cr W' W') (W - W'))
  have nn := mul_nonneg (mul_nonneg (norm_nonneg x) r0) (norm_nonneg (W - W'))
  nlinarith [mul_nonneg r0 (norm_nonneg (W - W'))]

/-- `|x|_a² = d` -/
lemma norm_site_sq : ‖site hS‖ ^ 2 = Module.finrank ℝ (Blk J e) := by
  set b := stdOrthonormalBasis ℝ (Blk J e) with hb
  have h : ∀ k, ∑ i, ⟪comp i (site hS), b k⟫ ^ 2 = 1 := fun k => by
    have e : ⟪Cr (site hS) (site hS) (b k), b k⟫ = ∑ i, ⟪comp i (site hS), b k⟫ ^ 2 := by
      rw [Cr_apply, sum_inner]
      exact sum_congr rfl fun i _ => by rw [real_inner_smul_left, sq]
    rw [← e, Cr_site]
    change ⟪b k, b k⟫ = 1
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
  rw [norm_sq_eq, sum_congr rfl fun i _ => (b.sum_sq_inner_right (comp i (site hS))).symm]
  simp only [real_inner_comm (comp _ (site hS))]
  rw [sum_comm]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end SGF.Fast
