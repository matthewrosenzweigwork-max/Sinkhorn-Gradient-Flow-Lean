module

public import SinkhornGradientFlow.Independent.FastRegion
public import SinkhornGradientFlow.Independent.FastFix
public import SinkhornGradientFlow.Flow.OneSidedExistence

/-! # Lemma `ng:lem:fast` (lines 16796-16900): the orbit from `0` to the sites, for any field near `F₀` -/

@[expose] public section

open MeasureTheory Filter Topology Set Finset SGF Metric
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Fast

/-- exponential decay from a differential inequality -/
lemma exp_decay {f f' : ℝ → ℝ} {a c : ℝ} (hd : ∀ s, a ≤ s → HasDerivWithinAt f (f' s) (Ici a) s)
    (h : ∀ s, a ≤ s → f' s ≤ -c * f s) : ∀ s, a ≤ s → f s ≤ f a * Real.exp (-c * (s - a)) := by
  intro s sa
  set g : ℝ → ℝ := fun r => f r * Real.exp (c * (r - a)) with hg
  have dg : ∀ r, a ≤ r → HasDerivWithinAt g (f' r * Real.exp (c * (r - a)) + f r * (Real.exp (c * (r - a)) * c))
      (Ici a) r := by
    intro r ar
    have e : HasDerivAt (fun r => Real.exp (c * (r - a))) (Real.exp (c * (r - a)) * c) r := by
      have := (((hasDerivAt_id r).sub_const a).const_mul c).exp
      simpa using this
    exact (hd r ar).mul e.hasDerivWithinAt
  have anti : AntitoneOn g (Ici a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r =>
      f' r * Real.exp (c * (r - a)) + f r * (Real.exp (c * (r - a)) * c)) (convex_Ici _)
      (fun r hr => (dg r hr).continuousWithinAt) (fun r hr => ?_) fun r hr => ?_
    all_goals rw [interior_Ici] at hr
    · rw [interior_Ici]
      exact (dg r (le_of_lt hr)).mono Ioi_subset_Ici_self
    · have := h r (le_of_lt hr)
      have e : f' r * Real.exp (c * (r - a)) + f r * (Real.exp (c * (r - a)) * c)
          = (f' r + c * f r) * Real.exp (c * (r - a)) := by ring
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have le := anti (self_mem_Ici) sa sa
  simp only [hg, sub_self, mul_zero, Real.exp_zero, mul_one] at le
  have e : Real.exp (c * (s - a)) * Real.exp (-c * (s - a)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc f s = f s * Real.exp (c * (s - a)) * Real.exp (-c * (s - a)) := by rw [mul_assoc, e, mul_one]
    _ ≤ f a * Real.exp (-c * (s - a)) := mul_le_mul_of_nonneg_right le (Real.exp_pos _).le

variable {J e : ℕ} [NeZero J] {S : SiteArray J e}

/-- a shortcut: without it, instance search for `ContinuousSMul` on odd tuples unfolds the norm of `PiLp` -/
instance instContinuousSMulOdd : ContinuousSMul ℝ (Odd S) := IsBoundedSMul.continuousSMul

lemma F0_zero : F0 (0 : Odd S) = 0 := by
  have h : mapAll (Cr (0 : Odd S) 0) (0 : Odd S) = 0 := ext_comp fun i => by
    rw [comp_mapAll, map_zero, map_zero]
  rw [F0, h, sub_zero]

/-- `F₀` is Lipschitz on balls -/
lemma F0_lip {R0 : ℝ} (R00 : 0 ≤ R0) (U U' : Odd S) (hU : ‖U‖ ≤ R0) (hU' : ‖U'‖ ≤ R0) :
    ‖F0 U - F0 U'‖ ≤ (1 + 3 * R0 ^ 2) * ‖U - U'‖ := by
  have Qd : Cr U U - Cr U' U' = Cr U (U - U') + Cr (U - U') U' := by
    rw [Cr_sub_left, Cr_sub_right]; abel
  have e : F0 U - F0 U' = (U - U') - (mapAll (Cr U U - Cr U' U') U + mapAll (Cr U' U') (U - U')) := by
    rw [F0, F0, mapAll_sub_left, mapAll_sub_right]; abel
  have n := norm_nonneg (U - U')
  have Qdn : ‖Cr U U - Cr U' U'‖ ≤ 2 * R0 * ‖U - U'‖ := by
    rw [Qd]
    refine (norm_add_le _ _).trans ?_
    have a := (norm_Cr_le U (U - U')).trans (mul_le_mul_of_nonneg_right hU n)
    have b := (norm_Cr_le (U - U') U').trans (mul_le_mul_of_nonneg_left hU' n)
    rw [mul_comm ‖U - U'‖] at b
    linarith
  have a : ‖mapAll (Cr U U - Cr U' U') U‖ ≤ 2 * R0 ^ 2 * ‖U - U'‖ := by
    refine (norm_mapAll_le _ _).trans ((mul_le_mul Qdn hU (norm_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two R00) n)).trans_eq ?_)
    ring
  have b : ‖mapAll (Cr U' U') (U - U')‖ ≤ R0 ^ 2 * ‖U - U'‖ := by
    refine (norm_mapAll_le _ _).trans (mul_le_mul_of_nonneg_right ?_ n)
    rw [sq]
    exact (norm_Cr_le _ _).trans (mul_le_mul hU' hU' (norm_nonneg _) R00)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have c := norm_add_le (mapAll (Cr U U - Cr U' U') U) (mapAll (Cr U' U') (U - U'))
  linarith

/-- the retraction onto the ball of radius `R0` -/
def ret (R0 : ℝ) (U : Odd S) : Odd S := (R0 / max R0 ‖U‖) • U

lemma ret_self {R0 : ℝ} (R00 : 0 < R0) {U : Odd S} (h : ‖U‖ ≤ R0) : ret R0 U = U := by
  rw [ret, max_eq_left h, div_self R00.ne', one_smul]

lemma norm_ret {R0 : ℝ} (R00 : 0 < R0) (U : Odd S) : ‖ret R0 U‖ ≤ R0 := by
  have m : 0 < max R0 ‖U‖ := lt_of_lt_of_le R00 (le_max_left _ _)
  rw [ret, norm_smul, Real.norm_of_nonneg (div_nonneg R00.le m.le), div_mul_eq_mul_div, div_le_iff₀ m]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) R00.le

lemma ret_lip {R0 : ℝ} (R00 : 0 < R0) (U U' : Odd S) : ‖ret R0 U - ret R0 U'‖ ≤ 2 * ‖U - U'‖ := by
  set m := max R0 ‖U‖ with hm
  set m' := max R0 ‖U'‖ with hm'
  have mp : 0 < m := lt_of_lt_of_le R00 (le_max_left _ _)
  have mp' : 0 < m' := lt_of_lt_of_le R00 (le_max_left _ _)
  have e : ret R0 U - ret R0 U' = (R0 / m) • (U - U') + (R0 / m - R0 / m') • U' := by
    unfold ret
    rw [← hm, ← hm', smul_sub, sub_smul]; abel
  have md : |m' - m| ≤ ‖U - U'‖ := by
    rw [abs_sub_comm]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    exact max_le (norm_nonneg _) (abs_norm_sub_norm_le U U')
  have a : ‖(R0 / m) • (U - U')‖ ≤ ‖U - U'‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg R00.le mp.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one mp).2 (le_max_left _ _))
  have b : ‖(R0 / m - R0 / m') • U'‖ ≤ ‖U - U'‖ := by
    have d : R0 / m - R0 / m' = (R0 / m) * ((m' - m) / m') := by field_simp
    rw [norm_smul, d, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg R00.le mp.le), abs_div,
      abs_of_pos mp']
    have c1 : R0 / m ≤ 1 := (div_le_one mp).2 (le_max_left _ _)
    have c2 : ‖U'‖ / m' ≤ 1 := (div_le_one mp').2 (le_max_right _ _)
    have r : R0 / m * (|m' - m| / m') * ‖U'‖ = (R0 / m) * |m' - m| * (‖U'‖ / m') := by ring
    rw [r]
    refine (mul_le_of_le_one_right (mul_nonneg (div_nonneg R00.le mp.le) (abs_nonneg _)) c2).trans ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) c1).trans md
  rw [e, two_mul]
  exact (norm_add_le _ _).trans (add_le_add a b)

variable {v : ZMod J → E (J - 1)} {η : ℝ}

/-- the starting point of the forward orbit lies in the region -/
lemma start_reg (hS : S.IsCode v η) {κ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ * (1 + ‖site hS‖ ^ 2) ≤ 1) {W : Odd S}
    (hP : Pm hS W = -(κ • site hS)) (hQ : ‖W - Pm hS W‖ ≤ κ * ‖site hS‖) : Reg (1 - κ) (site hS + W) := by
  set x := site hS with hx
  set Y := W - Pm hS W with hY
  have PY : Pm hS Y = 0 := by rw [hY, map_sub, Pm_idem, sub_self]
  have self : ∀ u, ∑ i, ⟪comp i x, u⟫ • comp i x = u := fun u => by
    rw [← Cr_apply, hx, Cr_site]; rfl
  have A0 : AW hS Y = 0 := by
    refine ContinuousLinearMap.ext fun u => ?_
    have z : ∀ i, AW hS Y (comp i x) = 0 := fun i => by
      have := congrArg (comp i) PY
      rwa [Pm_apply, comp_mapAll, map_zero] at this
    conv_lhs => rw [← self u]
    rw [map_sum, zero_apply]
    exact sum_eq_zero fun i _ => by rw [map_smul, z, smul_zero]
  have Z : x + W = (1 - κ) • x + Y := by
    rw [hY, hP, sub_smul, one_smul]; abel
  intro u
  have cross : ∑ i, ⟪comp i x, u⟫ * ⟪comp i Y, u⟫ = 0 := by
    have h : ⟪AW hS Y u, u⟫ = 0 := by rw [A0, zero_apply, inner_zero_left]
    rw [AW, smul_apply, add_apply, real_inner_smul_left, inner_add_left, Cr_apply, Cr_apply, sum_inner,
      sum_inner] at h
    rw [← hx] at h
    have e1 : ∑ i, ⟪⟪comp i x, u⟫ • comp i Y, u⟫ = ∑ i, ⟪comp i x, u⟫ * ⟪comp i Y, u⟫ :=
      sum_congr rfl fun i _ => by rw [real_inner_smul_left]
    have e2 : ∑ i, ⟪⟪comp i Y, u⟫ • comp i x, u⟫ = ∑ i, ⟪comp i x, u⟫ * ⟪comp i Y, u⟫ :=
      sum_congr rfl fun i _ => by rw [real_inner_smul_left, mul_comm]
    rw [e1, e2] at h
    linarith
  have xx : ∑ i, ⟪comp i x, u⟫ ^ 2 = ‖u‖ ^ 2 := by
    have := inner_Cr_self x u
    rw [← this, hx, Cr_site]
    exact real_inner_self_eq_norm_sq u
  have yy : ∑ i, ⟪comp i Y, u⟫ ^ 2 ≤ (κ * ‖x‖) ^ 2 * ‖u‖ ^ 2 :=
    reg_of_norm Y (pow_le_pow_left₀ (norm_nonneg _) hQ 2) u
  have expand : ∑ i, ⟪comp i (x + W), u⟫ ^ 2 = (1 - κ) ^ 2 * ∑ i, ⟪comp i x, u⟫ ^ 2
      + 2 * (1 - κ) * ∑ i, ⟪comp i x, u⟫ * ⟪comp i Y, u⟫ + ∑ i, ⟪comp i Y, u⟫ ^ 2 := by
    rw [Z, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [map_add, map_smul, inner_add_left, real_inner_smul_left]
    ring
  rw [expand, cross, xx, mul_zero, add_zero]
  have key : (1 - κ) ^ 2 + (κ * ‖x‖) ^ 2 ≤ 1 - κ := by
    have := mul_le_mul_of_nonneg_left κ1 κ0
    nlinarith
  calc (1 - κ) ^ 2 * ‖u‖ ^ 2 + ∑ i, ⟪comp i Y, u⟫ ^ 2
      ≤ (1 - κ) ^ 2 * ‖u‖ ^ 2 + (κ * ‖x‖) ^ 2 * ‖u‖ ^ 2 := by linarith
    _ = ((1 - κ) ^ 2 + (κ * ‖x‖) ^ 2) * ‖u‖ ^ 2 := by ring
    _ ≤ (1 - κ) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right key (sq_nonneg _)

/-- the radius of the ball that contains both orbits -/
def radius (hS : S.IsCode v η) : ℝ := ‖site hS‖ + 2

/-- **the orbit from `0` to the sites**, for any field `G` close to `F₀` with the two equilibria -/
theorem site_orbit (hS : S.IsCode v η) : ∃ C L0 : ℝ, 0 ≤ C ∧ 0 < L0 ∧
    ∀ G : Odd S → Odd S, G 0 = 0 → G (site hS) = 0 → ∀ L : ℝ, 0 ≤ L → L ≤ L0 →
      (∀ U U' : Odd S, ‖U‖ ≤ radius hS → ‖U'‖ ≤ radius hS →
        ‖(G U - F0 U) - (G U' - F0 U')‖ ≤ L * ‖U - U'‖) →
      ∃ U : ℝ → Odd S, (∀ τ, HasDerivAt U (G (U τ)) τ) ∧
        ∀ T : ℝ, 0 ≤ T → ‖U (-T)‖ ≤ C * Real.exp (-0.98 * T) ∧ ‖U T - site hS‖ ≤ C * Real.exp (-1.85 * T) := by
  set x := site hS with hx
  set X := ‖x‖ with hX
  have X0 : 0 ≤ X := norm_nonneg _
  set Lc := 7 * X + 3 with hLc
  have Lc0 : 0 ≤ Lc := by positivity
  set κ := 1 / (100 * (Lc + 1) * (X ^ 2 + 1)) with hκ
  have den : 0 < 100 * (Lc + 1) * (X ^ 2 + 1) := by positivity
  have κ0 : 0 < κ := div_pos one_pos den
  have κe : κ * (100 * (Lc + 1) * (X ^ 2 + 1)) = 1 := by rw [hκ]; exact div_mul_cancel₀ 1 den.ne'
  have X2 : 2 * X ≤ X ^ 2 + 1 := by nlinarith [sq_nonneg (X - 1)]
  have κX : κ * (X ^ 2 + 1) ≤ 1 / 100 := by
    have : κ * (X ^ 2 + 1) * 100 ≤ κ * (100 * (Lc + 1) * (X ^ 2 + 1)) := by
      have h : 0 ≤ κ * (X ^ 2 + 1) * 100 * Lc := by positivity
      nlinarith
    linarith
  have κ1 : κ ≤ 1 / 100 := (le_mul_of_one_le_right κ0.le (by nlinarith [sq_nonneg X])).trans κX
  set r := 2 * κ * X with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r ≤ 1 / 100 := by
    refine le_trans ?_ κX
    rw [hr, mul_comm 2 κ, mul_assoc]
    exact mul_le_mul_of_nonneg_left X2 κ0.le
  have Lr : Lc * r ≤ 1 / 100 := by
    have h1 : Lc * r ≤ (Lc + 1) * (κ * (X ^ 2 + 1)) := by
      refine mul_le_mul (by linarith) ?_ r0 (by positivity)
      rw [hr, mul_comm 2 κ, mul_assoc]
      exact mul_le_mul_of_nonneg_left X2 κ0.le
    have h2 : (Lc + 1) * (κ * (X ^ 2 + 1)) * 100 = 1 := by linear_combination κe
    linarith
  set T0 := max 0 (Real.log (100 * (X ^ 2 + 1)) / κ) with hT0
  have T00 : 0 ≤ T0 := le_max_left _ _
  set C := (X + 1) * Real.exp (0.98 * T0) with hC
  have C1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ Real.exp (0.98 * T0) := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le (by linarith) h1
  set L0 := min (1 / 100) (κ / (2 * (X + 1))) with hL0
  have L00 : 0 < L0 := lt_min (by norm_num) (div_pos κ0 (by positivity))
  refine ⟨C, L0, le_trans zero_le_one C1, L00, fun G G0 Gx L Ln LL lip => ?_⟩
  have L1 : L ≤ 1 / 100 := LL.trans (min_le_left _ _)
  have L2 : L * (2 * (X + 1)) ≤ κ := (le_div_iff₀ (by positivity)).1 (LL.trans (min_le_right _ _))
  have LX : L * X < κ := by
    have h1 := mul_nonneg Ln X0
    nlinarith [mul_nonneg Ln X0]
  have Lκ : L ≤ κ / 2 := by
    have h1 := mul_nonneg Ln X0
    nlinarith
  set R0 := X + 2 with hR0
  have rad : radius hS = R0 := rfl
  rw [rad] at lip
  have R00 : 0 < R0 := by positivity
  have R0' : 0 ≤ R0 := R00.le
  set R : Odd S → Odd S := fun U => G U - F0 U with hR
  have R00' : R 0 = 0 := by simp only [hR, G0, F0_zero, sub_zero]
  -- forward
  set N : Odd S → Odd S := fun W => G (x + W) + (2 : ℝ) • Pm hS W with hN
  have NN : ∀ W, N W = N0 hS W + R (x + W) := fun W => by
    have h := F0_site_add hS W
    rw [← hx] at h
    simp only [hN, hR, h]
    rw [neg_smul]; abel
  have N00 : N 0 = 0 := by
    simp only [hN, add_zero, Gx, map_zero, smul_zero]
  have Nlip : ∀ w w' : Odd S, ‖w‖ ≤ r → ‖w'‖ ≤ r → ‖N w - N w'‖ ≤ (Lc * r + L) * ‖w - w'‖ := by
    intro w w' hw hw'
    have a := N0_lip hS r0 (r1.trans (by norm_num)) w w' hw hw'
    rw [← hx, ← hX, ← hLc] at a
    have inb : ∀ z : Odd S, ‖z‖ ≤ r → ‖x + z‖ ≤ R0 := fun z hz =>
      (norm_add_le _ _).trans (by rw [← hX, hR0]; linarith)
    have b := lip (x + w) (x + w') (inb w hw) (inb w' hw')
    rw [add_sub_add_left_eq_sub] at b
    rw [NN, NN, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add a b)
  obtain ⟨W, Wd, Wder, WP, WQ⟩ := forward_orbit (H := Odd S) (P := Pm hS) (norm_Pm_le hS) (norm_sub_Pm_le hS)
    (Pm_idem hS) (x := x) (Pm_site hS) (N := N) N00 (κ := κ) (L := Lc * r + L) (r := r) κ0.le hr
    (add_nonneg (mul_nonneg Lc0 r0) Ln) (by linarith) Nlip
  have Wder' : ∀ τ : ℝ, 0 ≤ τ → HasDerivWithinAt (fun s => x + W s) (G (x + W τ)) (Ici 0) τ := by
    intro τ τ0
    have h := (Wder τ τ0).const_add x
    have e : -(2 : ℝ) • Pm hS (W τ) + N (W τ) = G (x + W τ) := by
      simp only [hN]; rw [neg_smul]; abel
    rwa [e] at h
  set Z0 := x + W 0 with hZ0
  have regZ : Reg (1 - κ) Z0 := by
    refine start_reg hS κ0.le ?_ WP WQ
    rw [← hx, ← hX, add_comm 1]
    exact κX.trans (by norm_num)
  -- backward
  set Gc : Odd S → Odd S := fun U => G (ret R0 U) with hGc
  have Glip : ∀ U U' : Odd S, ‖U‖ ≤ R0 → ‖U'‖ ≤ R0 → ‖G U - G U'‖ ≤ (1 + 3 * R0 ^ 2 + L) * ‖U - U'‖ := by
    intro U U' hU hU'
    have a := F0_lip R0' U U' hU hU'
    have b := lip U U' hU hU'
    have s := norm_add_le (F0 U - F0 U') ((G U - F0 U) - (G U' - F0 U'))
    have e : (F0 U - F0 U') + ((G U - F0 U) - (G U' - F0 U')) = G U - G U' := by abel
    rw [e] at s
    rw [add_mul]
    exact s.trans (add_le_add a b)
  set K := 1 + 3 * R0 ^ 2 + L with hK
  have K0 : 0 ≤ K := by positivity
  have Gclip : ∀ U U' : Odd S, ‖Gc U - Gc U'‖ ≤ (K * 2) * ‖U - U'‖ := fun U U' => by
    refine (Glip _ _ (norm_ret R00 U) (norm_ret R00 U')).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ret_lip R00 U U') K0
  have Gcc : Continuous Gc :=
    (LipschitzWith.of_dist_le_mul (K := ⟨K * 2, mul_nonneg K0 zero_le_two⟩) fun U U' => by
      rw [dist_eq_norm, dist_eq_norm]; exact Gclip U U').continuous
  have Gcb : ∀ U : Odd S, ‖Gc U‖ ≤ K * R0 := fun U => by
    have h := Glip (ret R0 U) 0 (norm_ret R00 U) (by rw [norm_zero]; exact R0')
    rw [G0, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_ret R00 U) K0)
  obtain ⟨V, Vc, V0, Vi⟩ := exists_solution_of_oneSided (H := Odd S) (F := fun _ U => -Gc U) (C := K * R0)
    (mul_nonneg K0 R0') (by fun_prop) (fun _ U _ => by
      rw [norm_neg]; exact (Gcb U).trans (le_add_of_nonneg_left (norm_nonneg _)))
    (fun _ => ⟨K * 2, mul_nonneg K0 zero_le_two, fun _ _ a b => by
      refine (real_inner_le_norm _ _).trans ?_
      rw [sq, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [neg_sub_neg, norm_sub_rev]
      exact Gclip a b⟩) Z0
  set D : ℝ → Odd S := fun s => -Gc (V s) with hD
  have Dc : Continuous D := (Gcc.comp Vc).neg
  have Vder : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt V (D s) (Ici 0) s := by
    intro s s0
    have h : HasDerivAt (fun u => Z0 + ∫ w in (0 : ℝ)..u, D w) (D s) s :=
      (intervalIntegral.integral_hasDerivAt_right (Dc.intervalIntegrable _ _)
        (Dc.stronglyMeasurableAtFilter _ _) Dc.continuousAt).const_add Z0
    exact h.hasDerivWithinAt.congr (fun u u0 => Vi u u0) (Vi s s0)
  have inball : ∀ U : Odd S, Reg (1 - κ) U → ‖U‖ ≤ X := fun U h => by
    refine (sq_le_sq₀ (norm_nonneg _) X0).1 (h.norm_sq_le.trans ?_)
    rw [hX, hx, norm_site_sq]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
  have eqD : ∀ s : ℝ, Reg (1 - κ) (V s) → D s = -(F0 (V s) + R (V s)) ∧ ‖R (V s)‖ ≤ L * ‖V s‖ := by
    intro s h
    have vb : ‖V s‖ ≤ R0 := (inball _ h).trans (by rw [hR0]; linarith)
    constructor
    · simp only [hD, hGc, ret_self R00 vb, hR]
      rw [add_sub_cancel]
    · have b := lip (V s) 0 vb (by rw [norm_zero]; exact R0')
      have z : G 0 - F0 (0 : Odd S) = 0 := R00'
      rw [z, sub_zero, sub_zero] at b
      exact b
  have inv : ∀ s : ℝ, 0 ≤ s → Reg (1 - κ) (V s) := by
    refine invariant (c := 1 - κ) (L := L) (by linarith) Ln ?_ (V := V) (D := D) (R := fun s => R (V s)) Vc Dc
      (fun i s s0 => (comp i).hasFDerivAt.comp_hasDerivWithinAt s (Vder s s0)) (fun s _ h => eqD s h)
      (by rw [V0]; exact regZ)
    have d : √(Module.finrank ℝ (Blk J e) : ℝ) = X := by
      rw [hX, hx, ← norm_site_sq hS, Real.sqrt_sq (norm_nonneg _)]
    rw [d, sub_sub_cancel]
    exact LX
  -- decay
  set f : ℝ → ℝ := fun s => ‖V s‖ ^ 2 with hf
  have fder : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt f (2 * ⟪V s, D s⟫) (Ici 0) s := fun s s0 => (Vder s s0).norm_sq
  have slope : ∀ s : ℝ, 0 ≤ s → ∀ c : ℝ, c * ‖V s‖ ^ 2 ≤ ⟪V s, F0 (V s)⟫ → 2 * ⟪V s, D s⟫ ≤ -(2 * (c - L)) * f s := by
    intro s s0 c h
    obtain ⟨e1, e2⟩ := eqD s (inv s s0)
    have cs : -⟪V s, R (V s)⟫ ≤ L * ‖V s‖ ^ 2 := by
      refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      refine (mul_le_mul_of_nonneg_left e2 (norm_nonneg _)).trans_eq ?_
      ring
    rw [e1, inner_neg_right, inner_add_right]
    change 2 * -(⟪V s, F0 (V s)⟫ + ⟪V s, R (V s)⟫) ≤ -(2 * (c - L)) * ‖V s‖ ^ 2
    linarith
  have first : ∀ s : ℝ, 0 ≤ s → f s ≤ X ^ 2 * Real.exp (-κ * s) := by
    intro s s0
    have h := exp_decay (f := f) (f' := fun s => 2 * ⟪V s, D s⟫) (a := 0) (c := κ) fder (fun u u0 => by
      have k := (inv u u0).inner_F0
      rw [sub_sub_cancel] at k
      refine (slope u u0 κ k).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      linarith) s s0
    rw [sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact pow_le_pow_left₀ (norm_nonneg _) (inball _ (inv 0 le_rfl)) 2
  have small : ∀ s : ℝ, T0 ≤ s → f s ≤ 1 / 100 := by
    intro s hs
    have s0 : 0 ≤ s := T00.trans hs
    have h1 : Real.log (100 * (X ^ 2 + 1)) ≤ κ * s := by
      rw [mul_comm κ]
      exact (div_le_iff₀ κ0).1 ((le_max_right _ _).trans hs)
    have p : 0 < 100 * (X ^ 2 + 1) := by positivity
    have h2 : Real.exp (-κ * s) ≤ (100 * (X ^ 2 + 1))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      refine inv_anti₀ p ?_
      rw [← Real.exp_log p]
      exact Real.exp_le_exp.2 h1
    refine (first s s0).trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans ?_)
    rw [← div_eq_mul_inv, div_le_iff₀ p]
    linarith
  have second : ∀ s : ℝ, T0 ≤ s → f s ≤ 1 / 100 * Real.exp (-1.96 * (s - T0)) := by
    intro s hs
    have h := exp_decay (f := f) (f' := fun s => 2 * ⟪V s, D s⟫) (a := T0) (c := 1.96)
      (fun u u0 => (fder u (T00.trans u0)).mono (Ici_subset_Ici.2 T00)) (fun u u0 => by
        have k := (reg_of_norm (V u) (small u u0)).inner_F0
        refine (slope u (T00.trans u0) _ k).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        norm_num
        linarith) s hs
    exact h.trans (mul_le_mul_of_nonneg_right (small T0 le_rfl) (Real.exp_pos _).le)
  have Vdec : ∀ s : ℝ, 0 ≤ s → ‖V s‖ ≤ C * Real.exp (-0.98 * s) := by
    intro s s0
    have Ce : C * Real.exp (-0.98 * s) = (X + 1) * Real.exp (0.98 * (T0 - s)) := by
      rw [hC, mul_assoc, ← Real.exp_add]; ring_nf
    rw [Ce]
    rcases le_total T0 s with h | h
    swap
    · refine (inball _ (inv s s0)).trans ?_
      have h1 : (1 : ℝ) ≤ Real.exp (0.98 * (T0 - s)) := Real.one_le_exp (by linarith)
      exact (by linarith : X ≤ X + 1).trans (le_mul_of_one_le_right (by positivity) h1)
    · have h2 := second s h
      have e : 1 / 100 * Real.exp (-1.96 * (s - T0)) = (1 / 10 * Real.exp (0.98 * (T0 - s))) ^ 2 := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        congr 1
        · norm_num
        · push_cast; ring_nf
      rw [e] at h2
      have h3 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2
      exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  -- gluing
  set U : ℝ → Odd S := fun τ => if 0 ≤ τ then x + W τ else V (-τ) with hU
  have Upos : ∀ τ : ℝ, 0 ≤ τ → U τ = x + W τ := fun τ h => if_pos h
  have Uneg : ∀ τ : ℝ, τ ≤ 0 → U τ = V (-τ) := fun τ h => by
    rcases h.lt_or_eq with h | rfl
    · exact if_neg (not_le.2 h)
    · rw [Upos 0 le_rfl, neg_zero, V0]
  have right : ∀ τ : ℝ, 0 ≤ τ → HasDerivWithinAt U (G (U τ)) (Ici 0) τ := fun τ τ0 => by
    rw [Upos τ τ0]
    exact (Wder' τ τ0).congr (fun u u0 => Upos u u0) (Upos τ τ0)
  have left : ∀ τ : ℝ, τ ≤ 0 → HasDerivWithinAt U (G (U τ)) (Iic 0) τ := fun τ τ0 => by
    have s0 : 0 ≤ -τ := neg_nonneg.2 τ0
    have h := (Vder (-τ) s0).scomp τ ((hasDerivAt_neg τ).hasDerivWithinAt (s := Iic (0 : ℝ)))
      (fun u (hu : u ≤ 0) => neg_nonneg.2 hu)
    have vb : ‖V (-τ)‖ ≤ R0 := (inball _ (inv _ s0)).trans (by rw [hR0]; linarith)
    have e : (-1 : ℝ) • D (-τ) = G (U τ) := by
      rw [Uneg τ τ0]
      simp only [hD, hGc, ret_self R00 vb, neg_one_smul, neg_neg]
    rw [e] at h
    exact h.congr (fun u u0 => Uneg u u0) (Uneg τ τ0)
  refine ⟨U, fun τ => ?_, fun T T0' => ⟨?_, ?_⟩⟩
  · rcases lt_trichotomy τ 0 with h | rfl | h
    · exact (left τ h.le).hasDerivAt (Iic_mem_nhds h)
    · have := (left 0 le_rfl).union (right 0 le_rfl)
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · exact (right τ h.le).hasDerivAt (Ici_mem_nhds h)
  · rw [Uneg _ (neg_nonpos.2 T0'), neg_neg]
    exact Vdec T T0'
  · rw [Upos T T0', add_sub_cancel_left]
    refine (Wd T T0').trans (mul_le_mul (r1.trans ((by norm_num : (1 : ℝ) / 100 ≤ 1).trans C1))
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (le_trans zero_le_one C1))
    exact mul_le_mul_of_nonneg_right (by norm_num) T0'

end SGF.Fast
