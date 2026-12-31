module

public import SinkhornGradientFlow.Independent.FastSites

/-! # Lemma `ng:lem:fast` (lines 16840-16880): the region `Σ(Z) ≤ c I` is invariant backwards in time -/

@[expose] public section

open MeasureTheory Filter Topology Set Finset SGF Metric
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Fast

variable {J e : ℕ} [NeZero J] {S : SiteArray J e}

/-- `Σ(U) ≤ c I` -/
def Reg (c : ℝ) (U : Odd S) : Prop := ∀ u : Blk J e, ∑ i, ⟪comp i U, u⟫ ^ 2 ≤ c * ‖u‖ ^ 2

lemma inner_Cr (U : Odd S) (a b : Blk J e) : ⟪Cr U U a, b⟫ = ∑ i, ⟪comp i U, a⟫ * ⟪comp i U, b⟫ := by
  rw [Cr_apply, sum_inner]
  exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]

lemma inner_Cr_self (U : Odd S) (a : Blk J e) : ⟪Cr U U a, a⟫ = ∑ i, ⟪comp i U, a⟫ ^ 2 := by
  rw [inner_Cr]
  exact sum_congr rfl fun i _ => (sq _).symm

lemma reg_of_norm (U : Odd S) {c : ℝ} (h : ‖U‖ ^ 2 ≤ c) : Reg c U := fun u => by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [norm_sq_eq, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- the trace bound -/
lemma Reg.norm_sq_le {c : ℝ} {U : Odd S} (h : Reg c U) : ‖U‖ ^ 2 ≤ c * Module.finrank ℝ (Blk J e) := by
  set b := stdOrthonormalBasis ℝ (Blk J e) with hb
  have e1 : ‖U‖ ^ 2 = ∑ k, ∑ i, ⟪comp i U, b k⟫ ^ 2 := by
    rw [norm_sq_eq, sum_congr rfl fun i _ => (b.sum_sq_inner_right (comp i U)).symm]
    simp only [real_inner_comm (comp _ U)]
    exact sum_comm
  rw [e1]
  refine (sum_le_sum fun k _ => h (b k)).trans_eq ?_
  simp only [b.orthonormal.1, one_pow, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- in the region a unit vector with `⟨Σ e, e⟩ = c` is an eigenvector -/
lemma Reg.eigen {c : ℝ} {U : Odd S} (h : Reg c U) {u : Blk J e} (hu : ∑ i, ⟪comp i U, u⟫ ^ 2 = c * ‖u‖ ^ 2) :
    Cr U U u = c • u := by
  set T : Blk J e →L[ℝ] Blk J e := c • ContinuousLinearMap.id ℝ _ - Cr U U with hT
  have Tq : ∀ a, ⟪T a, a⟫ = c * ‖a‖ ^ 2 - ∑ i, ⟪comp i U, a⟫ ^ 2 := fun a => by
    rw [hT, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, inner_Cr_self]
  have pos : ∀ a, 0 ≤ ⟪T a, a⟫ := fun a => by rw [Tq]; exact sub_nonneg.2 (h a)
  have sym : ∀ a b, ⟪T a, b⟫ = ⟪a, T b⟫ := fun a b => by
    have s : ⟪Cr U U a, b⟫ = ⟪a, Cr U U b⟫ := by
      rw [real_inner_comm (Cr U U b), inner_Cr, inner_Cr]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [hT]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, s]
  have z : ⟪T u, u⟫ = 0 := by rw [Tq, hu, sub_self]
  have Tu : T u = 0 := by
    set w := T u with hw
    have q : ∀ s : ℝ, 0 ≤ 2 * s * ‖w‖ ^ 2 + s ^ 2 * ⟪T w, w⟫ := by
      intro s
      have := pos (u + s • w)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, z, ← hw] at this
      have c1 : ⟪T w, u⟫ = ‖w‖ ^ 2 := by rw [sym, ← hw, real_inner_self_eq_norm_sq]
      rw [real_inner_self_eq_norm_sq w, c1] at this
      linarith
    have : ‖w‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      by_contra hc
      rw [not_le] at hc
      have B := pos w
      have k := q (-(‖w‖ ^ 2) / (⟪T w, w⟫ + 1))
      set A := ‖w‖ ^ 2 with hA
      set B' := ⟪T w, w⟫ with hB
      have e2 : 2 * (-A / (B' + 1)) * A + (-A / (B' + 1)) ^ 2 * B' = -(A ^ 2 * (B' + 2) / (B' + 1) ^ 2) := by
        field_simp
        ring
      rw [e2] at k
      have : 0 < A ^ 2 * (B' + 2) / (B' + 1) ^ 2 := by positivity
      linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have := Tu
  rw [hT, sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at this
  exact this.symm

/-- `⟨V, F₀ V⟩ ≥ (1 - c) |V|²` in the region -/
lemma Reg.inner_F0 {c : ℝ} {U : Odd S} (h : Reg c U) : (1 - c) * ‖U‖ ^ 2 ≤ ⟪U, F0 U⟫ := by
  have a : ⟪U, mapAll (Cr U U) U⟫ ≤ c * ‖U‖ ^ 2 := by
    rw [inner_eq, norm_sq_eq, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [comp_mapAll, real_inner_comm, inner_Cr_self]
    exact h _
  unfold F0
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- at a contact point the field points inwards -/
lemma contact {c L : ℝ} (c0 : 0 ≤ c) (L0 : 0 ≤ L) {U R : Odd S} (h : Reg c U) {u : Blk J e} (u1 : ‖u‖ = 1)
    (hu : ∑ i, ⟪comp i U, u⟫ ^ 2 = c) (hR : ‖R‖ ≤ L * ‖U‖) :
    c * (1 - c - L * √(Module.finrank ℝ (Blk J e))) ≤ ∑ i, ⟪comp i U, u⟫ * ⟪comp i (F0 U + R), u⟫ := by
  set d := (Module.finrank ℝ (Blk J e) : ℝ) with hd
  have eg : Cr U U u = c • u := h.eigen (by rw [u1, hu]; ring)
  have main : ∑ i, ⟪comp i U, u⟫ * ⟪comp i (F0 U), u⟫ = c * (1 - c) := by
    have e1 : ∀ i, ⟪comp i (F0 U), u⟫ = (1 - c) * ⟪comp i U, u⟫ := fun i => by
      have s : ⟪Cr U U (comp i U), u⟫ = c * ⟪comp i U, u⟫ := by
        have s' : ⟪Cr U U (comp i U), u⟫ = ⟪comp i U, Cr U U u⟫ := by
          rw [real_inner_comm (Cr U U u), inner_Cr, inner_Cr]
          exact sum_congr rfl fun j _ => mul_comm _ _
        rw [s', eg, real_inner_smul_right]
      rw [comp_F0, inner_sub_left, s]
      ring
    rw [sum_congr rfl fun i _ => by rw [e1 i]]
    rw [show ∑ i, ⟪comp i U, u⟫ * ((1 - c) * ⟪comp i U, u⟫) = (1 - c) * ∑ i, ⟪comp i U, u⟫ ^ 2 by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
    rw [hu, mul_comm]
  have cross : |∑ i, ⟪comp i U, u⟫ * ⟪comp i R, u⟫| ≤ c * (L * √d) := by
    have h1 : |∑ i, ⟪comp i U, u⟫ * ⟪comp i R, u⟫| ≤ √c * ‖R‖ := by
      have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => ⟪comp i U, u⟫) (fun i => ⟪comp i R, u⟫)
      have rr : ∑ i, ⟪comp i R, u⟫ ^ 2 ≤ ‖R‖ ^ 2 := by
        have := reg_of_norm R le_rfl u
        rwa [u1, one_pow, mul_one] at this
      rw [hu] at cs
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt c0]
      exact cs.trans (mul_le_mul_of_nonneg_left rr c0)
    have h2 : ‖R‖ ≤ L * (√c * √d) := by
      refine hR.trans (mul_le_mul_of_nonneg_left ?_ L0)
      rw [← Real.sqrt_mul c0]
      exact Real.le_sqrt_of_sq_le h.norm_sq_le
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans_eq ?_)
    have s := Real.mul_self_sqrt c0
    calc √c * (L * (√c * √d)) = (√c * √c) * (L * √d) := by ring
      _ = c * (L * √d) := by rw [s]
  have split : ∑ i, ⟪comp i U, u⟫ * ⟪comp i (F0 U + R), u⟫
      = (∑ i, ⟪comp i U, u⟫ * ⟪comp i (F0 U), u⟫) + ∑ i, ⟪comp i U, u⟫ * ⟪comp i R, u⟫ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [map_add, inner_add_left, mul_add]
  rw [split, main]
  have := (abs_le.1 cross).1
  nlinarith

/-- **invariance of the region** for `V' = D`, `D = -(F₀(V) + R)` in the region -/
theorem invariant {c L : ℝ} (c0 : 0 < c) (L0 : 0 ≤ L) (small : L * √(Module.finrank ℝ (Blk J e)) < 1 - c)
    {V D R : ℝ → Odd S} (hV : Continuous V) (hD : Continuous D)
    (der : ∀ i s, 0 ≤ s → HasDerivWithinAt (fun r => comp i (V r)) (comp i (D s)) (Ici 0) s)
    (eq : ∀ s, 0 ≤ s → Reg c (V s) → D s = -(F0 (V s) + R s) ∧ ‖R s‖ ≤ L * ‖V s‖) (init : Reg c (V 0)) :
    ∀ s, 0 ≤ s → Reg c (V s) := by
  intro b b0
  set A := {s : ℝ | Reg c (V s)} with hA
  have φc : ∀ u : Blk J e, Continuous fun s => ∑ i, ⟪comp i (V s), u⟫ ^ 2 := fun u => by fun_prop
  have closed : IsClosed (A ∩ Icc 0 b) := by
    have : A = ⋂ u : Blk J e, {s | ∑ i, ⟪comp i (V s), u⟫ ^ 2 ≤ c * ‖u‖ ^ 2} := by
      ext s; simp [hA, Reg]
    rw [this]
    exact (isClosed_iInter fun u => isClosed_le (φc u) continuous_const).inter isClosed_Icc
  have sub : Icc 0 b ⊆ A := by
    refine closed.Icc_subset_of_forall_mem_nhdsWithin init fun x ⟨xA, x0, _⟩ => ?_
    set φ : ℝ → Blk J e → ℝ := fun s u => ∑ i, ⟪comp i (V s), u⟫ ^ 2 with hφ
    set φ' : ℝ → Blk J e → ℝ := fun s u => ∑ i, 2 * ⟪comp i (V s), u⟫ * ⟪comp i (D s), u⟫ with hφ'
    have cφ : Continuous fun z : ℝ × Blk J e => φ z.1 z.2 := by simp only [hφ]; fun_prop
    have cφ' : Continuous fun z : ℝ × Blk J e => φ' z.1 z.2 := by simp only [hφ']; fun_prop
    have dφ : ∀ u s, 0 < s → HasDerivAt (fun s => φ s u) (φ' s u) s := by
      intro u s s0
      refine HasDerivAt.fun_sum fun i _ => ?_
      have dV : HasDerivAt (fun r => comp i (V r)) (comp i (D s)) s := (der i s s0.le).hasDerivAt (Ici_mem_nhds s0)
      have h := (dV.inner ℝ (hasDerivAt_const s u)).pow 2
      rw [inner_zero_right, zero_add] at h
      refine h.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have key : ∀ u ∈ sphere (0 : Blk J e) 1, ∀ᶠ z in 𝓝 (x, u), x ≤ z.1 → φ z.1 z.2 ≤ c * ‖z.2‖ ^ 2 := by
      intro u hu
      have u1 : ‖u‖ = 1 := by simpa using hu
      have cN : Continuous fun z : ℝ × Blk J e => c * ‖z.2‖ ^ 2 := by fun_prop
      rcases (xA u).eq_or_lt with eqc | lt
      swap
      · filter_upwards [(cφ.continuousAt (x := (x, u))).eventually_lt cN.continuousAt lt] with z hz _
        exact hz.le
      have hu' : ∑ i, ⟪comp i (V x), u⟫ ^ 2 = c := by rw [eqc, u1, one_pow, mul_one]
      obtain ⟨eD, hR⟩ := eq x x0 xA
      have neg : φ' x u < 0 := by
        have k := contact c0.le L0 xA u1 hu' hR
        have e1 : φ' x u = -2 * ∑ i, ⟪comp i (V x), u⟫ * ⟪comp i (F0 (V x) + R x), u⟫ := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [eD, map_neg, inner_neg_left]
          ring
        rw [e1]
        have : 0 < c * (1 - c - L * √(Module.finrank ℝ (Blk J e))) := mul_pos c0 (by linarith)
        linarith
      have ev : ∀ᶠ z in 𝓝 (x, u), φ' z.1 z.2 < 0 :=
        (cφ'.continuousAt (x := (x, u))).eventually_lt_const neg
      rw [nhds_prod_eq, eventually_prod_iff] at ev ⊢
      obtain ⟨pa, ha, pb, hb, hab⟩ := ev
      obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ha
      refine ⟨fun s => dist s x < δ, Metric.ball_mem_nhds _ δ0, pb, hb, fun {s} hs {w} hw xs => ?_⟩
      change dist s x < δ at hs
      have anti : AntitoneOn (fun r => φ r w) (Icc x s) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => φ' r w) (convex_Icc _ _)
          (by simp only [hφ]; fun_prop) (fun r hr => ?_) (fun r hr => ?_)
        all_goals rw [interior_Icc] at hr
        · exact (dφ w r (lt_of_le_of_lt x0 hr.1)).hasDerivWithinAt
        · refine (hab (hδ ?_) hw).le
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr.1)]
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 xs)] at hs
          linarith [hr.2]
      exact (anti (left_mem_Icc.2 xs) (right_mem_Icc.2 xs) xs).trans (xA w)
    have all : ∀ᶠ s in 𝓝 x, ∀ u ∈ sphere (0 : Blk J e) 1, x ≤ s → φ s u ≤ c * ‖u‖ ^ 2 :=
      (isCompact_sphere _ _).eventually_forall_of_forall_eventually key
    filter_upwards [nhdsWithin_le_nhds all, self_mem_nhdsWithin] with s hs xs u
    rcases eq_or_ne u 0 with rfl | u0
    · simp
    have n0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 u0
    have mem : ‖u‖⁻¹ • u ∈ sphere (0 : Blk J e) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    have h := hs _ mem (le_of_lt xs)
    have hom : φ s (‖u‖⁻¹ • u) = (‖u‖⁻¹) ^ 2 * φ s u := by
      simp only [hφ, real_inner_smul_right, mul_pow, mul_sum]
    rw [hom, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0, one_pow, mul_one, inv_pow,
      inv_mul_le_iff₀ (by positivity)] at h
    change φ s u ≤ c * ‖u‖ ^ 2
    rw [mul_comm]
    exact h
  exact sub ⟨b0, le_rfl⟩

end SGF.Fast
