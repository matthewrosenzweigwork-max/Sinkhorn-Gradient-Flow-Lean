module
public import SinkhornGradientFlow.Independent.ChangeMain

/-!
# Lemma C.3: small block coordinates
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Metric SGF Asymptotics
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
open Finset (range)
noncomputable section
namespace SGF.Change

open SGF.Pot SGF.Bnd SGF.Fml SGF.Mom SGF.Partial SGF.Ident

variable {κ : Type} [Fintype κ] {a C₁ : ℝ}

/-- the difference of the two potentials `W` -/
lemma abs_W_sub {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (d : Data P (Hk κ)) (T T' : Target (κ ⊕ Unit) a C₁) {u : SGF.Pot.Z P (Hk κ) × Hk κ}
    (hu : u ∈ d.dom) (hu0 : (u.1, (0 : Hk κ)) ∈ d.dom) {e e0 : ℝ}
    (h : |(Qc T d).U u - (Qc T' d).U u| ≤ e)
    (h0 : |(Qc T d).U (u.1, 0) - (Qc T' d).U (u.1, 0)| ≤ e0) :
    |(Qc T d).W u - (Qc T' d).W u| ≤ d.M ^ mc0 a C₁ * (e + e0) := by
  have M0 : 0 < d.M := by linarith [d.two_le_M]
  have logs : ∀ v ∈ d.dom, |Real.log ((Qc T d).U v) - Real.log ((Qc T' d).U v)|
      ≤ d.M ^ mc0 a C₁ * |(Qc T d).U v - (Qc T' d).U v| := by
    intro v hv
    have p := (Qc T d).U_pos hv
    have p' := (Qc T' d).U_pos hv
    have l : (d.M ^ mc0 a C₁)⁻¹ ≤ (Qc T d).U v := (Qc T d).low v hv
    have l' : (d.M ^ mc0 a C₁)⁻¹ ≤ (Qc T' d).U v := (Qc T' d).low v hv
    have one : ∀ x y : ℝ, 0 < x → 0 < y → (d.M ^ mc0 a C₁)⁻¹ ≤ y →
        Real.log x - Real.log y ≤ d.M ^ mc0 a C₁ * |x - y| := by
      intro x y hx hy hl
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
      rw [Real.log_div hx.ne' hy.ne', div_sub_one hy.ne'] at h1
      have h2 : y⁻¹ ≤ d.M ^ mc0 a C₁ := by
        have := inv_anti₀ (inv_pos.2 (pow_pos M0 _)) hl
        rwa [inv_inv] at this
      refine h1.trans ?_
      rw [div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.2 hy.le)).trans
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    refine abs_sub_le_iff.2 ⟨one _ _ p p' l', ?_⟩
    rw [abs_sub_comm]
    exact one _ _ p' p l
  have h1 := (logs u hu).trans (mul_le_mul_of_nonneg_left h (pow_nonneg M0.le _))
  have h2 := (logs (u.1, 0) hu0).trans (mul_le_mul_of_nonneg_left h0 (pow_nonneg M0.le _))
  have e2 : (Qc T d).W u - (Qc T' d).W u
      = (Real.log ((Qc T d).U u) - Real.log ((Qc T' d).U u))
        - (Real.log ((Qc T d).U (u.1, 0)) - Real.log ((Qc T' d).U (u.1, 0))) := by
    simp only [Kern.W, Kern.lU, zX_apply]; ring
  rw [e2, mul_add]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma norm_Mx_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (z : Hk κ) : ‖Mx s z‖ ≤ ‖z‖ := by
  have h := inner_split (Mx s z) (Mx s z)
  have h' := inner_split z z
  have b : bk (Mx s z) = s • bk z := by
    ext i; simp [Mx_apply, bk]
  have l : lc (Mx s z) = lc z := by simp [Mx_apply, lc]
  rw [b, l, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg h0] at h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h'
  have : (s * ‖bk z‖) ^ 2 ≤ ‖bk z‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h0 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) h1) 2
  nlinarith [norm_nonneg (Mx s z), norm_nonneg z]

/-- **Small block coordinates.** -/
lemma small_blocks [DecidableEq κ] {q : PTwo (Hk κ)} [IsProbabilityMeasure q.meas]
    (T T' : Target (κ ⊕ Unit) a C₁) {t L δ : ℝ} (hL : 1 ≤ L) (ht : 0 < t)
    (hs : Small a C₁ L t) (ht1 : t ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : ∀ α : (κ ⊕ Unit) →₀ ℕ, α.degree ≤ 48 → rawMoment T.p.meas α = rawMoment T'.p.meas α)
    (hag : Agree 47 T.p.meas T'.p.meas) {X : Lp (Hk κ) ⊤ q.meas}
    (hX : ∀ᵐ z ∂q.meas, X z = z ∧ ‖z‖ ≤ L) (hXL : ‖X‖ ≤ L)
    (hsm : ∀ᵐ z ∂q.meas, ‖bk z‖ ≤ 3 / 2 * δ) {x : Hk κ} (hx : ‖x‖ ≤ L)
    (hxs : ‖bk x‖ ≤ 3 / 2 * δ) (ε : Coeff) (hε : ε.1 = t⁻¹) :
    ‖condMean ε q T.p x - condMean ε q T'.p x‖
      ≤ t⁻¹ * (2 * ((1 + 2 ^ 48) * 2 ^ 48
        * (∑ k ∈ range 49, 4 * t ^ 49 * (3 * (L + 3)) ^ Ec a C₁ (k + 1)) * δ ^ 47)) := by
  -- the block part of the source
  set Z : Lp (Hk κ) ⊤ q.meas := δ⁻¹ • (Pb.compLp X) with hZ
  set X0 : Lp (Hk κ) ⊤ q.meas := X - Pb.compLp X with hX0
  have eZ : ∀ᵐ z ∂q.meas, Z z = δ⁻¹ • Pb z := by
    filter_upwards [Lp.coeFn_smul δ⁻¹ (Pb.compLp X), Pb.coeFn_compLp X, hX] with z h1 h2 h3
    rw [hZ, h1, Pi.smul_apply, h2, h3.1]
  have eX0 : ∀ᵐ z ∂q.meas, X0 z = z - Pb z := by
    filter_upwards [Lp.coeFn_sub X (Pb.compLp X), Pb.coeFn_compLp X, hX] with z h1 h2 h3
    rw [hX0, h1, Pi.sub_apply, h2, h3.1]
  have nZae : ∀ᵐ z ∂q.meas, ‖Z z‖ ≤ 3 / 2 := by
    filter_upwards [eZ, hsm] with z h1 h2
    rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, norm_Pb, inv_mul_le_iff₀ hδ]
    linarith
  have nZ : ‖Z‖ ≤ 3 / 2 := norm_le_of_ae (by norm_num) nZae
  have nX0 : ‖X0‖ ≤ L := by
    refine norm_le_of_ae (by linarith) ?_
    filter_upwards [eX0, hX] with z h1 h2
    rw [h1]; exact (norm_sub_Pb_le z).trans h2.2
  set A : Split q.meas κ :=
    { X0 := X0
      Z := Z
      R := L + 3
      one_le := by linarith
      X0_le := nX0.trans (by linarith)
      Z_le := nZ.trans (by linarith)
      bk_X0 := by
        filter_upwards [eX0] with z h
        rw [h, bk_sub_Pb]
      lc_Z := by
        filter_upwards [eZ] with z h
        rw [h]
        simp [lc] } with hA
  have nZX : ‖Z‖ ≤ 2 := nZ.trans (by norm_num)
  -- the centre of the neighbourhood
  set Xm : Lp (Hk κ) ⊤ q.meas := X0 + (δ / 2) • Z with hXm
  have nXm : ‖Xm‖ ≤ L := by
    refine norm_le_of_ae (by linarith) ?_
    filter_upwards [A.Y_ae (δ / 2), eX0, eZ, hX] with z h1 h2 h3 h4
    have e : (Xm : Hk κ → Hk κ) z = Mx (1 / 2) z := by
      change (A.Y (δ / 2) : Hk κ → Hk κ) z = _
      rw [h1]
      change X0 z + (δ / 2) • Z z = _
      rw [h2, h3, smul_smul, Mx_apply, add_comm, show δ / 2 * δ⁻¹ = 1 / 2 by
        field_simp]
    rw [e]
    exact (norm_Mx_le (by norm_num) (by norm_num) z).trans h4.2
  set d : Data q.meas (Hk κ) := ⟨L, hL, Xm, nXm⟩ with hd
  have hb : t < (Qc T d).beta1 := small_c (d := d) (T := T) hs
  have hb' : t < (Qc T' d).beta1 := small_c (d := d) (T := T') hs
  have hbd : t < d.beta := hb.trans_le (Qc T d).beta1_le
  have Ymem : ∀ s ∈ Icc 0 δ, A.Y s ∈ ball d.X 1 := by
    intro s hs
    have e : A.Y s - d.X = (s - δ / 2) • Z := by
      change (X0 + s • Z) - (X0 + (δ / 2) • Z) = _
      rw [sub_smul]; abel
    rw [mem_ball_iff_norm, e, norm_smul, Real.norm_eq_abs]
    have h1 : |s - δ / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (mul_le_mul h1 nZ (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)
  have Yδ : A.Y δ = X := by
    change X0 + δ • Z = X
    rw [hZ, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, hX0, sub_add_cancel]
  -- the difference of the two potentials `U`
  obtain ⟨K, K0, hK⟩ := A.U_close t d ht hbd hδ1 Ymem T.p.meas T'.p.meas (expM T) (expM T') hag
  set C := d.M ^ mc0 a C₁ * (2 * K) with hC
  have M1 : 1 ≤ d.M := by linarith [d.two_le_M]
  have C0 : 0 ≤ C := mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
  have Wb : ∀ (v : Lp ℝ ⊤ q.meas), ‖v‖ < 2 → ∀ (e y0 : Hk κ), lc e = 0 → ‖e‖ ≤ L + 3 →
      bk y0 = 0 → (∀ s ∈ Icc 0 δ, ‖s • e + y0‖ < L + 1) → ∀ s, 0 < s → s ≤ δ →
      |(Qc T d).W ((t, A.Y s, v), s • e + y0) - (Qc T' d).W ((t, A.Y s, v), s • e + y0)|
        ≤ C * s ^ 48 := by
    intro v hv e y0 he heR h0 hlab s s0 sδ
    have zero : ∀ s' ∈ Icc 0 δ, ‖s' • (0 : Hk κ) + 0‖ < d.L + 1 := fun s' _ => by
      rw [smul_zero, add_zero, norm_zero]
      change (0 : ℝ) < L + 1
      linarith
    have bk0 : bk (0 : Hk κ) = 0 := by ext i; simp [bk]
    have h1 := hK v e y0 hv he heR h0 hlab s s0 sδ
    have h2 := hK v 0 0 hv rfl (by rw [norm_zero]; change (0 : ℝ) ≤ L + 3; linarith) bk0 zero
      s s0 sδ
    rw [smul_zero, add_zero] at h2
    have mem : ∀ y : Hk κ, ‖y‖ < L + 1 → (((t, A.Y s, v), y) : SGF.Pot.Z q.meas (Hk κ) × Hk κ)
        ∈ d.dom := by
      intro y hy
      refine ⟨?_, Ymem s ⟨s0.le, sδ⟩, mem_ball_zero_iff.2 hv, mem_ball_zero_iff.2 hy⟩
      rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.le]
      exact hbd
    refine (abs_W_sub d T T' (mem _ (hlab s ⟨s0.le, sδ⟩))
      (mem 0 (by rw [norm_zero]; linarith)) h1 h2).trans_eq ?_
    rw [hC]; ring
  -- the fixed points
  have lab : ∀ᵐ z ∂q.meas, (∀ s ∈ Icc 0 δ, ‖s • Z z + X0 z‖ < L + 1) := by
    filter_upwards [eX0, eZ, hX] with z h1 h2 h3
    intro s hs'
    have e : s • Z z + X0 z = Mx (s / δ) z := by
      rw [h1, h2, smul_smul, Mx_apply, div_eq_mul_inv]
    rw [e]
    have le : s / δ ≤ 1 := (div_le_one hδ).2 hs'.2
    exact ((norm_Mx_le (div_nonneg hs'.1 hδ.le) le z).trans h3.2).trans_lt (by linarith)
  set ξ0 : Hk κ := δ⁻¹ • Pb x + (x - Pb x) with hξ0
  have Pbξ0 : Pb ξ0 = δ⁻¹ • Pb x := by
    rw [hξ0, map_add, map_smul, map_sub, Pb_Pb, sub_self, add_zero]
  have nPx : ‖δ⁻¹ • Pb x‖ ≤ 3 / 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, norm_Pb, inv_mul_le_iff₀ hδ]
    linarith
  have nξ0 : ‖ξ0‖ < L + 1 := by
    have h := inner_split ξ0 ξ0
    have h' := inner_split x x
    have b : bk ξ0 = bk (δ⁻¹ • Pb x) := by rw [← Pbξ0, bk_Pb]
    have l : lc ξ0 = lc x := by
      rw [hξ0]; simp [lc]
    have nb : ‖bk ξ0‖ ≤ 3 / 2 := by
      rw [b]; exact (norm_bk_le _).trans nPx
    have nl : |lc x| ≤ L := (abs_lc_le x).trans hx
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, l] at h
    have h1 : ‖bk ξ0‖ ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nb 2
    have h2 : lc x * lc x ≤ L * L := by
      have := mul_le_mul nl nl (abs_nonneg _) (by linarith : (0 : ℝ) ≤ L)
      rwa [abs_mul_abs_self] at this
    nlinarith [norm_nonneg ξ0]
  have Mξ : Mx δ ξ0 = x := by
    have e : ξ0 - Pb ξ0 = x - Pb x := by
      rw [Pbξ0, hξ0, add_sub_cancel_left]
    rw [Mx_apply, e, Pbξ0, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel]
  have path : ∀ s ∈ Icc 0 δ, (X0 + s • Z, Mx s ξ0) ∈ dom2 d := by
    intro s hs'
    refine ⟨Ymem s hs', mem_ball_zero_iff.2 ?_⟩
    exact (norm_Mx_le hs'.1 (hs'.2.trans hδ1) ξ0).trans_lt nξ0
  have hO : ∃ r > (0 : ℝ), ∀ ξ ∈ ball ξ0 r,
      (fun s : ℝ => Dlt d T T' t (X0 + s • Z, Mx s ξ)) =O[𝓝[>] 0] fun s => s ^ 48 := by
    refine ⟨min 1 (L + 1 - ‖ξ0‖), lt_min one_pos (by linarith), fun ξ hξ => ?_⟩
    rw [mem_ball_iff_norm] at hξ
    have nξ : ‖ξ‖ < L + 1 := by
      have h1 := norm_sub_norm_le ξ ξ0
      have h2 := hξ.trans_le (min_le_right _ _)
      linarith
    have nPξ : ‖Pb ξ‖ ≤ L + 3 := by
      have h1 := norm_sub_norm_le (Pb ξ) (Pb ξ0)
      rw [← map_sub] at h1
      have h2 := (norm_Pb_le (ξ - ξ0)).trans (hξ.le.trans (min_le_left _ _))
      have h3 : ‖Pb ξ0‖ ≤ 3 / 2 := Pbξ0 ▸ nPx
      linarith
    have lv : ∀ s ∈ Icc 0 δ, ‖s • Pb ξ + (ξ - Pb ξ)‖ < L + 1 := fun s hs' =>
      (norm_Mx_le hs'.1 (hs'.2.trans hδ1) ξ).trans_lt nξ
    set C2 := d.M ^ KW (Kc0 a C₁) (mc0 a C₁) 1 * (2 * C) + C with hC2
    refine IsBigO.of_bound C2 ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs'
    have s0 := hs'.1
    have sδ := hs'.2.le
    have hp : (t, A.Y s) ∈ (Qc T d).S1 :=
      ⟨⟨by linarith [(Qc T d).beta1_pos], hb⟩, Ymem s ⟨s0.le, sδ⟩⟩
    have hp' : (t, A.Y s) ∈ (Qc T' d).S1 :=
      ⟨⟨by linarith [(Qc T' d).beta1_pos], hb'⟩, Ymem s ⟨s0.le, sδ⟩⟩
    set v := (Qc T d).v (t, A.Y s) with hv
    set v' := (Qc T' d).v (t, A.Y s) with hv'
    have vs := (Qc T d).v_spec hp
    have vs' := (Qc T' d).v_spec hp'
    rw [← hv] at vs
    rw [← hv'] at vs'
    have mb : v ∈ closedBall (0 : Lp ℝ ⊤ q.meas) 1 :=
      mem_closedBall_zero_iff.2 (vs.1.trans (by norm_num))
    have mb' : v' ∈ closedBall (0 : Lp ℝ ⊤ q.meas) 1 :=
      mem_closedBall_zero_iff.2 (vs'.1.trans (by norm_num))
    have v2 : ‖v‖ < 2 := vs.1.trans_lt (by norm_num)
    have v2' : ‖v'‖ < 2 := vs'.1.trans_lt (by norm_num)
    -- the two maps at the second fixed point
    have TT : ‖(Qc T d).Tm ((t, A.Y s), v') - (Qc T' d).Tm ((t, A.Y s), v')‖ ≤ C * s ^ 48 := by
      have mz : assoc ((t, A.Y s), v') ∈ d.domZ := (Qc T d).mem_domZ hp v2'
      have f1 : (Qc T d).T (assoc ((t, A.Y s), v')) =ᵐ[q.meas]
          fun w => (Qc T d).W (assoc ((t, A.Y s), v'), (A.Y s : Hk κ → Hk κ) w) :=
        (comp_pack (Qc T d).W_smooth (Qc T d).W_Bd).2.2 _ mz
      have f2 : (Qc T' d).T (assoc ((t, A.Y s), v')) =ᵐ[q.meas]
          fun w => (Qc T' d).W (assoc ((t, A.Y s), v'), (A.Y s : Hk κ → Hk κ) w) :=
        (comp_pack (Qc T' d).W_smooth (Qc T' d).W_Bd).2.2 _ mz
      refine norm_le_of_ae (mul_nonneg C0 (pow_nonneg s0.le _)) ?_
      have lc_Z := A.lc_Z
      have bk_X0 := A.bk_X0
      filter_upwards [Lp.coeFn_sub ((Qc T d).Tm ((t, A.Y s), v'))
        ((Qc T' d).Tm ((t, A.Y s), v')), f1, f2, A.Y_ae s, lc_Z, bk_X0, lab, nZae]
        with w h0 h1 h2 h3 h4 h5 h6 h7
      rw [h0, Pi.sub_apply]
      unfold Kern.Tm
      rw [h1, h2, h3, add_comm]
      exact Wb v' v2' _ _ h4 (h7.trans (by linarith)) h5 h6 s s0 sδ
    have vv : ‖v - v'‖ ≤ 2 * (C * s ^ 48) := by
      have h1 := (Qc T d).lip hp mb' mb
      have e : v - v' = ((Qc T d).Tm ((t, A.Y s), v) - (Qc T d).Tm ((t, A.Y s), v'))
          + ((Qc T d).Tm ((t, A.Y s), v') - (Qc T' d).Tm ((t, A.Y s), v')) := by
        rw [sub_add_sub_cancel, ← vs.2, ← vs'.2]
      have h2 := (norm_add_le _ _).trans (add_le_add h1 TT)
      rw [← e] at h2
      linarith
    have mem : ∀ u : Lp ℝ ⊤ q.meas, ‖u‖ < 2 →
        (((t, A.Y s, u), Mx s ξ) : SGF.Pot.Z q.meas (Hk κ) × Hk κ) ∈ d.dom := by
      intro u hu
      refine ⟨?_, Ymem s ⟨s0.le, sδ⟩, mem_ball_zero_iff.2 hu, mem_ball_zero_iff.2 (lv s ⟨s0.le, sδ⟩)⟩
      rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.le]
      exact hbd
    have lipW : |(Qc T d).W ((t, A.Y s, v), Mx s ξ) - (Qc T d).W ((t, A.Y s, v'), Mx s ξ)|
        ≤ d.M ^ KW (Kc0 a C₁) (mc0 a C₁) 1 * ‖v - v'‖ := by
      set S : Set (Lp ℝ ⊤ q.meas) := ball 0 2 with hS
      set f : Lp ℝ ⊤ q.meas → SGF.Pot.Z q.meas (Hk κ) × Hk κ :=
        fun u => ((t, A.Y s, u), Mx s ξ) with hf
      have df : ∀ u : Lp ℝ ⊤ q.meas, HasFDerivAt f
          (((0 : Lp ℝ ⊤ q.meas →L[ℝ] ℝ).prod ((0 : Lp ℝ ⊤ q.meas →L[ℝ] Lp (Hk κ) ⊤ q.meas).prod
            (ContinuousLinearMap.id ℝ _))).prod 0) u := fun u =>
        ((hasFDerivAt_const t u).prodMk ((hasFDerivAt_const (A.Y s) u).prodMk
          (hasFDerivAt_id u))).prodMk (hasFDerivAt_const (Mx s ξ) u)
      have dW : ∀ u ∈ S, DifferentiableAt ℝ (Qc T d).W (f u) := fun u hu => by
        have c1 : ContDiffAt ℝ ∞ (Qc T d).W (f u) := (Qc T d).W_smooth.contDiffAt
          (d.isOpen_dom.mem_nhds (mem u (mem_ball_zero_iff.1 hu)))
        exact c1.differentiableAt (by simp)
      have der : ∀ u ∈ S, HasFDerivAt ((Qc T d).W ∘ f) (fderiv ℝ (Qc T d).W (f u) ∘SL
          (((0 : Lp ℝ ⊤ q.meas →L[ℝ] ℝ).prod ((0 : Lp ℝ ⊤ q.meas →L[ℝ] Lp (Hk κ) ⊤ q.meas).prod
            (ContinuousLinearMap.id ℝ _))).prod 0)) u := fun u hu =>
        (dW u hu).hasFDerivAt.comp u (df u)
      have bound : ∀ u ∈ S, ‖fderiv ℝ ((Qc T d).W ∘ f) u‖ ≤ d.M ^ KW (Kc0 a C₁) (mc0 a C₁) 1 := by
        intro u hu
        rw [(der u hu).fderiv]
        have h1 := (Qc T d).W_Bd (f u) (mem u (mem_ball_zero_iff.1 hu)) 1
        rw [norm_iteratedFDeriv_one] at h1
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h1
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
        rw [one_mul]
        simp [Prod.norm_def]
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := S)
        (f := (Qc T d).W ∘ f) (fun u hu => (der u hu).differentiableAt) bound (convex_ball _ _)
        (mem_ball_zero_iff.2 v2') (mem_ball_zero_iff.2 v2)
      exact h
    have WW : |(Qc T d).W ((t, A.Y s, v'), Mx s ξ) - (Qc T' d).W ((t, A.Y s, v'), Mx s ξ)|
        ≤ C * s ^ 48 := by
      have bkx : bk (ξ - Pb ξ) = 0 := bk_sub_Pb ξ
      exact Wb v' v2' (Pb ξ) (ξ - Pb ξ) (lc_Pb ξ) nPξ bkx lv s s0 sδ
    have eD : Dlt d T T' t (X0 + s • Z, Mx s ξ)
        = (Qc T d).W ((t, A.Y s, v), Mx s ξ) - (Qc T' d).W ((t, A.Y s, v'), Mx s ξ) := rfl
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg s0.le _), eD]
    refine (abs_sub_le _ ((Qc T d).W ((t, A.Y s, v'), Mx s ξ)) _).trans ?_
    have h1 := lipW.trans (mul_le_mul_of_nonneg_left vv (pow_nonneg (by linarith) _))
    refine (add_le_add h1 WW).trans_eq ?_
    rw [hC2]; ring
  -- conclusion
  set Eb : ℕ → ℝ := fun m => 4 * t ^ 49 * d.M ^ Ec a C₁ m with hEb
  set B := (1 + 2 ^ 48) * 2 ^ 48 * (∑ k ∈ range 49, Eb (k + 1)) with hB
  have B0 : 0 ≤ B := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.le _))
      (pow_nonneg (by linarith) _)
  have dir : ∀ η : Hk κ, ‖Pb η‖ ≤ 1 → ‖η - Pb η‖ ≤ 1 →
      |fderiv ℝ (Dlt d T T' t) (X, x) (0, Mx δ η)| ≤ B * δ ^ 48 := by
    intro η h1 h2
    have h := path_bound (D := dom2 d) isOpen_dom2 (Dlt_smooth ht hb hb') X0 Z nZX ξ0
      (by rw [Pbξ0]; exact nPx.trans (by norm_num)) hδ hδ1 path (Eb := Eb)
      (fun m z hz => Dlt_bound ht ht1 hb hb' hm m hz) hO η h1 h2
    rw [Mξ, show X0 + δ • Z = X from Yδ] at h
    exact h
  have Xmem : X ∈ ball d.X 1 := Yδ ▸ Ymem δ ⟨hδ.le, le_rfl⟩
  have hmap := map_var q (X := X) (hX.mono fun z h => h.1)
  have each : ∀ u : Hk κ, ‖u‖ ≤ 1 →
      |fderiv ℝ (Dlt d T T' t) (X, x) (0, u)| ≤ 2 * (B * δ ^ 47) := by
    intro u hu
    have h1 := dir (Pb u) (by rw [Pb_Pb]; exact (norm_Pb_le u).trans hu)
      (by rw [Pb_Pb, sub_self, norm_zero]; norm_num)
    have P0 : Pb (u - Pb u) = 0 := by rw [map_sub, Pb_Pb, sub_self]
    have h2 := dir (u - Pb u) (by rw [P0, norm_zero]; norm_num)
      (by rw [P0, sub_zero]; exact (norm_sub_Pb_le u).trans hu)
    rw [Mx_Pb] at h1
    rw [Mx_sub_Pb] at h2
    have e1 : (((0 : Lp (Hk κ) ⊤ q.meas), δ • Pb u)) = δ • ((0 : Lp (Hk κ) ⊤ q.meas), Pb u) := by
      rw [Prod.smul_mk, smul_zero]
    rw [e1, map_smul, smul_eq_mul, abs_mul, abs_of_pos hδ, show B * δ ^ 48 = δ * (B * δ ^ 47) by
      ring] at h1
    have h3 := le_of_mul_le_mul_left h1 hδ
    have h4 : B * δ ^ 48 ≤ B * δ ^ 47 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ.le hδ1 (by omega)) B0
    have e : ((0 : Lp (Hk κ) ⊤ q.meas), u) = (0, Pb u) + (0, u - Pb u) := by
      rw [Prod.mk_add_mk, add_zero, add_sub_cancel]
    rw [e, map_add, two_mul]
    exact (abs_add_le _ _).trans (add_le_add h3 (h2.trans h4))
  have xL : ‖x‖ < d.L + 1 := hx.trans_lt (lt_add_one L)
  refine norm_le_of_inner_le (mul_nonneg (inv_nonneg.2 ht.le)
    (mul_nonneg zero_le_two (mul_nonneg B0 (pow_nonneg hδ.le _)))) fun u hu => ?_
  rw [cond_diff d T T' ht hb hb' ε hε Xmem hmap xL u]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (each u hu)) (inv_nonneg.2 ht.le)

end SGF.Change
