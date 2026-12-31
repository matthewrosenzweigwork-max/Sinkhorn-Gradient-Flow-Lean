module
public import SinkhornGradientFlow.Independent.ChangeClose
public import SinkhornGradientFlow.Independent.ChangeVanish
public import SinkhornGradientFlow.Independent.ChangeMoments
public import SinkhornGradientFlow.Independent.ExpansionEnergy
public import SinkhornGradientFlow.Independent.ExpansionBound

/-!
# Lemma C.3: the difference of the two potentials
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Metric SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
open Finset (range)
noncomputable section
namespace SGF.Change

open SGF.Pot SGF.Bnd SGF.Fml SGF.Mom SGF.Partial SGF.Ident

variable {κ : Type} [Fintype κ]

/-- the potential exponent of a derivative of order `m` -/
def Ec (a C₁ : ℝ) (m : ℕ) : ℕ :=
  Kw (Kc0 a C₁) (mc0 a C₁) (m + 49) + Kw (Kc0 a C₁) (mc0 a C₁) (m + 50)

variable {a C₁ : ℝ}

lemma expM (T : Target (κ ⊕ Unit) a C₁) : ExpM T.p.meas := fun m =>
  (SGF.Pot.exp_moment T.ha T.int T.le m).1

section delta

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (d : Data P (Hk κ)) (T T' : Target (κ ⊕ Unit) a C₁) (t : ℝ)

/-- the difference of the two potentials -/
def Dlt (z : Lp (Hk κ) ⊤ P × Hk κ) : ℝ := (Qc T d).w (t, z) - (Qc T' d).w (t, z)

variable {d T T' t}

lemma w_slice (hb : t < (Qc T d).beta1) (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun z => (Qc T d).w (t, z)) (dom2 d) := by
  refine (Qc T d).w_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ?_
  exact ⟨⟨by linarith [(Qc T d).beta1_pos], hb⟩, hz⟩

lemma Dlt_smooth (ht : 0 < t) (hb : t < (Qc T d).beta1) (hb' : t < (Qc T' d).beta1) :
    ContDiffOn ℝ ∞ (Dlt d T T' t) (dom2 d) :=
  (w_slice hb ht).sub (w_slice hb' ht)

/-- derivatives of `db 49 w (0, ·)` -/
lemma sect_bound (T : Target (κ ⊕ Unit) a C₁) (m : ℕ) {z} (hz : z ∈ dom2 d) :
    ContDiffOn ℝ ∞ (fun z => db 49 (Qc T d).w (0, z)) (dom2 d) ∧
    ‖iteratedFDeriv ℝ m (fun z => db 49 (Qc T d).w (0, z)) z‖
      ≤ d.M ^ Kw (Kc0 a C₁) (mc0 a C₁) (m + 49) := by
  set Q := Qc T d with hQ
  have O : IsOpen (Ioo (-Q.beta1) Q.beta1 ×ˢ dom2 d) := isOpen_Ioo.prod isOpen_dom2
  have z0 : (0 : ℝ) ∈ Ioo (-Q.beta1) Q.beta1 := ⟨by linarith [Q.beta1_pos], Q.beta1_pos⟩
  have cd : ContDiffOn ℝ ∞ (db 49 Q.w) (Ioo (-Q.beta1) Q.beta1 ×ˢ dom2 d) :=
    db_contDiffOn isOpen_dom2 Q.w_smooth 49
  refine ⟨cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨z0, hz⟩, ?_⟩
  set L := ContinuousLinearMap.inr ℝ ℝ (Lp (Hk κ) ⊤ P × Hk κ) with hL
  have nL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    simp [hL, Prod.norm_def]
  have e : ∀ y, L y + 0 = ((0 : ℝ), y) := fun y => by rw [add_zero]; rfl
  have mem : L z + 0 ∈ Ioo (-Q.beta1) Q.beta1 ×ˢ dom2 d := by rw [e]; exact ⟨z0, hz⟩
  have h := SGF.Pot.norm_iFD_affine L nL (0 : ℝ × (Lp (Hk κ) ⊤ P × Hk κ)) O cd mem m
  simp only [e] at h
  refine h.trans ?_
  refine (norm_db_le (β := Q.beta1) isOpen_dom2 Q.w_smooth 49 m
    (y := ((0 : ℝ), z)) ⟨z0, hz⟩).trans ?_
  have hb := Q.w_Bd ((0 : ℝ), z) ⟨z0, hz⟩ (m + 49)
  exact hb

/-- **Bounds on the derivatives of the difference of the potentials.** -/
lemma Dlt_bound [DecidableEq κ] (ht : 0 < t) (ht1 : t ≤ 1) (hb : t < (Qc T d).beta1)
    (hb' : t < (Qc T' d).beta1)
    (hm : ∀ α : (κ ⊕ Unit) →₀ ℕ, α.degree ≤ 48 → rawMoment T.p.meas α = rawMoment T'.p.meas α)
    (m : ℕ) {z} (hz : z ∈ dom2 d) :
    ‖iteratedFDeriv ℝ m (Dlt d T T' t) z‖ ≤ 4 * t ^ 49 * d.M ^ Ec a C₁ m := by
  set D := fun (S : Target (κ ⊕ Unit) a C₁) z => db 49 (Qc S d).w (0, z) with hD
  set R := fun (S : Target (κ ⊕ Unit) a C₁) z => Rtay (Qc S d).w t z with hR
  -- the Taylor coefficients of order at most `48` agree
  have low : ∀ z ∈ dom2 d, ∀ n < 49,
      db n (Qc T d).w (0, z) = db n (Qc T' d).w (0, z) := by
    intro z hz n hn
    obtain ⟨Y, x⟩ := z
    have hY : Y ∈ ball d.X 1 := hz.1
    have hx : ‖x‖ < d.L + 1 := mem_ball_zero_iff.1 hz.2
    have s : Setting (Qc T d) Y T.p.meas := setting_cross (d := d) T.ha T.int T.le hY
    have s' : Setting (Qc T' d) Y T'.p.meas := setting_cross (d := d) T'.ha T'.int T'.le hY
    rw [db_w s hx (by omega), db_w s' hx (by omega)]
    have q1 : IsProbabilityMeasure (P.map Y) := law_prob Y
    have e := coeff_Wf_congr (P.map Y) T.p.meas T'.p.meas n fun α hα => hm α (by omega)
    unfold Wform
    rw [e]
  set F := fun z => (t ^ 49 / (49 ! : ℝ)) • (D T z - D T' z) with hF
  set G := fun z => (1 : ℝ) • (R T z - R T' z) with hG
  have eq : EqOn (Dlt d T T' t) (F + G) (dom2 d) := by
    intro z hz
    have s : ∑ n ∈ range 50, (t ^ n / (n ! : ℝ)) • db n (Qc T d).w (0, z)
        - ∑ n ∈ range 50, (t ^ n / (n ! : ℝ)) • db n (Qc T' d).w (0, z)
        = (t ^ 49 / (49 ! : ℝ)) • (D T z - D T' z) := by
      rw [Finset.sum_range_succ _ 49, Finset.sum_range_succ _ 49,
        Finset.sum_congr rfl fun n hn => by rw [low z hz n (Finset.mem_range.1 hn)], smul_sub]
      simp only [hD]
      ring
    simp only [Dlt, Pi.add_apply, hF, hG, hR, Rtay, one_smul]
    linear_combination s
  have O : IsOpen (dom2 d) := isOpen_dom2
  have cD : ∀ S, ContDiffOn ℝ ∞ (D S) (dom2 d) := fun S => (sect_bound S m hz).1
  have cR : ∀ (S : Target (κ ⊕ Unit) a C₁), t < (Qc S d).beta1 →
      ContDiffOn ℝ ∞ (R S) (dom2 d) := fun S h => (Rtay_w ht h).1
  have cF : ContDiffOn ℝ ∞ F (dom2 d) := ((cD T).sub (cD T')).const_smul _
  have cG : ContDiffOn ℝ ∞ G (dom2 d) := ((cR T hb).sub (cR T' hb')).const_smul _
  have le : (m : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have e1 : iteratedFDeriv ℝ m (Dlt d T T' t) z = iteratedFDeriv ℝ m (F + G) z :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ (eq.eventuallyEq_of_mem (O.mem_nhds hz)) m).eq_of_nhds
  rw [e1, iteratedFDeriv_add_apply ((cF.contDiffAt (O.mem_nhds hz)).of_le le)
    ((cG.contDiffAt (O.mem_nhds hz)).of_le le)]
  refine (norm_add_le _ _).trans ?_
  have hF1 := diff_bound O (cD T) (cD T') hz (t ^ 49 / (49 ! : ℝ)) m
    (sect_bound T m hz).2 (sect_bound T' m hz).2
  have hG1 := diff_bound O (cR T hb) (cR T' hb') hz (1 : ℝ) m
    ((Rtay_w ht hb).2 m z hz) ((Rtay_w ht hb').2 m z hz)
  refine (add_le_add hF1 hG1).trans ?_
  have M1 : 1 ≤ d.M := by linarith [d.two_le_M]
  set M := d.M ^ Ec a C₁ m with hM
  have h1 : d.M ^ Kw (Kc0 a C₁) (mc0 a C₁) (m + 49) ≤ M :=
    pow_le_pow_right₀ M1 (Nat.le_add_right _ _)
  have h2 : d.M ^ Kw (Kc0 a C₁) (mc0 a C₁) (m + 50) ≤ M :=
    pow_le_pow_right₀ M1 (Nat.le_add_left _ _)
  have M0 : 0 ≤ M := pow_nonneg (by linarith) _
  have c : ‖t ^ 49 / (49 ! : ℝ)‖ ≤ t ^ 49 := by
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg ht.le _) (Nat.cast_nonneg _))]
    exact div_le_self (pow_nonneg ht.le _) (by exact_mod_cast Nat.factorial_pos 49)
  rw [norm_one, one_mul, show (Qc T d).K = Kc0 a C₁ from rfl, show (Qc T d).m = mc0 a C₁ from rfl,
    show (Qc T' d).K = Kc0 a C₁ from rfl, show (Qc T' d).m = mc0 a C₁ from rfl]
  have p1 : ‖t ^ 49 / (49 ! : ℝ)‖ * (d.M ^ Kw (Kc0 a C₁) (mc0 a C₁) (m + 49)
      + d.M ^ Kw (Kc0 a C₁) (mc0 a C₁) (m + 49)) ≤ t ^ 49 * (M + M) :=
    mul_le_mul c (add_le_add h1 h1) (add_nonneg (pow_nonneg (by linarith) _)
      (pow_nonneg (by linarith) _)) (pow_nonneg ht.le _)
  have p2 : t ^ 50 * d.M ^ Kw (Kc0 a C₁) (mc0 a C₁) (m + 50)
      + t ^ 50 * d.M ^ Kw (Kc0 a C₁) (mc0 a C₁) (m + 50) ≤ t ^ 49 * M + t ^ 49 * M := by
    have h3 : t ^ 50 ≤ t ^ 49 := pow_le_pow_of_le_one ht.le ht1 (by omega)
    have h4 := mul_le_mul h3 h2 (pow_nonneg (by linarith) _) (pow_nonneg ht.le _)
    exact add_le_add h4 h4
  refine (add_le_add p1 p2).trans_eq ?_
  ring

end delta

/-! ### the realisation of the source and the gradient -/

/-- the source is the law of a bounded variable -/
lemma exists_var (q : PTwo (Hk κ)) {L : ℝ} (hL : 0 ≤ L) (hq : ∀ z ∈ q.meas.support, ‖z‖ ≤ L) :
    ∃ X : Lp (Hk κ) ⊤ q.meas, (∀ᵐ z ∂q.meas, X z = z ∧ ‖z‖ ≤ L) ∧ ‖X‖ ≤ L := by
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure (Hk κ)).2
  have le : ∀ᵐ z ∂q.meas, ‖z‖ ≤ L := by
    filter_upwards [Measure.support_mem_ae (μ := q.meas)] with z hz using hq z hz
  have h : MemLp (fun z : Hk κ => z) ⊤ q.meas :=
    memLp_top_of_bound measurable_id.aestronglyMeasurable L le
  have e : ∀ᵐ z ∂q.meas, h.toLp (fun z => z) z = z ∧ ‖z‖ ≤ L := by
    filter_upwards [h.coeFn_toLp, le] with z h1 h2 using ⟨h1, h2⟩
  refine ⟨h.toLp _, e, norm_le_of_ae hL ?_⟩
  filter_upwards [e] with z hz
  rw [hz.1]; exact hz.2

lemma map_var (q : PTwo (Hk κ)) {X : Lp (Hk κ) ⊤ q.meas} (h : ∀ᵐ z ∂q.meas, X z = z) :
    q.meas.map X = q.meas :=
  (Measure.map_congr (g := id) h).trans Measure.map_id

/-- the difference of the barycentric maps is a derivative of the difference of the potentials -/
lemma cond_diff {q : PTwo (Hk κ)} [IsProbabilityMeasure q.meas] (d : Data q.meas (Hk κ))
    (T T' : Target (κ ⊕ Unit) a C₁) {t : ℝ} (ht : 0 < t) (hb : t < (Qc T d).beta1)
    (hb' : t < (Qc T' d).beta1) (ε : Coeff) (hε : ε.1 = t⁻¹) {X : Lp (Hk κ) ⊤ q.meas}
    (hX : X ∈ ball d.X 1) (hmap : q.meas.map X = q.meas) {x : Hk κ} (hx : ‖x‖ < d.L + 1)
    (u : Hk κ) :
    ⟪condMean ε q T.p x - condMean ε q T'.p x, u⟫
      = t⁻¹ * fderiv ℝ (Dlt d T T' t) (X, x) (0, u) := by
  have key : ∀ (S : Target (κ ⊕ Unit) a C₁), t < (Qc S d).beta1 →
      (∀ x' ∈ ball (0 : Hk κ) (d.L + 1), logPartition ε q S.p x' = (Qc S d).w (t, (X, x'))) ∧
      HasFDerivAt (logPartition ε q S.p)
        (InnerProductSpace.toDual ℝ (Hk κ) (t • condMean ε q S.p x)) x := by
    intro S hS
    refine ⟨fun x' hx' => ?_, ?_⟩
    · have s : Setting (Qc S d) X S.p.meas := setting_cross (d := d) S.ha S.int S.le hX
      exact logPartition_eq_w s ε ht hS hε q S.p hmap.symm rfl (mem_ball_zero_iff.1 hx')
    · have h := (logPartition_smooth_grad ε q S.p (Or.inl ⟨a, S.ha, S.int⟩)).2 x
      rw [hε, inv_inv] at h
      exact h.hasFDerivAt
  have hx' : x ∈ ball (0 : Hk κ) (d.L + 1) := mem_ball_zero_iff.2 hx
  have d1 := (key T hb).2.sub (key T' hb').2
  have z : (X, x) ∈ dom2 d := ⟨hX, hx'⟩
  have cD : DifferentiableAt ℝ (Dlt d T T' t) (X, x) := by
    have c1 : ContDiffAt ℝ ∞ (Dlt d T T' t) (X, x) :=
      (Dlt_smooth ht hb hb').contDiffAt (isOpen_dom2.mem_nhds z)
    exact c1.differentiableAt (by simp)
  have d2 : HasFDerivAt (fun x' => Dlt d T T' t (X, x'))
      (fderiv ℝ (Dlt d T T' t) (X, x) ∘SL
        ContinuousLinearMap.inr ℝ (Lp (Hk κ) ⊤ q.meas) (Hk κ)) x :=
    cD.hasFDerivAt.comp x (hasFDerivAt_prodMk_right X x)
  have ev : (logPartition ε q T.p - logPartition ε q T'.p)
      =ᶠ[𝓝 x] fun x' => Dlt d T T' t (X, x') := by
    filter_upwards [isOpen_ball.mem_nhds hx'] with x' h
    rw [Pi.sub_apply, (key T hb).1 x' h, (key T' hb').1 x' h]
    rfl
  have h := DFunLike.congr_fun (d1.unique (d2.congr_of_eventuallyEq ev)) u
  rw [_root_.sub_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, ← inner_sub_left, ← smul_sub,
    real_inner_smul_left] at h
  have h' : t * ⟪condMean ε q T.p x - condMean ε q T'.p x, u⟫
      = fderiv ℝ (Dlt d T T' t) (X, x) (0, u) := h
  rw [← h', inv_mul_cancel_left₀ ht.ne']

lemma norm_le_of_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : H}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ u : H, ‖u‖ ≤ 1 → ⟪v, u⟫ ≤ C) : ‖v‖ ≤ C := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using hC
  have n : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h1 := h (‖v‖⁻¹ • v) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n])
  rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ n] at h1

end SGF.Change
