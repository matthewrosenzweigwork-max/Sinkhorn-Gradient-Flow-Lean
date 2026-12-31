module

public import SinkhornGradientFlow.Independent.ArrayBlock

/-! # Lemma `ng:lem:code-array` (line 15969), part 3: the block targets

For an array with the properties of parts 1 and 2 whose moments up to degree `32` are close to those
of the standard Gaussian, the densities `γ (1 + h_t)` form a block family and the block velocity is
flat. -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TauCeti Finset
open scoped ContDiff RealInnerProductSpace ENNReal Matrix

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {x : Fin n → EuclideanSpace ℝ ι} {a : Fin n → ℝ} {s : ℝ → Fin n → ℝ} {τs t₁ t₂ θ : ℝ}
variable {h : ℝ → EuclideanSpace ℝ ι → ℝ} {A : ℝ × EuclideanSpace ℝ ι → ℝ}

lemma norm_tauv_le {τr w : Idx ι → ℝ} {t c d : ℝ} (ht : |t| ≤ 1) (c0 : 0 ≤ c) (d0 : 0 ≤ d)
    (h1 : ∀ β, |τr β| ≤ c) (h2 : ‖w‖ ≤ d) : ‖tauv τr t w‖ ≤ c + d := by
  refine (pi_norm_le_iff_of_nonneg (add_nonneg c0 d0)).2 fun β => ?_
  have b2 : |if β = idx0 then (0 : ℝ) else t ^ (32 - β.1.degree) * w β| ≤ d := by
    split_ifs
    · rwa [abs_zero]
    · rw [abs_mul, abs_pow]
      have p1 : |t| ^ (32 - β.1.degree) ≤ 1 := pow_le_one₀ (abs_nonneg _) ht
      have p2 : |w β| ≤ d := (norm_le_pi_norm w β).trans h2
      simpa using mul_le_mul p1 p2 (abs_nonneg _) zero_le_one
  have e : tauv τr t w β = τr β + if β = idx0 then 0 else t ^ (32 - β.1.degree) * w β := by
    unfold tauv; congr
  rw [Real.norm_eq_abs, e]
  exact (abs_add_le _ _).trans (add_le_add (h1 β) b2)

/-- joint smoothness of `γ (1 + gm v_t)` -/
lemma contDiffOn_dens {v : ℝ → Idx ι → ℝ} (vs : ∀ β, ContDiffOn ℝ ∞ (fun t => v t β) (Ioo (-t₁) t₁)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ ι => gaussDensity q.2 * (1 + gm (v q.1) q.2))
      (dom t₁) := by
  have gs : ContDiff ℝ ∞ (gaussDensity : EuclideanSpace ℝ ι → ℝ) := contDiff_gaussDensity.of_le le_top
  have ms : ∀ β : Idx ι, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ ι => monomialAt β.1 y := by
    intro β
    unfold monomialAt
    exact contDiff_prod fun i _ => (contDiff_piLp_apply 2).pow _
  have ws' : ContDiff ℝ ∞ (gw : EuclideanSpace ℝ ι → ℝ) := contDiff_gw.of_le le_top
  have e : (fun q : ℝ × EuclideanSpace ℝ ι => gaussDensity q.2 * (1 + gm (v q.1) q.2))
      = fun q => gaussDensity q.2 * (1 + (∑ β : Idx ι, v q.1 β * monomialAt β.1 q.2) * gw q.2) := rfl
  rw [e]
  refine (gs.comp contDiff_snd).contDiffOn.mul (contDiffOn_const.add (ContDiffOn.mul ?_
    (ws'.comp contDiff_snd).contDiffOn))
  refine ContDiffOn.sum fun β _ => ContDiffOn.mul ?_ ((ms β).comp contDiff_snd).contDiffOn
  exact (vs β).comp (contDiffOn_fst (s := dom (ι := ι) t₁)) fun q (hq : q ∈ dom t₁) => hq.1

/-- the velocity field divided by `t^{31}` is jointly smooth -/
lemma contDiffOn_Yf (Sc : Scal s τs) (ht : t₁ < τs) (As : ContDiffOn ℝ ∞ A (dom t₁))
    (Fpos : ∀ q ∈ dom (ι := ι) t₁, 0 < Gs s x q.1 q.2 + q.1 ^ 32 * A q) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ ι => Yf s x q.1 (fun z => A (q.1, z)) q.2) (dom t₁) := by
  set G : ℝ × EuclideanSpace ℝ ι → ℝ := fun q => Gs s x q.1 q.2 with hG
  have inner : ∀ t ∈ Ioo (-t₁) t₁, t ∈ Ioo (-τs) τs := fun t h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have dsub : dom (ι := ι) t₁ ⊆ dom τs := fun q hq => ⟨inner _ hq.1, mem_univ _⟩
  have Gsm : ContDiffOn ℝ ∞ G (dom t₁) := by
    refine ContDiffOn.mono ?_ dsub
    refine ContDiffOn.sum fun j _ => ContDiffOn.mul ?_ ?_
    · exact ((contDiffOn_pi.1 Sc.smooth) j).comp (contDiffOn_fst (s := dom (ι := ι) τs))
        fun q (hq : q ∈ dom τs) => hq.1
    · exact (Real.contDiff_exp.comp (contDiff_fst.mul (contDiff_snd.inner ℝ contDiff_const))).contDiffOn
  have e : (fun q : ℝ × EuclideanSpace ℝ ι => Yf s x q.1 (fun z => A (q.1, z)) q.2)
      = fun q => ((G q + q.1 ^ 32 * A q) * G q)⁻¹ • vecL (G q • dz A q - A q • dz G q) := rfl
  rw [e]
  have den : ∀ q ∈ dom (ι := ι) t₁, (G q + q.1 ^ 32 * A q) * G q ≠ 0 := fun q hq =>
    (mul_pos (Fpos q hq) (Sc.Gs_pos (inner _ hq.1) q.2)).ne'
  refine ContDiffOn.smul (ContDiffOn.inv ?_ den) ?_
  · exact (Gsm.add ((contDiff_fst.pow _).contDiffOn.mul As)).mul Gsm
  · exact vecL.contDiff.comp_contDiffOn
      ((Gsm.smul (contDiffOn_dz As)).sub (As.smul (contDiffOn_dz Gsm)))

/-- uniform bounds for a smooth field and two derivatives in the space variable -/
lemma exists_slice_bounds {Y : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (Ysm : ContDiffOn ℝ ∞ Y (dom t₁)) (t20 : 0 ≤ t₂) (lt : t₂ < t₁) (R : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Ioo 0 t₂, ∀ k ≤ 2, ∀ y, ‖y‖ ≤ R → ‖iteratedFDeriv ℝ k (fun z => Y (t, z)) y‖ ≤ C := by
  have cpt : IsCompact (Icc 0 t₂ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ ι) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have inc : Icc 0 t₂ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ ι) R ⊆ dom t₁ := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩
  have Y1 := contDiffOn_dz Ysm
  have Y2 := contDiffOn_dz Y1
  obtain ⟨C0, h0⟩ := cpt.exists_bound_of_continuousOn (Ysm.continuousOn.mono inc)
  obtain ⟨C1, h1⟩ := cpt.exists_bound_of_continuousOn (Y1.continuousOn.mono inc)
  obtain ⟨C2, h2⟩ := cpt.exists_bound_of_continuousOn (Y2.continuousOn.mono inc)
  refine ⟨C0 + C1 + C2, fun t ht k hk y hy => ?_⟩
  have mem : (t, y) ∈ Icc 0 t₂ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ ι) R :=
    ⟨⟨ht.1.le, ht.2.le⟩, by simpa using hy⟩
  have e1 : fderiv ℝ (fun z => Y (t, z)) y = dz Y (t, y) := rfl
  have e2 : fderiv ℝ (fderiv ℝ fun z => Y (t, z)) y = dz (dz Y) (t, y) := rfl
  have b0 : ‖Y (t, y)‖ ≤ C0 := h0 _ mem
  have b1 : ‖dz Y (t, y)‖ ≤ C1 := h1 _ mem
  have b2 : ‖dz (dz Y) (t, y)‖ ≤ C2 := h2 _ mem
  have c0 : 0 ≤ C0 := (norm_nonneg _).trans b0
  have c1 : 0 ≤ C1 := (norm_nonneg (dz Y (t, y))).trans b1
  have c2 : 0 ≤ C2 := (norm_nonneg (dz (dz Y) (t, y))).trans b2
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    linarith
  · rw [norm_iteratedFDeriv_one, e1]
    linarith
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, e2]
    linarith

/-- the block velocity is flat -/
lemma isFlat_of_blocks {J e : ℕ} [NeZero J] (S : SiteArray J e) {s : ℝ → Fin S.n → ℝ}
    {h : ℝ → Blk J e → ℝ} {A : ℝ × Blk J e → ℝ} (Sc : Scal s τs) (ht : t₁ < τs) (t20 : 0 ≤ t₂)
    (lt : t₂ < t₁) (As : ContDiffOn ℝ ∞ A (dom t₁))
    (Fpos : ∀ q ∈ dom (ι := Fin (J - 1) ⊕ Fin e) t₁, 0 < Gs s S.x q.1 q.2 + q.1 ^ 32 * A q)
    (block : ∀ t ∈ Ioo 0 t₂, BlockAt S.x S.a s τs t θ (h t) fun z => A (t, z)) :
    IsFlat S t₂ fun t => toPTwo (tilt (h t)) := by
  intro R
  set Y := fun q : ℝ × Blk J e => Yf s S.x q.1 (fun z => A (q.1, z)) q.2 with hY
  have Ysm : ContDiffOn ℝ ∞ Y (dom t₁) := contDiffOn_Yf Sc ht As Fpos
  obtain ⟨C, hC⟩ := exists_slice_bounds Ysm t20 lt R
  refine ⟨C, fun t htt ε q hε hq k hk y hy => ?_⟩
  have B := block t htt
  have tI : t ∈ Ioo (-t₁) t₁ := ⟨by linarith [htt.1], htt.2.trans lt⟩
  have Yt : ContDiff ℝ ∞ fun z => Y (t, z) := by
    rw [← contDiffOn_univ]
    exact Ysm.comp (contDiffOn_const.prodMk contDiffOn_id) fun z _ => ⟨tI, mem_univ _⟩
  have veq : velocity ε q (toPTwo (tilt (h t))) = t ^ 31 • fun z => Y (t, z) :=
    funext fun z => B.velocity_eq hε hq z
  have t31 : 0 ≤ t ^ 31 := pow_nonneg htt.1.le _
  have k2 : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  rw [veq, iteratedFDeriv_const_smul_apply (Yt.of_le k2).contDiffAt, norm_smul, Real.norm_of_nonneg t31,
    mul_comm]
  exact mul_le_mul_of_nonneg_right (hC t htt k hk y hy) t31

/-- the fields of the block family, from the block data at each time -/
lemma isBlockFamily_of_blocks {J e : ℕ} [NeZero J] (S : SiteArray J e) {s : ℝ → Fin S.n → ℝ}
    {h : ℝ → Blk J e → ℝ} {A : ℝ × Blk J e → ℝ} {δ b0 : ℝ} {Bd : ℕ → ℝ}
    (hsm : ∀ t, ContDiff ℝ ω (h t)) (heven : ∀ t y, h t (-y) = h t y) (Bd0 : ∀ k, 0 ≤ Bd k)
    (b01 : b0 ≤ 1) (deriv : ∀ k, ∀ t ∈ Ioo 0 t₂, ∀ y, ‖iteratedFDeriv ℝ k (h t) y‖ ≤ Bd k * b0)
    (num : 2 * (Bd 2 * b0) + 4 * (Bd 1 * b0) ^ 2 ≤ δ)
    (rsm : ContDiffOn ℝ ∞ (fun q : ℝ × Blk J e => gaussDensity q.2 * (1 + h q.1 q.2))
      (Ico 0 t₂ ×ˢ univ))
    (block : ∀ t ∈ Ioo 0 t₂, BlockAt S.x S.a s τs t θ (h t) fun z => A (t, z)) :
    IsBlockFamily S δ θ t₂ (1 / 2) (fun k => 2 + Bd k) (fun t => toPTwo (tilt (h t)))
      (fun t y => gaussDensity y * (1 + h t y)) := by
  have pos1 : ∀ t ∈ Ioo 0 t₂, ∀ y, 1 / 2 ≤ 1 + h t y := fun t ht y => by
    have := (abs_le.1 ((block t ht).small y)).1; linarith
  exact
    { smooth := rsm
      density := fun t ht => by
        change (toPTwo (tilt (h t))).meas = volume.withDensity fun y =>
          ENNReal.ofReal (gaussDensity y * (1 + h t y))
        rw [(block t ht).meas_eq]
        exact tilt_eq_volume (hsm t).continuous.measurable
      analytic := fun t _ => (contDiff_gaussDensity.mul (contDiff_const.add (hsm t))).analyticOnNhd
      pos := fun t ht y => mul_pos (gaussDensity_pos y) (by linarith [pos1 t ht y])
      even := fun t _ y => by
        change gaussDensity (-y) * (1 + h t (-y)) = gaussDensity y * (1 + h t y)
        rw [gaussDensity_neg, heven]
      hessian := fun t ht => by
        have d1 : ∀ y, ‖fderiv ℝ (h t) y‖ ≤ Bd 1 * b0 := fun y => by
          rw [← norm_iteratedFDeriv_one]; exact deriv 1 t ht y
        have d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (h t)) y‖ ≤ Bd 2 * b0 := fun y => by
          rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact deriv 2 t ht y
        obtain ⟨lo, hi⟩ := hessian_tilt ((hsm t).of_le le_top) (block t ht).small d1 d2
        have n2 : 2 * (Bd 2 * b0) ≤ δ := by
          have := sq_nonneg (Bd 1 * b0); linarith
        refine ⟨fun y u => ?_, fun y u => ?_⟩
        · exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (lo y u)
        · exact (hi y u).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      covariance := fun t ht u z => (block t ht).covariance u z
      stationary := fun t ht ε q hε hq => by
        have B := block t ht
        have hq' : q.meas = atomic S.x S.a := hq
        refine ⟨fun i => B.velocity_sites hε hq' i, fun f hf => ⟨pot s S.x t, ?_⟩⟩
        have ha0 := fun i => (B.pos i).le
        have ds := dual_self B.scal B.time B.t0 B.eq ha0 hq' hε
        have dc := dual_cross (p := toPTwo (tilt (h t))) B.scal B.time B.t0 B.eq ha0 hq' hε
          (hsm t).continuous.measurable B.small B.meas_eq
          (fun i => by rw [B.expansion, B.val, mul_zero, add_zero])
        obtain ⟨c, h1, h2⟩ := hf.unique ds
        have c0 : c = 0 := by
          have : ∀ᵐ _ ∂q.meas, c = 0 := by
            filter_upwards [h1, h2] with y e1 e2
            linarith
          exact this.exists.choose_spec
        refine dc.congr hf.measurable_left dc.measurable_right 0 ?_ (.of_forall fun y => (sub_zero _).symm)
        filter_upwards [h1] with y e1
        rw [e1, c0]; simp
      lower := fun t ht y => by
        change 1 / 2 ≤ gaussDensity y * (1 + h t y) / gaussDensity y
        rw [mul_div_cancel_left₀ _ (gaussDensity_pos y).ne']
        exact pos1 t ht y
      upper := fun t ht k y => by
        have e : (fun y => gaussDensity y * (1 + h t y) / gaussDensity y) = fun y => 1 + h t y :=
          funext fun y => mul_div_cancel_left₀ _ (gaussDensity_pos y).ne'
        change ‖iteratedFDeriv ℝ k (fun y => gaussDensity y * (1 + h t y) / gaussDensity y) y‖ ≤ 2 + Bd k
        rw [e]
        rcases eq_or_ne k 0 with rfl | k0
        · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
          have := abs_le.1 ((block t ht).small y)
          rw [abs_of_nonneg (by linarith [this.1])]
          linarith [this.2, Bd0 0]
        · have e2 : (fun y => 1 + h t y) = (fun _ => (1 : ℝ)) + h t := rfl
          rw [e2, iteratedFDeriv_add_apply contDiffAt_const ((hsm t).of_le le_top).contDiffAt,
            iteratedFDeriv_const_of_ne k0, Pi.zero_apply, zero_add]
          refine (deriv k t ht y).trans ?_
          have := mul_le_mul_of_nonneg_left b01 (Bd0 k)
          linarith }

lemma exists_mulVec_bound {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) :
    ∃ K > (0 : ℝ), ∀ m : κ → ℝ, ‖M *ᵥ m‖ ≤ K * ‖m‖ := by
  classical
  have h : ∀ m : κ → ℝ, ‖M *ᵥ m‖ ≤ ‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)‖ * ‖m‖ :=
    fun m => (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).le_opNorm m
  refine ⟨‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)‖ + 1, by positivity, fun m => ?_⟩
  exact (h m).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **part 3 of Lemma C.5**, for any array whose moments are close to those of `γ` -/
theorem block_family (J e : ℕ) [NeZero J] (δ : ℝ) (δ0 : 0 < δ) :
    ∃ (ζ c₀ : ℝ) (Ck : ℕ → ℝ), 0 < ζ ∧ 0 < c₀ ∧
      ∀ (v : ZMod J → E (J - 1)) (η : ℝ) (S : SiteArray J e), S.IsCode v η →
        (∀ α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ, α.degree ≤ 32 →
          |∑ i, S.a i * monomialAt α (S.x i) - mom α (fun _ => 1)| ≤ ζ) →
        ∃ θ₁ > 0, ∀ θ₀, 0 < θ₀ → θ₀ < θ₁ →
          ∃ t₁ > 0, ∃ p r, IsBlockFamily S δ θ₀ t₁ c₀ Ck p r ∧ IsFlat S t₁ p := by
  obtain ⟨Bd, Bd0, hBd⟩ : ∃ Bd : ℕ → ℝ, (∀ k, 0 ≤ Bd k) ∧
      ∀ k (v : Idx (Fin (J - 1) ⊕ Fin e) → ℝ) y, ‖iteratedFDeriv ℝ k (gm v) y‖ ≤ Bd k * ‖v‖ := by
    choose Bd Bd0 hBd using fun k => bounded_deriv_gm (ι := Fin (J - 1) ⊕ Fin e) k
    exact ⟨Bd, Bd0, hBd⟩
  obtain ⟨K, K0, bK⟩ := exists_mulVec_bound (gram (Fin (J - 1) ⊕ Fin e))⁻¹
  obtain ⟨ρ, ρ0, ρ1, ρB, num⟩ : ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧ Bd 0 * ρ ≤ 1 / 2 ∧
      2 * (Bd 2 * ρ) + 4 * (Bd 1 * ρ) ^ 2 ≤ δ := by
    set D2 : ℝ := 2 * Bd 2 + 4 * Bd 1 ^ 2 + 1 with hD2
    have D20 : 0 < D2 := by have := Bd0 2; positivity
    have D00 : 0 < 2 * Bd 0 + 2 := by have := Bd0 0; positivity
    refine ⟨min 1 (min (1 / (2 * Bd 0 + 2)) (δ / D2)),
      lt_min one_pos (lt_min (by positivity) (div_pos δ0 D20)), min_le_left _ _, ?_, ?_⟩
    · have h : min 1 (min (1 / (2 * Bd 0 + 2)) (δ / D2)) ≤ 1 / (2 * Bd 0 + 2) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h0 : (0 : ℝ) ≤ min 1 (min (1 / (2 * Bd 0 + 2)) (δ / D2)) :=
        le_min zero_le_one (le_min (by positivity) (div_pos δ0 D20).le)
      rw [le_div_iff₀ D00] at h
      nlinarith [Bd0 0]
    · set ρ := min 1 (min (1 / (2 * Bd 0 + 2)) (δ / D2)) with hρ
      have h0 : (0 : ℝ) ≤ ρ := le_min zero_le_one (le_min (by positivity) (div_pos δ0 D20).le)
      have ρD : ρ * D2 ≤ δ := (le_div_iff₀ D20).1 ((min_le_right _ _).trans (min_le_right _ _))
      have s1 : ρ ^ 2 ≤ ρ := by
        have : ρ ≤ 1 := min_le_left _ _
        nlinarith
      have s2 : Bd 1 ^ 2 * ρ ^ 2 ≤ Bd 1 ^ 2 * ρ := mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have e : ρ * D2 = 2 * (Bd 2 * ρ) + 4 * (Bd 1 ^ 2 * ρ) + ρ := by rw [hD2]; ring
      rw [mul_pow]
      linarith
  have ρ' : 0 < ρ / (2 * K) := by positivity
  refine ⟨ρ / (2 * K), 1 / 2, fun k => 2 + Bd k, ρ', by norm_num, fun v η S hS mom_close => ?_⟩
  have D : ArrayData S.x S.a S.opp :=
    ⟨hS.pos, hS.sum_one, fun i => ⟨(hS.opposite i).1, (hS.opposite i).2.1, (hS.opposite i).2.2.1⟩,
      hS.injective, hS.interpolation⟩
  obtain ⟨τs, τ0, s, Sc, hs, sys⟩ := array_system D
  obtain ⟨θ₁, θ10, hsys⟩ := sys _ ρ'
  refine ⟨θ₁, θ10, fun θ θp θlt => ?_⟩
  obtain ⟨t₁, t10, t1τ, t11, w, ws, wb, A, As, expn, sites⟩ := hsys θ θp θlt
  obtain ⟨vv, hvv⟩ : ∃ vv : ℝ → Idx (Fin (J - 1) ⊕ Fin e) → ℝ,
      ∀ t, vv t = (gram _)⁻¹ *ᵥ tauv (tauRef S.x S.a) t (w t) := ⟨_, fun _ => rfl⟩
  have hden_vv : ∀ t, (hden (tauv (tauRef S.x S.a) t (w t)) : Blk J e → ℝ) = gm (vv t) := fun t => by
    rw [hvv]; rfl
  have inb : ∀ t ∈ Ioo (-t₁) t₁, ‖vv t‖ ≤ ρ := by
    intro t ht
    have tabs : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have tb := norm_tauv_le (τr := tauRef S.x S.a) tabs ρ'.le ρ'.le
      (fun β => mom_close β.1 (mem_evenSet.1 β.2).1) (wb t ht)
    rw [hvv]
    refine (bK _).trans ((mul_le_mul_of_nonneg_left tb K0.le).trans_eq ?_)
    field_simp
    ring
  have deriv : ∀ k, ∀ t ∈ Ioo (-t₁) t₁, ∀ y, ‖iteratedFDeriv ℝ k (gm (vv t)) y‖ ≤ Bd k * ρ :=
    fun k t ht y => (hBd k (vv t) y).trans (mul_le_mul_of_nonneg_left (inb t ht) (Bd0 k))
  have small : ∀ t ∈ Ioo (-t₁) t₁, ∀ y : Blk J e, |gm (vv t) y| ≤ 1 / 2 := fun t ht y => by
    have := deriv 0 t ht y
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans ρB
  have mass : ∀ t, ∫ y : Blk J e, (1 + gm (vv t) y) ∂(stdGaussian (Blk J e)) = 1 := fun t => by
    rw [← hden_vv]
    exact integral_one_add_hden (tauv_idx0 D.sum_one t (w t))
  have inner : ∀ t ∈ Ioo (-t₁) t₁, t ∈ Ioo (-τs) τs := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ℝ, t₂ = t₁ / 2 := ⟨_, rfl⟩
  have t20 : 0 < t₂ := by rw [ht₂]; positivity
  have lt : t₂ < t₁ := by rw [ht₂]; linarith
  have sub : ∀ t ∈ Ioo 0 t₂, t ∈ Ioo (-t₁) t₁ ∧ t ∈ Ioo 0 t₁ := fun t ht =>
    ⟨⟨by linarith [ht.1], ht.2.trans lt⟩, ht.1, ht.2.trans lt⟩
  have Aslice : ∀ t ∈ Ioo (-t₁) t₁, ContDiff ℝ ∞ fun z => A (t, z) := fun t ht => by
    rw [← contDiffOn_univ]
    exact As.comp (contDiffOn_const.prodMk contDiffOn_id) fun z _ => ⟨ht, mem_univ _⟩
  have FG : ∀ t ∈ Ioo (-t₁) t₁, ∀ z,
      Fh s S.x (fun y => 1 + gm (vv t) y) (t, z) = Gs s S.x t z + t ^ 32 * A (t, z) := fun t ht z => by
    have e := expn t ht z
    rw [hden_vv] at e
    linear_combination e
  have block : ∀ t ∈ Ioo 0 t₂, BlockAt S.x S.a s τs t θ (gm (vv t)) fun z => A (t, z) := by
    intro t ht
    obtain ⟨tI, tP⟩ := sub t ht
    exact
      { scal := Sc
        time := inner t tI
        t0 := ht.1.ne'
        eq := (hs t (inner t tI)).1
        pos := D.pos
        sum_one := D.sum_one
        cov := hS.covariance
        smooth := (contDiff_gm _).of_le le_top
        small := small t tI
        mass := mass t
        even := gm_neg _
        smoothA := Aslice t tI
        expansion := FG t tI
        val := fun i => (sites t tP i).1
        grad := fun i => (sites t tP i).2.1
        hess := fun i => (sites t tP i).2.2 }
  have vs : ∀ β, ContDiffOn ℝ ∞ (fun t => vv t β) (Ioo (-t₁) t₁) := by
    have tv : ∀ β, ContDiffOn ℝ ∞ (fun t => tauv (tauRef S.x S.a) t (w t) β) (Ioo (-t₁) t₁) := by
      intro β
      have e : (fun t => tauv (tauRef S.x S.a) t (w t) β)
          = fun t => tauRef S.x S.a β + if β = idx0 then 0 else t ^ (32 - β.1.degree) * w t β := by
        funext t; unfold tauv; congr
      rw [e]
      refine contDiffOn_const.add ?_
      by_cases hb : β = idx0
      · simp only [if_pos hb]; exact contDiffOn_const
      · simp only [if_neg hb]
        exact (contDiffOn_id.pow _).mul ((contDiffOn_pi.1 ws) β)
    intro β
    have e : (fun t => vv t β)
        = fun t => ∑ γ, (gram (Fin (J - 1) ⊕ Fin e))⁻¹ β γ * tauv (tauRef S.x S.a) t (w t) γ := by
      funext t; rw [hvv]; rfl
    rw [e]
    exact ContDiffOn.sum fun γ _ => contDiffOn_const.mul (tv γ)
  have Fpos : ∀ q ∈ dom (ι := Fin (J - 1) ⊕ Fin e) t₁, 0 < Gs s S.x q.1 q.2 + q.1 ^ 32 * A q := by
    intro q hq
    have := Fh_pos (x := S.x) Sc (inner _ hq.1) (contDiff_gm (vv q.1)).continuous.measurable
      (small q.1 hq.1) q.2
    rwa [FG q.1 hq.1] at this
  refine ⟨t₂, t20, fun t => toPTwo (tilt (gm (vv t))), fun t y => gaussDensity y * (1 + gm (vv t) y), ?_,
    isFlat_of_blocks S Sc t1τ t20.le lt As Fpos block⟩
  refine isBlockFamily_of_blocks (Bd := Bd) (b0 := ρ) S (fun t => contDiff_gm _) (fun t => gm_neg _) Bd0 ρ1
    (fun k t ht => deriv k t (sub t ht).1) num ((contDiffOn_dens vs).mono fun q hq => ?_) block
  have h1 := hq.1.1
  have h2 : q.1 < t₂ := hq.1.2
  exact ⟨⟨by linarith, h2.trans lt⟩, mem_univ _⟩

end SGF.CodeArr
