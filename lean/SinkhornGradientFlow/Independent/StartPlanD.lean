module

public import SinkhornGradientFlow.Independent.StartTrialC

/-! # Proof of Lemma C.10: the trial plan `(1 + x_R) π₀` (lines 17049 to 17082) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- **l. 17049–17082**: the trial plan `(1 + x_R) π₀` and its entropy relative to the tilt -/
theorem trial_plan {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) : ∃ C δ₀ κ₀ : ℝ, 0 < δ₀ ∧ 0 < κ₀ ∧
    ∀ (t w δ M : ℝ), 0 < t → t ≤ 1 → δ ≤ δ₀ → ∀ ε (p p' q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) r m v,
      IsResponse B θ₀ c₀ K₀ t w δ κ₀ M ε p p' q r m v →
      let c := corrF (t * w * B)
      let π₀ := basePlan B c p'.meas
      ∃ xR : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) → ℝ, Measurable xR ∧ (∀ s, |xR s| < 1) ∧
        (π₀.withDensity fun s => ENNReal.ofReal (1 + xR s)).map Prod.fst = gaussianReal 0 1 ∧
        (π₀.withDensity fun s => ENNReal.ofReal (1 + xR s)).map Prod.snd = p'.meas ∧
        InformationTheory.klDiv (π₀.withDensity fun s => ENNReal.ofReal (1 + xR s)) (π₀.tilted (tiltExp B t c v)) ≤
          ENNReal.ofReal (C * ((t * δ) ^ 3 + (t * δ) ^ 2 * M ^ 2)) := by
  obtain ⟨Cf, Cσ, κ₀, Cf0, _, κ00, H⟩ := resp_fib ι (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  set C : ℝ := 6 + 768 * (8 * Cf + 4 * Cf ^ 2) + 128 * (48 * Cf + 8 * Cf ^ 3) + 384 * Cf with hC
  have C0 : 0 < C := by positivity
  refine ⟨C, 1 / 16, κ₀, by norm_num, κ00, fun t w δ M ht t1 hδ ε p p' q r m v h => ?_⟩
  obtain ⟨pm, mρ, ρ0, _, line, fib⟩ := H t p p' r h.start m h.profile h.density
  intro c π₀
  have hc : c ^ 2 < 1 := corrF_sq _
  have pp : IsProbabilityMeasure p'.meas := (p' : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
  set ρ' : EuclideanSpace ℝ ι × ℝ → ℝ := fun w => pertRatio B r m (Lm w) with hρ'
  set σ : ℝ → EuclideanSpace ℝ ι → ℝ := fun s y => ρ' (y, B * s) with hσ
  have cpl : IsCoupling π₀ (gaussianReal 0 1) p'.meas := isCoupling_basePlan hB hc _ line
  have pb : IsProbabilityMeasure π₀ := by
    refine ⟨?_⟩
    have a := congrArg (fun μ : Measure ℝ => μ univ) cpl.fst_eq
    simpa only [Measure.fst_univ, measure_univ] using a
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (h.small 0)
  obtain ⟨mx, bx⟩ := tiltExp_facts (B := B) (c := c) ht h.meas h.small
  rcases δ0.eq_or_lt with hz | δp
  · have xz : tiltExp B t c v = fun _ => 0 := funext fun s => by
      have a := bx s
      rw [← hz, mul_zero, mul_zero, zero_mul] at a
      exact abs_nonpos_iff.1 a
    have e : (π₀.withDensity fun _ => ENNReal.ofReal (1 + 0)) = π₀ := by
      simp only [add_zero, ENNReal.ofReal_one]
      exact withDensity_one
    refine ⟨fun _ => 0, measurable_const, fun _ => by rw [abs_zero]; exact one_pos,
      by rw [e]; exact cpl.fst_eq, by rw [e]; exact cpl.snd_eq, ?_⟩
    change klDiv _ (π₀.tilted (tiltExp B t c v)) ≤ _
    rw [e, xz, tilted_const, klDiv_self]
    exact zero_le
  have s0 : 0 < t * δ := mul_pos ht δp
  have s16 : t * δ ≤ 1 / 16 := (mul_le_of_le_one_left δp.le t1).trans hδ
  set R : ℝ := (t * δ) ^ (-(1 / 4) : ℝ) with hR
  have R0 : 0 ≤ R := Real.rpow_nonneg s0.le _
  have sR : 4 * (t * δ) * R ≤ 1 / 2 := by
    have e : t * δ * R = (t * δ) ^ (3 / 4 : ℝ) := by
      rw [hR]
      nth_rewrite 1 [← Real.rpow_one (t * δ)]
      rw [← Real.rpow_add s0]
      norm_num
    have a : (t * δ) ^ (3 / 4 : ℝ) ≤ (1 / 16 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow s0.le s16 (by norm_num)
    have b : (1 / 16 : ℝ) ^ (3 / 4 : ℝ) = 1 / 8 := by
      rw [show (1 / 16 : ℝ) = (1 / 2) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (4 : ℝ) * (3 / 4) = 3 by norm_num]
      norm_num
    rw [mul_assoc, e]
    linarith
  set xR := xRf B t c R σ v with hxR
  have mxR : Measurable xR := measurable_xRf fib h.meas
  have xRb : ∀ s, |xR s| ≤ 1 / 2 := abs_xRf_le ht R0 h.small sR
  have mD : Measurable fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => gk c s.1 (lastPart s.2 / B) :=
    (measurable_gk c).comp (measurable_fst.prodMk ((measurable_lastPart.comp measurable_snd).div_const B))
  have mDe : Measurable fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => ENNReal.ofReal (gk c s.1 (lastPart s.2 / B)) :=
    mD.ennreal_ofReal
  have mRe : Measurable fun s => ENNReal.ofReal (1 + xR s) := (mxR.const_add 1).ennreal_ofReal
  have be : π₀ = ((gaussianReal 0 1).prod p'.meas).withDensity fun s =>
      ENNReal.ofReal (gk c s.1 (lastPart s.2 / B)) := basePlan_eq hc _
  set πR : Measure (ℝ × EuclideanSpace ℝ (ι ⊕ Unit)) := π₀.withDensity fun s => ENNReal.ofReal (1 + xR s) with hπR
  have eR : πR = ((gaussianReal 0 1).prod p'.meas).withDensity fun s =>
      ENNReal.ofReal (gk c s.1 (lastPart s.2 / B) * (1 + xR s)) := by
    rw [hπR, be, ← withDensity_mul _ mDe mRe]
    refine congrArg _ (funext fun s => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (gk_pos hc _ _).le]
  have cR : IsCoupling πR (gaussianReal 0 1) p'.meas := by
    rw [eR]
    have mDR : Measurable fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) =>
        ENNReal.ofReal (gk c s.1 (lastPart s.2 / B) * (1 + xR s)) := (mD.mul (mxR.const_add 1)).ennreal_ofReal
    exact isCoupling_withDensity_prod mDR
      (fun u => trial_row1 hB ht R0 hc mρ ρ0 pm fib h.meas h.small sR u)
      (fun z => trial_row2 ht R0 hc h.meas h.small sR z)
  refine ⟨xR, mxR, fun s => (xRb s).trans_lt (by norm_num), cR.fst_eq, cR.snd_eq, ?_⟩
  have pR : IsProbabilityMeasure πR := by
    refine ⟨?_⟩
    have a := congrArg (fun μ : Measure ℝ => μ univ) cR.fst_eq
    simpa only [Measure.fst_univ, measure_univ] using a
  set M' : ℝ := min M κ₀ with hM'
  have mm : ∀ s, ‖m s‖ ≤ M' := fun s => le_min (h.bound s) (by
    have := h.profile.bound 0 (Nat.zero_le _) s
    rwa [norm_iteratedFDeriv_zero] at this)
  have M'0 : 0 ≤ M' := (norm_nonneg _).trans (mm 0)
  -- integrability of the powers of `x`
  set x := tiltExp B t c v with hx
  have mom := integrable_exp_firstPart mρ ρ0 (le_of_fib hB fib) pm
  have momπ : Integrable (fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => Real.exp (‖firstPart s.2‖ ^ 2 / 4)) π₀ :=
    cpl.integrable_comp_snd mom
  have ie : Integrable (fun s => Real.exp (x s)) π₀ := integrable_exp_tilt cpl mom mx bx
  have a14 : 2 * (t * δ) ≤ 1 / 4 := by linarith
  have pw : ∀ k ≤ 3, ∀ s, |x s| ^ k * Real.exp |x s| ≤ 48 * Real.exp (‖firstPart s.2‖ ^ 2 / 4) := by
    intro k hk s
    have a : |x s| ≤ 2 * (t * δ) * ‖firstPart s.2‖ := bx s
    have b : 2 * (t * δ) * ‖firstPart s.2‖ ≤ ‖firstPart s.2‖ := by
      refine mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have d := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (a.trans b) k) (Real.exp_le_exp.2 a) (Real.exp_pos _).le
      (pow_nonneg (norm_nonneg _) k)
    exact d.trans (pow_exp_le (norm_nonneg _) a14 hk)
  have ipw : ∀ k ≤ 3, Integrable (fun s => |x s| ^ k * Real.exp |x s|) π₀ := fun k hk =>
    (momπ.const_mul 48).mono' ((mx.norm.pow_const k).mul mx.norm.exp).aestronglyMeasurable
      (.of_forall fun s => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pw k hk s)
  have lek : ∀ k ≤ 3, Integrable (fun s => |x s| ^ k) π₀ := fun k hk =>
    (ipw k hk).mono' (mx.norm.pow_const k).aestronglyMeasurable (.of_forall fun s => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact le_mul_of_one_le_right (pow_nonneg (abs_nonneg _) _) (Real.one_le_exp (abs_nonneg _)))
  have ix : Integrable x π₀ := (lek 1 (by norm_num)).mono' mx.aestronglyMeasurable
    (.of_forall fun s => by rw [pow_one, Real.norm_eq_abs])
  have ix2 : Integrable (fun s => x s ^ 2) π₀ := by
    have a := lek 2 (by norm_num)
    simpa only [sq_abs] using a
  have kl := klDiv_trial_le mx mxR xRb ix ix2 (ipw 3 le_rfl) ie
  refine kl.trans (ENNReal.ofReal_le_ofReal ?_)
  set Q : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun s =>
    (x s - xR s) ^ 2 / 2 + 4 * |xR s| ^ 3 + |x s| ^ 3 * Real.exp |x s| with hQ
  have mQ : Measurable Q := ((((mx.sub mxR).pow_const 2).div_const 2).add ((mxR.norm.pow_const 3).const_mul 4)).add
    ((mx.norm.pow_const 3).mul mx.norm.exp)
  have iQ : Integrable Q π₀ := by
    have iR3 : Integrable (fun s => 4 * |xR s| ^ 3) π₀ := by
      refine (integrable_const (4 * (1 / 2) ^ 3 : ℝ)).mono' ((mxR.norm.pow_const 3).const_mul 4).aestronglyMeasurable
        (.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (xRb s) 3) (by norm_num)
    have iD : Integrable (fun s => (x s - xR s) ^ 2 / 2) π₀ := by
      have ixR : Integrable (fun s => x s * xR s) π₀ :=
        ix.mul_bdd (c := 1 / 2) mxR.aestronglyMeasurable (.of_forall xRb)
      have iR2 : Integrable (fun s => xR s ^ 2) π₀ := by
        refine (integrable_const ((1 / 2) ^ 2 : ℝ)).mono' (mxR.pow_const 2).aestronglyMeasurable
          (.of_forall fun s => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (xRb s) 2
      refine ((((ix2.sub (ixR.const_mul 2)).add iR2).div_const 2)).congr (.of_forall fun s => ?_)
      change (x s ^ 2 - 2 * (x s * xR s) + xR s ^ 2) / 2 = (x s - xR s) ^ 2 / 2
      ring
    exact (iD.add iR3).add (ipw 3 le_rfl)
  obtain ⟨iO, eqQ⟩ := integral_base (c := c) hB hc mρ ρ0 pm mQ iQ
  change ∫ s, Q s ∂π₀ ≤ _
  have tail : Real.exp (-R ^ 2 / 8) ≤ 128 * (t * δ) := exp_tail_le s0
  set K : ℝ := C * ((t * δ) ^ 3 + (t * δ) ^ 2 * M' ^ 2) with hK
  have each : ∀ u, ∫ z, Q (u, Phi B z) ∂tau σ c u ≤ K := by
    intro u
    have mu : Measurable fun z => Q (u, Phi B z) := mQ.comp (measurable_prodMk_left.comp (measurable_Phi B))
    have Qe : ∀ z : ℝ × EuclideanSpace ℝ ι, Q (u, Phi B z)
        = (t * ⟪v u - mehler c v z.1, z.2⟫ - t * ⟪v u - mehler c v z.1, Yr R z.2 - Htr σ R z.1⟫) ^ 2 / 2
          + 4 * |t * ⟪v u - mehler c v z.1, Yr R z.2 - Htr σ R z.1⟫| ^ 3
          + |t * ⟪v u - mehler c v z.1, z.2⟫| ^ 3 * Real.exp |t * ⟪v u - mehler c v z.1, z.2⟫| := fun z => by
      have a : x (u, Phi B z) = t * ⟪v u - mehler c v z.1, z.2⟫ := by
        rw [hx]
        unfold tiltExp
        dsimp only
        rw [lastPart_Phi, mul_div_cancel_left₀ _ hB.ne', firstPart_Phi]
      rw [hQ]
      dsimp only
      rw [a, hxR, xRf_Phi hB]
    have Q0 : ∀ s, 0 ≤ Q s := fun s => by
      rw [hQ]
      positivity
    have Qb : ∀ s, |Q s| ≤ (48 + 48 + 1 + 4) * Real.exp (‖firstPart s.2‖ ^ 2 / 4) := fun s => by
      rw [abs_of_nonneg (Q0 s), hQ]
      dsimp only
      have E1 : 1 ≤ Real.exp (‖firstPart s.2‖ ^ 2 / 4) := Real.one_le_exp (by positivity)
      have a := pw 3 le_rfl s
      have b2 : |x s| ^ 2 ≤ 48 * Real.exp (‖firstPart s.2‖ ^ 2 / 4) :=
        (le_mul_of_one_le_right (pow_nonneg (abs_nonneg _) _) (Real.one_le_exp (abs_nonneg _))).trans
          (pw 2 (by norm_num) s)
      have r2 : |xR s| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (xRb s) 2
      have r3 : |xR s| ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (xRb s) 3
      have d : (x s - xR s) ^ 2 / 2 ≤ |x s| ^ 2 + |xR s| ^ 2 := by
        rw [sq_abs, sq_abs]
        nlinarith only [sq_nonneg (x s + xR s)]
      linarith
    obtain ⟨iτ, eqτ⟩ := fib.integral_tau c u (F := fun z => Q (u, Phi B z)) mu
      (G := fun _ => 48 + 48 + 1 + 4) (integrable_const _) fun s y => by
        have a := Qb (u, Phi B (s, y))
        rwa [show firstPart (u, Phi B (s, y)).2 = y from firstPart_Phi _ _] at a
    rw [eqτ]
    have inner : ∀ᵐ s ∂kap c u, ∫ y, σ s y * Q (u, Phi B (s, y)) ∂stdGaussian (EuclideanSpace ℝ ι) ≤ K := by
      refine (kap_absolutelyContinuous hc u).ae_le ?_
      filter_upwards [ae_Htr fib R0, fib.mass, fib.mean, fib.moment] with s h1 h2 h3 h4
      exact trial_fibre fib ht δp R0 s16 tail h.small h2 h3 h4 (mm s) h1 Cf0 fun y => Qe (s, y)
    have i9 : Integrable (fun s => ∫ y, σ s y * Q (u, Phi B (s, y)) ∂stdGaussian (EuclideanSpace ℝ ι)) (kap c u) := by
      have mF : Measurable fun w : ℝ × EuclideanSpace ℝ ι => σ w.1 w.2 * Q (u, Phi B w) := fib.meas.mul mu
      have sm : StronglyMeasurable fun s => ∫ y, σ s y * Q (u, Phi B (s, y)) ∂stdGaussian (EuclideanSpace ℝ ι) :=
        mF.stronglyMeasurable.integral_prod_right'
      refine (integrable_const K).mono' sm.aestronglyMeasurable ?_
      filter_upwards [inner] with s hs
      rwa [Real.norm_of_nonneg (integral_nonneg fun y => mul_nonneg (fib.nonneg _ _) (Q0 _))]
    refine (integral_mono_ae i9 (integrable_const K) inner).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have le : ∫ s, Q s ∂π₀ ≤ K := by
    rw [show π₀ = basePlan B c p'.meas from rfl, eqQ]
    refine (integral_mono iO (integrable_const K) each).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  refine le.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ M'0 (min_le_left _ _) 2) (by positivity))) C0.le)

end SGF.StartText
