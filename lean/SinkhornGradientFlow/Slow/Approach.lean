module

public import SinkhornGradientFlow.Slow.ApproachCore
public import SinkhornGradientFlow.Slow.Tracking

/-! # Proposition C.11: the approach from a Gaussian (l. 18170–18215) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the constants of the comparison, as multiples of `τ = t^{1/2}` -/
theorem follow_const {U S τ q C M k x X₁ X₂ Y₁ Y₂ : ℝ} (U0 : 0 ≤ U) (US : U ≤ S) (τ0 : 0 ≤ τ) (hx0 : 0 ≤ x) (hx : x ≤ τ) (q0 : 0 ≤ q) (C0 : 0 ≤ C) (M0 : 0 ≤ M) (k0 : 0 ≤ k)
    (X10 : 0 ≤ X₁) (X20 : 0 ≤ X₂) (h1 : X₁ ≤ Y₁) (h2 : X₂ ≤ Y₂) :
    (x + (U + 1) * (q * τ) + C * (k * τ) * U) * X₁ ≤ ((1 + (S + 1) * q + C * k * S) * Y₁) * τ ∧
      (x + (U + 1) * (q * τ) + M * ((x + (U + 1) * (q * τ) + C * (k * τ) * U) * X₁ + k * τ) * U) * X₂ ≤
        ((1 + (S + 1) * q + M * ((1 + (S + 1) * q + C * k * S) * Y₁ + k) * S) * Y₂) * τ := by
  have S0 := U0.trans US
  have a1 : x + (U + 1) * (q * τ) ≤ (1 + (S + 1) * q) * τ := by
    have := mul_le_mul_of_nonneg_right (add_le_add US (le_refl 1)) (mul_nonneg q0 τ0)
    linarith
  have a0 : 0 ≤ x + (U + 1) * (q * τ) := by positivity
  have a2 : C * (k * τ) * U ≤ C * k * S * τ := by
    have := mul_le_mul_of_nonneg_left US (show 0 ≤ C * k * τ by positivity)
    linarith
  have b1 : (x + (U + 1) * (q * τ) + C * (k * τ) * U) * X₁ ≤ ((1 + (S + 1) * q + C * k * S) * Y₁) * τ := by
    refine (mul_le_mul (add_le_add a1 a2) h1 X10 (by positivity)).trans (le_of_eq (by ring))
  refine ⟨b1, ?_⟩
  have b2 : M * ((x + (U + 1) * (q * τ) + C * (k * τ) * U) * X₁ + k * τ) * U ≤ M * ((1 + (S + 1) * q + C * k * S) * Y₁ + k) * S * τ := by
    have c1 := add_le_add b1 (le_refl (k * τ))
    have Y10 := X10.trans h1
    refine (mul_le_mul (mul_le_mul_of_nonneg_left c1 M0) US U0 (by positivity)).trans (le_of_eq (by ring))
  refine (mul_le_mul (add_le_add a1 b2) h2 X20 ?_).trans (le_of_eq (by ring))
  have Y10 := X10.trans h1
  positivity

theorem exp_log_le {L U a y : ℝ} (hL : 1 ≤ L) (a0 : 0 ≤ a) (y0 : 0 ≤ y) (hU : U ≤ a * Real.log L) : Real.exp (y * U) ≤ (1 + L) ^ (y * a) := by
  have l0 : 0 < L := one_pos.trans_le hL
  calc Real.exp (y * U) ≤ Real.exp (Real.log (1 + L) * (y * a)) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : Real.log L ≤ Real.log (1 + L) := Real.log_le_log l0 (by linarith)
        calc y * U ≤ y * (a * Real.log (1 + L)) := mul_le_mul_of_nonneg_left (hU.trans (mul_le_mul_of_nonneg_left h1 a0)) y0
          _ = _ := by ring
    _ = _ := (Real.rpow_def_of_pos (by linarith) _).symm

theorem YL_bound (D : Data J e e') {L ρ : ℝ} (hL : 0 ≤ L) (hρ : ρ ∈ Icc (0 : ℝ) 1) (w : D.Lb) : |D.YL L ρ w| ≤ (∑ ij, |nodeF D.h D.S D.S' ij|) + L := by
  rw [YL]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hρ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hρ.2).trans (D.abs_F_le _)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 (by linarith [sq_nonneg ρ]))).trans (abs_clip_le hL _)

/-- **l. 18211–18215**: the cut curve at the time `(10/κ) log L` -/
theorem YL_end (D : Data J e e') {L ρ : ℝ} (hL : 1 ≤ L) (hρ : ρ ∈ Icc (0 : ℝ) 1) (h : 1 - ρ ≤ (L ^ 10)⁻¹) (w : D.Lb) :
    |D.YL L ρ w - D.F w| ≤ (L ^ 10)⁻¹ * |D.F w| + √2 * (L ^ 4)⁻¹ := by
  have l0 : 0 < L := one_pos.trans_le hL
  have e1 : D.YL L ρ w - D.F w = -((1 - ρ) * D.F w) + √(1 - ρ ^ 2) * EndText.clip L w.2 := by rw [YL]; ring
  have r1 : √(1 - ρ ^ 2) ≤ √2 * (L ^ 5)⁻¹ := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by norm_num), inv_pow, ← pow_mul]
    nlinarith [hρ.1, hρ.2]
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 hρ.2)]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul r1 (abs_clip_le l0.le _) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp

/-- the bounds that follow from closeness to the curve -/
theorem near_curve (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs) {Λ : D.Space} {H : Λ.Ω → ℝ} {L ρ η Cg d : ℝ} (mH : Measurable H) (hH : MemLp H 400 Λ.P) (hL : 0 ≤ L) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (h : ∀ᵐ w ∂Λ.P, |H w - D.YL L ρ (Λ.lab w)| ≤ η) (h1 : η ≤ 1 / 4) (h2 : 2 * ((∑ ij, |nodeF D.h D.S D.S' ij|) + 1) ≤ L)
    (hc : eLpNorm (fun w => D.YL L ρ (Λ.lab w) - D.Y ρ (Λ.lab w)) 400 Λ.P ≤ ENNReal.ofReal (1 / 4))
    (hg : ∀ γ γ' : s.idxR, |Λ.gram s H γ γ' - Λ.gram s (fun w => D.Y ρ (Λ.lab w)) γ γ'| ≤ Cg * d) (hd : Cg * d * Fintype.card s.idxR ≤ 1 / 2 * cs) :
    (∀ᵐ w ∂Λ.P, |H w| ≤ 3 / 2 * L) ∧ eLpNorm H 400 Λ.P < ENNReal.ofReal (1 + D.top400) ∧ ∀ b : s.idxR → ℝ, 3 / 2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P := by
  refine ⟨?_, ?_, gram_perturb Λ s hH (Λ.memLp_curve ρ) (D.gram_curve_two s hcs hρ Λ) hg (by linarith)⟩
  · filter_upwards [h] with w hw
    have h3 := D.YL_bound hL hρ (Λ.lab w)
    calc |H w| = |(H w - D.YL L ρ (Λ.lab w)) + D.YL L ρ (Λ.lab w)| := by rw [sub_add_cancel]
      _ ≤ η + ((∑ ij, |nodeF D.h D.S D.S' ij|) + L) := (abs_add_le _ _).trans (add_le_add hw h3)
      _ ≤ _ := by linarith
  · have mL := aemeas_YL Λ L ρ
    have a1 : eLpNorm (fun w => H w - D.YL L ρ (Λ.lab w)) 400 Λ.P ≤ ENNReal.ofReal (1 / 4) :=
      (eLpNorm_le_of_ae_bound (C := 1 / 4) (mH.aestronglyMeasurable.sub mL) (h.mono fun w hw => by rw [Real.norm_eq_abs]; exact hw.trans h1)).trans (by simp)
    have e : H = (fun w => H w - D.YL L ρ (Λ.lab w)) + ((fun w => D.YL L ρ (Λ.lab w) - D.Y ρ (Λ.lab w)) + fun w => D.Y ρ (Λ.lab w)) := by
      funext w; simp only [Pi.add_apply]; ring
    have T0 := D.top400_nonneg
    have a2 : eLpNorm H 400 Λ.P ≤ ENNReal.ofReal (1 / 4) + (ENNReal.ofReal (1 / 4) + ENNReal.ofReal D.top400) := by
      rw [e]
      exact (eLpNorm_add_le (by norm_num)).trans (add_le_add a1 ((eLpNorm_add_le (by norm_num)).trans (add_le_add hc (norm_curve_le Λ hρ))))
    refine a2.trans_lt ?_
    rw [← ENNReal.ofReal_add (by norm_num) T0, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- **l. 18170–18215**: up to the time `S_L = (10/κ) log L` the last coordinate follows `Y^L`; the preliminary bounds stay strict,
and `H(S_L)` is close to `F` -/
theorem approach : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ)
    (R : Run s cs Ccut t Λ T) (ρ : ℝ → ℝ), D.IsRho ρ → ∀ u ∈ Icc 0 T, u ≤ 10 / D.kappa * Real.log (D.L Ccut t) →
      √(∫ w, ((R.st u).H w - D.YL (D.L Ccut t) (ρ u) (Λ.lab w)) ^ 2 ∂Λ.P) ≤ cP Ccut t C * t ^ (1 / 2 : ℝ) ∧
      (∀ᵐ w ∂Λ.P, |(R.st u).H w - D.YL (D.L Ccut t) (ρ u) (Λ.lab w)| ≤ cP Ccut t C * t ^ (1 / 2 : ℝ)) ∧
      (∀ᵐ w ∂Λ.P, |(R.st u).H w| ≤ 3 / 2 * D.L Ccut t) ∧ eLpNorm (R.st u).H 400 Λ.P < ENNReal.ofReal (1 + D.top400) ∧
      (∀ b : s.idxR → ℝ, 3 / 2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s (R.st u).H b w ^ 2 ∂Λ.P) ∧
      (u = 10 / D.kappa * Real.log (D.L Ccut t) → ∀ᵐ w ∂Λ.P, |(R.st u).H w - D.F (Λ.lab w)| ≤
        cP Ccut t C * t ^ (1 / 2 : ℝ) + (D.L Ccut t ^ 10)⁻¹ * |D.F (Λ.lab w)| + √2 * (D.L Ccut t ^ 4)⁻¹) := by
  obtain ⟨Cc, h0⟩ := integral_equation_all s hcs
  obtain ⟨Cc₂, K₂, Cc20, K20, hc2⟩ := cut_curve D 2 two_ne_zero
  obtain ⟨Cc₄, K₄, Cc40, K40, hc4⟩ := cut_curve D 400 (by norm_num)
  refine ⟨max Cc (max Cc₂ Cc₄), fun Ccut hC => ?_⟩
  have hC2 : Cc₂ ≤ Ccut := (le_max_left _ _).trans ((le_max_right _ _).trans hC)
  have hC4 : Cc₄ ≤ Ccut := (le_max_right _ _).trans ((le_max_right _ _).trans hC)
  have C0 : 0 < Ccut := Cc20.trans_le hC2
  obtain ⟨C₁, t₁, t10, h1⟩ := h0 Ccut ((le_max_left _ _).trans hC)
  obtain ⟨C₂, t₂, t20, h2⟩ := tracking s hcs Ccut
  obtain ⟨Cg, t₃, t30, h3⟩ := tracking_coefficients s hcs Ccut
  obtain ⟨κ0, -, hρc⟩ := rho_curve D
  have pa : ∀ C, Pl Ccut fun t => |cP Ccut t C| := fun C => (Pl.self C).mono fun t _ => (abs_abs _).le
  -- the two polylogarithmic factors
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, ∀ t, S t = 10 / D.kappa * EndText.cutL Ccut t := ⟨_, fun _ => rfl⟩
  have pS : Pl Ccut S := by rw [funext hS]; exact (Pl.const _).mul Pl.cut
  have p1 := pa C₁
  have p2 := pa C₂
  obtain ⟨P₁, hP₁⟩ : ∃ P : ℝ → ℝ, ∀ t, P t = (1 + (S t + 1) * |cP Ccut t C₁| + |C₂| * √K₂ * S t) * (1 + EndText.cutL Ccut t) ^ ((|C₂| + D.kappa) * (10 / D.kappa)) := ⟨_, fun _ => rfl⟩
  have pP₁ : Pl Ccut P₁ := by
    rw [funext hP₁]
    exact (((Pl.const _).add ((pS.add (Pl.const _)).mul p1)).add ((Pl.const _).mul pS)).mul (Pl.rpow_one_add _)
  obtain ⟨P₂, hP₂⟩ : ∃ P : ℝ → ℝ, ∀ t, P t = (1 + (S t + 1) * |cP Ccut t C₁| + |cP Ccut t C₂| * (P₁ t + √K₂) * S t) * (1 + EndText.cutL Ccut t) ^ (D.kappa * (10 / D.kappa)) := ⟨_, fun _ => rfl⟩
  have pP₂ : Pl Ccut P₂ := by
    rw [funext hP₂]
    exact (((Pl.const _).add ((pS.add (Pl.const _)).mul p1)).add ((p2.mul (pP₁.add (Pl.const _))).mul pS)).mul (Pl.rpow_one_add _)
  obtain ⟨C, -, hP⟩ : Pl Ccut fun t => |P₁ t| + |P₂ t| := (pP₁.mono fun t _ => (abs_abs _).le).add (pP₂.mono fun t _ => (abs_abs _).le)
  set n : ℝ := (Fintype.card s.idxR : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have c0 := hcs.1
  obtain ⟨t₄, t40, h4⟩ := ((Pl.self (Ccut := Ccut) C).add (Pl.const √K₂)).small (s := 1 / 2) (by norm_num) (show (0 : ℝ) < min (1 / 4) (1 / 2 * cs / ((|Cg| + 1) * (n + 1))) by positivity)
  obtain ⟨t₅, t50, t51, h5⟩ := cut_large C0 (2 * ((∑ ij, |nodeF D.h D.S D.S' ij|) + 1))
  refine ⟨C, min (min t₁ t₂) (min (min t₃ t₄) (min t₅ ((1 / 4) ^ 400 / (K₄ + 1)))), lt_min (lt_min t10 t20) (lt_min (lt_min t30 t40) (lt_min t50 (by positivity))), fun t ht ht₁ Λ T R ρ hρ u hu huS => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, ⟨g1, g2⟩, ⟨g3, g4⟩, g5, g6⟩ := ht
  have t1 : t < 1 := g5.trans_le t51
  have hL := h5 t ⟨t0, g5⟩
  have F0 : 0 ≤ ∑ ij, |nodeF D.h D.S D.S' ij| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have L1 : 1 ≤ EndText.cutL Ccut t := by linarith
  have L0 : 0 ≤ EndText.cutL Ccut t := by linarith
  have h4 := h4 t ⟨t0, g4⟩ L0
  have hP := hP t L0
  have eS := hS t
  have eP₁ := hP₁ t
  have eP₂ := hP₂ t
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = t ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := by rw [hτ]; exact Real.rpow_nonneg t0.le _
  rw [← hτ] at h4 ⊢
  have x1 : t ^ 26 ≤ τ := by
    rw [hτ, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge t0 t1.le (by norm_num)
  have a0 : 0 ≤ 10 / D.kappa := by positivity
  have uS : u ≤ S t := by
    rw [eS]
    exact huS.trans (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)) a0)
  have rr : ∀ r ∈ Icc 0 T, ρ r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨(hρc ρ hρ r hr.1).1.1, (hρc ρ hρ r hr.1).1.2.le⟩
  have hInt := (R.integral_from (h1 t ⟨t0, g1⟩ ht₁ Λ T R) (a := 0) ⟨le_rfl, R.time⟩).mono fun w hw r hr => And.intro (hw r hr).1 ((hw r hr).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self (cP Ccut t C₁)) (Real.rpow_nonneg t0.le (1 / 2))) (show 0 ≤ r - 0 + 1 by linarith [hr.1])))
  rw [← hτ] at hInt
  have hγ : ∀ ρ, MemLp (fun w => D.YL (EndText.cutL Ccut t) ρ (Λ.lab w) - D.Y ρ (Λ.lab w)) 2 Λ.P ∧
      √(∫ w, (D.YL (EndText.cutL Ccut t) ρ (Λ.lab w) - D.Y ρ (Λ.lab w)) ^ 2 ∂Λ.P) ≤ √K₂ * τ := fun ρ => by
    obtain ⟨i1, i2⟩ := hc2 Ccut hC2 t ⟨t0, t1⟩ Λ ρ
    simp only [sq_abs] at i1 i2
    refine ⟨(memLp_two_iff_integrable_sq ((aemeas_YL Λ _ ρ).sub (aemeas_curve Λ ρ))).2 i1, ?_⟩
    rw [hτ, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul K20]
    exact Real.sqrt_le_sqrt i2
  have trk := fun r (hr : r ∈ Icc 0 T) => h2 t ⟨t0, g2⟩ (ρ r) (rr r hr) Λ (R.st r).H (R.st r).last
  have fol := R.follow hρ (L := EndText.cutL Ccut t) (U := u) (δ₁ := |cP Ccut t C₁| * τ) (γ := √K₂ * τ) (C := |C₂|) (M := |cP Ccut t C₂|) hu L0 rfl t0.le (by positivity) (by positivity) (abs_nonneg _) (abs_nonneg _)
    hInt hγ fun r hr => ⟨(trk r hr).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)),
      (trk r hr).2.mono fun w hw => hw.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))⟩
  obtain ⟨k1, k2⟩ := follow_const hu.1 uS τ0 (pow_nonneg t0.le 26) x1 (abs_nonneg (cP Ccut t C₁)) (abs_nonneg C₂) (abs_nonneg (cP Ccut t C₂)) (Real.sqrt_nonneg K₂) (Real.exp_pos ((|C₂| + D.kappa) * u)).le (Real.exp_pos (D.kappa * u)).le
    (exp_log_le L1 a0 (add_nonneg (abs_nonneg C₂) κ0.le) huS) (exp_log_le L1 a0 κ0.le huS)
  rw [← eP₁] at k1 k2
  rw [← eP₂] at k2
  have u1 : u ∈ Icc 0 u := ⟨hu.1, le_rfl⟩
  have q1 : P₁ t * τ ≤ cP Ccut t C * τ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self (P₁ t), abs_nonneg (P₂ t), le_abs_self (|P₁ t| + |P₂ t|)]) τ0
  have q2 : P₂ t * τ ≤ cP Ccut t C * τ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self (P₂ t), abs_nonneg (P₁ t), le_abs_self (|P₁ t| + |P₂ t|)]) τ0
  have r1 := (fol.1 u u1).trans (k1.trans q1)
  have r2 := (fol.2 u u1).mono fun w hw => hw.trans (k2.trans q2)
  refine ⟨r1, r2, ?_⟩
  -- the consequences
  have cC : 0 ≤ cP Ccut t C := (abs_nonneg _).trans hP
  have rk0 := Real.sqrt_nonneg K₂
  have e4 := (mul_le_mul_of_nonneg_right (le_abs_self _) τ0).trans h4
  have cτ := mul_nonneg cC τ0
  have kτ := mul_nonneg rk0 τ0
  have near : √(∫ w, ((R.st u).H w - D.Y (ρ u) (Λ.lab w)) ^ 2 ∂Λ.P) ≤ (cP Ccut t C + √K₂) * τ := by
    have mH := (R.memLp_H u).aestronglyMeasurable
    have m1 : MemLp (fun w => (R.st u).H w - D.YL (EndText.cutL Ccut t) (ρ u) (Λ.lab w)) 2 Λ.P := MemLp.of_bound (mH.sub (aemeas_YL Λ _ _)) _ (r2.mono fun w hw => (Real.norm_eq_abs _).trans_le hw)
    have := sqrt_integral_add_le (f := fun w => (R.st u).H w - D.Y (ρ u) (Λ.lab w)) m1 (hγ (ρ u)).1 (.of_forall fun w => le_trans (le_of_eq (congrArg abs (by ring))) (abs_add_le _ _)) (mH.sub (aemeas_curve Λ _))
    refine this.trans ((add_le_add r1 (hγ (ρ u)).2).trans (le_of_eq (by ring)))
  have cut4 : eLpNorm (fun w => D.YL (EndText.cutL Ccut t) (ρ u) (Λ.lab w) - D.Y (ρ u) (Λ.lab w)) 400 Λ.P ≤ ENNReal.ofReal (1 / 4) := by
    obtain ⟨i1, i2⟩ := hc4 Ccut hC4 t ⟨t0, t1⟩ Λ (ρ u)
    refine (eLpNorm_400_le ((aemeas_YL Λ _ _).sub (aemeas_curve Λ _)) (by norm_num) i1 (i2.trans ?_)).2
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (1 / 4) ^ 400 := ⟨_, rfl⟩
    rw [← hz] at g6 ⊢
    rw [lt_div_iff₀ (by linarith)] at g6
    linarith
  have G := (h3 t ⟨t0, g3⟩ (ρ u) (rr u hu) Λ (R.st u).H (R.st u).last).2.2.2.1
  have hG : ∀ γ γ' : s.idxR, |Λ.gram s (R.st u).H γ γ' - Λ.gram s (fun w => D.Y (ρ u) (Λ.lab w)) γ γ'| ≤ |Cg| * ((cP Ccut t C + √K₂) * τ) := fun γ γ' =>
    (G γ γ').trans (mul_le_mul (le_abs_self _) near (Real.sqrt_nonneg _) (abs_nonneg _))
  have hd : |Cg| * ((cP Ccut t C + √K₂) * τ) * Fintype.card s.idxR ≤ 1 / 2 * cs := by
    have a1 := e4.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at a1
    refine le_trans ?_ a1
    have a2 : |Cg| * n ≤ (|Cg| + 1) * (n + 1) := mul_le_mul (by linarith) (by linarith) n0 (by positivity)
    have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ (cP Ccut t C + √K₂) * τ by positivity)
    linarith
  obtain ⟨b1, b2, b3⟩ := near_curve s hcs (R.st u).last.meas (R.memLp_H u) L0 (rr u hu) r2 ((by linarith [e4.trans (min_le_left _ _)] : cP Ccut t C * τ ≤ 1 / 4)) hL cut4 hG hd
  refine ⟨b1, b2, b3, fun hS' => ?_⟩
  have end1 : 1 - ρ u ≤ (EndText.cutL Ccut t ^ 10)⁻¹ := by
    refine (hρc ρ hρ u hu.1).2.1.trans (le_of_eq ?_)
    have e5 : -D.kappa * u = -Real.log (EndText.cutL Ccut t ^ 10) := by
      rw [Real.log_pow, hS']
      change -D.kappa * (10 / D.kappa * Real.log (EndText.cutL Ccut t)) = _
      have e6 : D.kappa * (10 / D.kappa) = 10 := mul_div_cancel₀ 10 κ0.ne'
      rw [← mul_assoc, neg_mul, e6]
      push_cast; ring
    rw [e5, Real.exp_neg, Real.exp_log (by positivity)]
  filter_upwards [r2] with w hw
  have a1 := D.YL_end L1 (rr u hu) end1 (Λ.lab w)
  calc |(R.st u).H w - D.F (Λ.lab w)| = |((R.st u).H w - D.YL (EndText.cutL Ccut t) (ρ u) (Λ.lab w)) + (D.YL (EndText.cutL Ccut t) (ρ u) (Λ.lab w) - D.F (Λ.lab w))| := by rw [sub_add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hw a1)
    _ = _ := (add_assoc _ _ _).symm

end SGF.SlowText.Data
