module
public import SinkhornGradientFlow.Nested.MeshLarge
public import SinkhornGradientFlow.Background.Jets
import SinkhornGradientFlow.Nested.MeshFactors
import SinkhornGradientFlow.Nested.MeshTruncate
import SinkhornGradientFlow.Nested.MeshLow
import SinkhornGradientFlow.Background.CutSite

/-! # N219: the residual

Manuscript, l. 10204-10214. With `E(z) = e^{-|αz|²/2}` the residual is a quotient with denominator `ρ_R(αz) = E G` and with the numerator
`(E F - (H c_X)(αz)) + (ρ_X - ρ_R)(αz) + (H[u T_a μ_X] - ρ_X)(αz) + ℓ P_t(z/a) (Ψ_X - ρ_R)(αz)`. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped Nat ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

/-- a dilation with factor at most one keeps the bounds of the derivatives -/
theorem jetLe_dil {n : ℕ} {f : E d → ℝ} {α C : ℝ} {z : E d} (h : JetLe n f (α • z) C) (hf : ContDiff ℝ ∞ f) (h0 : 0 ≤ α) (h1 : α ≤ 1) : JetLe n (fun z => f (α • z)) z C := by
  have := JetLe.comp_clm (α • ContinuousLinearMap.id ℝ (E d)) le_rfl (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg h0]; gcongr) (y := z) (C := C) (by simpa using h) hf
  simpa using this

/-- the numerator of the residual -/
theorem Rem_eq (D : Par d N) (ϑ χ : E d → ℝ) (e a α : ℝ) (v : E d → ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) (hα : α ≠ 0) (z : E d) (hG : D.ρR e a α v X (α • z) ≠ 0)
    (hH : heat 1 (D.cX ϑ e a α v X f) (α • z) = heat 1 (fun w => uu e α v w * D.Tμ ϑ a X w) (α • z) + D.l a * (D.Ψ χ e a α v X (α • z) * D.P (D.t a) ((α * a)⁻¹ • α • z))) :
    D.Rem ϑ e a α v X f z = ((Real.exp (-‖α • z‖ ^ 2 / 2) * D.FD ϑ e a α v X f z - heat 1 (D.cX ϑ e a α v X f) (α • z)) + (D.ρ e a α v X (α • z) - D.ρR e a α v X (α • z)) +
      (heat 1 (fun w => uu e α v w * D.Tμ ϑ a X w) (α • z) - D.ρ e a α v X (α • z)) +
      D.l a * (D.P (D.t a) (a⁻¹ • z) * ((D.Ψ χ e a α v X (α • z) - D.ρ e a α v X (α • z)) + (D.ρ e a α v X (α • z) - D.ρR e a α v X (α • z))))) / D.ρR e a α v X (α • z) := by
  have hs : (α * a)⁻¹ • α • z = a⁻¹ • z := by rw [smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hα, one_mul]
  rw [hs] at hH
  obtain ⟨h1, -⟩ := transforms_eq D ϑ e a α v X f z
  have hE := Real.exp_pos (-‖α • z‖ ^ 2 / 2)
  have hGD : D.GD e a α v X z ≠ 0 := fun h => hG (by rw [← h1, h, mul_zero])
  rw [Par.Rem, hH, ← h1]
  field_simp
  ring

/-- the linear part of the heat flow of `c_X` -/
theorem heat_cX {D : Par d N} {ϑ χ : E d → ℝ} {e a α : ℝ} {v : E d → ℝ} {X : Fin N × D.𝓛 → E d} {f : E d → ℝ} (hf : D.IsInverse χ e a α v X f) {U C : ℝ}
    (hu : Continuous (uu e α v)) (hT : Continuous (D.Tμ ϑ a X)) (h1 : ∀ x, |uu e α v x| ≤ U) (h2 : ∀ x, |D.Tμ ϑ a X x| ≤ C) (y : E d) :
    heat 1 (D.cX ϑ e a α v X f) y = heat 1 (fun w => uu e α v w * D.Tμ ϑ a X w) y + D.l a * (D.Ψ χ e a α v X y * D.P (D.t a) ((α * a)⁻¹ • y)) := by
  obtain ⟨⟨K, m, hb⟩, h3⟩ := hf
  have hb' : Arr.HasBand (max K 0) (max m 0) f := Arr.HasBand.mono hb (le_max_left _ _) (le_max_left _ _)
  have hfc : Continuous f := (hb'.contDiff (n := 0)).continuous
  have hfb := hb'.abs_le (le_max_right _ _) (le_max_right _ _)
  have h4 : ∀ x, |uu e α v x * D.Tμ ϑ a X x| ≤ U * C := fun x => by
    rw [abs_mul]; exact mul_le_mul (h1 x) (h2 x) (abs_nonneg _) ((abs_nonneg _).trans (h1 x))
  have h5 := heat_sub_bdd (p := D.cX ϑ e a α v X f) (q := fun w => uu e α v w * D.Tμ ϑ a X w) (A := U * C + |D.l a| * max m 0) (B := U * C)
    ((hu.mul hT).add (continuous_const.mul hfc)) (hu.mul hT) (fun x => by
      refine (abs_add_le _ _).trans (add_le_add (h4 x) ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfb x) (abs_nonneg _)) h4 y
  have h6 : (fun x => D.cX ϑ e a α v X f x - uu e α v x * D.Tμ ϑ a X x) = fun x => D.l a * f x := by funext x; rw [Par.cX]; ring
  have h7 : heat 1 (fun x => D.l a * f x) y = D.l a * heat 1 f y := integral_const_mul _ _
  rw [h6, h7, h3] at h5
  linarith

/-- the denominator on the box, with its derivatives -/
theorem denominator {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    ∃ m C : ℝ, 0 < m ∧ m ≤ 1 ∧ 1 ≤ C ∧ Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ z ∈ D.box e a,
      m ≤ D.ρR e a α v X (α • z) ∧ JetLe 2 (fun z => D.ρR e a α v X (α • z)) z C := by
  have hD := hF.ok
  have hK0 := hD.KK_pos k
  obtain ⟨C₁, hL⟩ := hB v hv
  obtain ⟨CF, hfac⟩ := factor_bound hF hlam 2 hv
  obtain ⟨m, C, hm, hbdd⟩ := factors_bounded hF hlam k hv
  obtain ⟨m', U, K₀, hm', hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  have hθ := hD.θ₀_pos
  have r1 := eventually_pow_exp d (show D.θ₀ ^ 2 / 4 < D.θ₀ ^ 2 / 2 by have := pow_pos hθ 2; linarith)
  have r2 := eventually_pow_exp 1 (show 0 < D.θ₀ ^ 2 / 4 by positivity)
  set m₀ := min (m / 2) 1
  have r3 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ≤ min 1 (m₀ / (|C₁| + 1)) := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < min 1 (m₀ / (|C₁| + 1)) by positivity)] with a h using h.2.le
  refine ⟨m₀, |CF| + U + 2, by positivity, min_le_right _ _, by linarith [abs_nonneg CF], ?_⟩
  refine (((hL.and (hfac _ hK0)).and (hbdd.and (factors_smooth hF hlam k hv))).and ((along_band h3 hlam _).and ((Along.of_scale hK0 (r1.and (r2.and r3))).and
    ((exists_inverse hF hlam hv).choose_spec _ hK0)))).mono hK0 fun e a α he ha hα hα1 _ ⟨⟨⟨h4, h5⟩, ⟨_, h6⟩, h7⟩, h8, ⟨h9, h10, h11⟩, h12⟩ X hX z hz => ?_
  obtain ⟨f, hf, -⟩ := h12 X hX
  obtain ⟨-, s2, s3, -⟩ := h7 X hX
  have hu : ContDiff ℝ ∞ (uu e α v) := h8.contDiff
  obtain ⟨g1, g2⟩ := heat_jet hu (k := 2) (A := U) (fun j => ⟨_, fun x => h8.norm_iteratedFDeriv_le zero_le_one hU.le j x⟩) fun j _ x =>
    (h8.norm_iteratedFDeriv_le zero_le_one hU.le j x).trans_eq (by rw [one_pow, one_mul])
  have e1 : D.θ₀ ^ 2 / (2 * a ^ 2) = D.θ₀ ^ 2 / 2 / a ^ 2 := by field_simp
  have hsm : C₁ * a⁻¹ ^ d * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) ≤ m₀ := by
    rw [e1, mul_assoc]
    have h13 : Real.exp (-(D.θ₀ ^ 2 / 4 / a ^ 2)) ≤ a := by
      rw [zero_div, neg_zero, Real.exp_zero, pow_one, inv_mul_le_iff₀ ha, mul_one] at h10; exact h10
    have h14 : (|C₁| + 1) * a ≤ m₀ := by have := (h11.trans (min_le_right _ _)); rw [le_div_iff₀ (by positivity)] at this; linarith
    have h15 := mul_le_mul_of_nonneg_left (h9.trans h13) (abs_nonneg C₁)
    have h16 : C₁ * (a⁻¹ ^ d * Real.exp (-(D.θ₀ ^ 2 / 2 / a ^ 2))) ≤ |C₁| * (a⁻¹ ^ d * Real.exp (-(D.θ₀ ^ 2 / 2 / a ^ 2))) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith
  have hj : JetLe 2 (fun z => D.ρ e a α v X (α • z) - D.ρR e a α v X (α • z)) z m₀ := fun i hi =>
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (h4 X hX f hf z hz i hi)).trans hsm
  have hρ : JetLe 2 (D.ρ e a α v X) (α • z) (|CF| + U) := by
    have q1 : JetLe 2 (fun y => D.ρ e a α v X y - heat 1 (uu e α v) y) (α • z) |CF| := fun i hi => by
      refine ((h5 X hX f hf i hi _).2).trans ?_
      have : Real.exp (-(D.b / 2 / a ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := hD.b_pos; positivity))
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg _) this)
    have q2 : JetLe 2 (heat 1 (uu e α v)) (α • z) U := fun i hi => g2 i hi _
    simpa using q1.add q2 (s2.sub g1) g1
  have hρ' := jetLe_dil hρ s2 hα.le hα1.le
  have c1 : ContDiff ℝ ∞ fun z : E d => D.ρ e a α v X (α • z) := s2.comp (contDiff_id.const_smul α)
  have c2 : ContDiff ℝ ∞ fun z : E d => D.ρR e a α v X (α • z) := s3.comp (contDiff_id.const_smul α)
  constructor
  · have h17 := (abs_le.1 hj.abs_le).2
    have h18 := (h6 X hX f hf (α • z)).2.2.1
    have h19 : m₀ ≤ m / 2 := min_le_left _ _
    linarith
  · have h20 := hρ'.sub hj c1 (c1.sub c2)
    simp only [sub_sub_cancel] at h20
    exact h20.mono (by have : m₀ ≤ 1 := min_le_right _ _; linarith)

/-- **l. 10204–10214**: the residual in `C²` on the box, with the two positive exponents -/
theorem residual {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) :
    0 < (D.θ₀ ^ 2 - D.us ^ 2) / 2 - (D.B + 2 * D.L₁) * D.b ∧ 0 < D.δ ^ 2 / 16 - (D.J + 2 * D.L₁) * D.b ∧ ∃ C' : ℝ, ∀ v : E d → ℝ, IsBandLimitedFactor v → ∃ C : ℝ,
      Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ z ∈ D.box e a, ∀ i ≤ 2,
        ‖iteratedFDeriv ℝ i (D.Rem ϑ e a α v X f) z‖ ≤ D.l a * D.r a ^ 2 * (C * a⁻¹ ^ C' * (Real.exp (-(((D.θ₀ ^ 2 - D.us ^ 2) / 2 - (D.B + 2 * D.L₁) * D.b) / a ^ 2)) +
          Real.exp (-((D.δ ^ 2 / 16 - (D.J + 2 * D.L₁) * D.b) / a ^ 2)))) := by
  have hD := hF.ok
  have hK0 := hD.KK_pos k
  have hb := hD.b_pos
  refine ⟨by linarith [hD.b_low], by linarith [hD.b_high], ?_⟩
  obtain ⟨Ch, hhigh⟩ := high_frequency hF hlam 2
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨CT, hCT, hT⟩ := hD.smooth_Tμ hF.symϑ W
  refine ⟨d + |Ch| + 2, fun v hv => ?_⟩
  obtain ⟨C₂, hhigh⟩ := hhigh v hv
  obtain ⟨C₁, hL⟩ := hB v hv
  obtain ⟨m, Dc, hm, hm1, hDc, hden⟩ := denominator hF hlam k hB hv
  obtain ⟨m', U, K₀, hm', hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  have hCP := hD.C_pos
  set Mp := (1 + √D.n₀) ^ 2 * D.C with hMp
  set Q := (2 : ℝ) ^ 2 * (2 ! * (2 ! * m⁻¹ ^ (2 + 1)) * Dc ^ 2) with hQ
  refine ⟨Q * (2 * |C₁| + |C₂| + 4 * Mp * (|C₂| + |C₁|)), ?_⟩
  refine (((hL.and (hhigh _ hK0)).and (hden.and (factors_smooth hF hlam k hv))).and ((along_band h3 hlam _).and ((Along.of_scale hK0 hW).and
    ((Along.of_scale hK0 (hD.tendsto_t.eventually hD.interp)).and (along_second hF hlam k hv hD.B₀_pos))))).mono hK0
    fun e a α he ha hα hα1 _ ⟨⟨⟨h4, h5⟩, h6, h7⟩, h8, h9, h10, h11⟩ X hX f hf z hz => ?_
  obtain ⟨s1, s2, s3, s4, -, s5⟩ := h7 X hX
  obtain ⟨-, s6⟩ := s5 f hf
  obtain ⟨-, -, -, hpos, -, -⟩ := h11 X hX
  obtain ⟨-, t2⟩ := hT a h9 X (hX.le h9)
  obtain ⟨d1, d2⟩ := h6 X hX z hz
  have hu : ContDiff ℝ ∞ (uu e α v) := h8.contDiff
  have ha1 : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 h9.2.1
  have ht := Par.t_pos (D := D) a
  have hl := Par.l_pos (D := D) a
  have hr := Par.r_pos (D := D) a
  have hαs : ContDiff ℝ ∞ fun z : E d => α • z := contDiff_id.const_smul α
  -- the two heat flows
  have hcX := heat_cX (ϑ := ϑ) hf hu.continuous s1.continuous (fun x => h2 _) t2
  set H₁ := heat 1 fun w => uu e α v w * D.Tμ ϑ a X w with hH₁
  have hPc : ContDiff ℝ ∞ fun y : E d => D.P (D.t a) ((α * a)⁻¹ • y) := by
    have := Cut.hasBand_trigPoly h10.1 (B := fun y => (α * a)⁻¹ • y) (B' := fun l => (α * a)⁻¹ • l) (K := (α * a)⁻¹ * √D.n₀) (fun l y => by rw [real_inner_smul_left, real_inner_smul_right]) fun l hl => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have := Real.le_sqrt_of_sq_le hl
      gcongr
    exact this.contDiff
  have cHc : ContDiff ℝ ∞ (heat 1 (D.cX ϑ e a α v X f)) := by
    have hcs := (s5 f hf).1
    obtain ⟨⟨K', m', hb'⟩, -⟩ := hf
    have hb2 : Arr.HasBand (max K' 0) (max m' 0) f := Arr.HasBand.mono hb' (le_max_left _ _) (le_max_left _ _)
    rw [show heat 1 (D.cX ϑ e a α v X f) = _ from funext fun y => heat_eq_gconv _ y]
    refine contDiff_gconv (Cut.hasTail_of_bounded (M := gaussConst (E d) * (U * CT + D.l a * max m' 0)) (continuous_const.mul hcs.continuous) fun x => ?_)
    change |gaussConst (E d) * D.cX ϑ e a α v X f x| ≤ _
    rw [abs_mul, abs_of_pos gaussConst_pos]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) gaussConst_pos.le
    · rw [abs_mul]; exact mul_le_mul (h2 _) (t2 x) (abs_nonneg _) hU.le
    · rw [abs_mul, abs_of_pos hl]; exact mul_le_mul_of_nonneg_left (hb2.abs_le (le_max_right _ _) (le_max_right _ _) x) hl.le
  have cH₁ : ContDiff ℝ ∞ H₁ := by
    have : H₁ = fun y => heat 1 (D.cX ϑ e a α v X f) y - D.l a * (D.Ψ χ e a α v X y * D.P (D.t a) ((α * a)⁻¹ • y)) := by funext y; rw [hcX y]; ring
    rw [this]
    exact cHc.sub (contDiff_const.mul (s4.mul hPc))
  have hP : Arr.HasBand (√D.n₀ * a⁻¹) (D.C * (D.t a)⁻¹ ^ D.J) (fun z => D.P (D.t a) (a⁻¹ • z)) :=
    Cut.hasBand_trigPoly h10.1 (B := fun y => a⁻¹ • y) (B' := fun l => a⁻¹ • l) (fun l y => by rw [real_inner_smul_left, real_inner_smul_right]) fun l hl => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
      have := Real.le_sqrt_of_sq_le hl
      gcongr
  have cP : ContDiff ℝ ∞ (fun z => D.P (D.t a) (a⁻¹ • z)) := hP.contDiff
  have hEc : ContDiff ℝ ∞ fun z : E d => Real.exp (-‖α • z‖ ^ 2 / 2) := (((hαs.norm_sq ℝ).neg).div_const 2).exp
  set x := Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) with hx
  set y := Real.exp (-(D.δ ^ 2 / (16 * a ^ 2))) with hy
  have hx0 : 0 < x := Real.exp_pos _
  have hy0 : 0 < y := Real.exp_pos _
  set A := a⁻¹ ^ ((d : ℝ) + |Ch| + 2) with hA
  have hA0 : 0 < A := by positivity
  have A1 : a⁻¹ ^ d ≤ A ∧ a⁻¹ ^ Ch ≤ A ∧ a⁻¹ ^ 2 * a⁻¹ ^ d ≤ A ∧ a⁻¹ ^ 2 * a⁻¹ ^ Ch ≤ A := by
    have hai : 0 < a⁻¹ := by positivity
    have h0 := abs_nonneg Ch
    have h0' := le_abs_self Ch
    have h0'' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    simp only [← Real.rpow_natCast, ← Real.rpow_add hai, hA]
    refine ⟨Real.rpow_le_rpow_of_exponent_le ha1 (by linarith), Real.rpow_le_rpow_of_exponent_le ha1 (by linarith), Real.rpow_le_rpow_of_exponent_le ha1 (by push_cast; linarith),
      Real.rpow_le_rpow_of_exponent_le ha1 (by push_cast; linarith)⟩
  obtain ⟨A1, A2, A3, A4⟩ := A1
  have b1 : C₁ * a⁻¹ ^ d * x ≤ |C₁| * a⁻¹ ^ d * x := by gcongr; exact le_abs_self _
  have b2 : ∀ q : ℝ, 0 < q → C₂ * a⁻¹ ^ Ch * q ≤ |C₂| * a⁻¹ ^ Ch * q := fun q hq => by gcongr; exact le_abs_self _
  -- the pieces
  have j1 : JetLe 2 (fun z => Real.exp (-‖α • z‖ ^ 2 / 2) * D.FD ϑ e a α v X f z - heat 1 (D.cX ϑ e a α v X f) (α • z)) z (|C₁| * a⁻¹ ^ d * x) := fun i hi =>
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (h4 X hX f hf z hz i hi)).trans b1
  have j2 : JetLe 2 (fun z => D.ρ e a α v X (α • z) - D.ρR e a α v X (α • z)) z (|C₁| * a⁻¹ ^ d * x) := fun i hi =>
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (h4 X hX f hf z hz i hi)).trans b1
  have j3 : JetLe 2 (fun z => H₁ (α • z) - D.ρ e a α v X (α • z)) z (|C₂| * a⁻¹ ^ Ch * x) :=
    jetLe_dil (f := fun y => H₁ y - D.ρ e a α v X y) (fun i hi => ((h5 X hX (α • z)).1 i hi).trans (b2 x hx0)) (cH₁.sub s2) hα.le hα1.le
  have j4 : JetLe 2 (fun z => D.Ψ χ e a α v X (α • z) - D.ρ e a α v X (α • z)) z (|C₂| * a⁻¹ ^ Ch * y) :=
    jetLe_dil (f := fun y => D.Ψ χ e a α v X y - D.ρ e a α v X y) (fun i hi => ((h5 X hX (α • z)).2 i hi).trans (b2 y hy0)) (s4.sub s2) hα.le hα1.le
  have j5 : JetLe 2 (fun z => D.P (D.t a) (a⁻¹ • z)) z (Mp * a⁻¹ ^ 2 * (D.t a)⁻¹ ^ D.J) := fun i hi => by
    refine (hP.norm_iteratedFDeriv_le (by positivity) (by positivity) i z).trans ?_
    have q1 : (√D.n₀ * a⁻¹) ^ i ≤ ((1 + √D.n₀) * a⁻¹) ^ 2 := by
      have := Real.sqrt_nonneg D.n₀
      refine (pow_le_pow_left₀ (by positivity) (by gcongr; linarith) i).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) ha1) hi)
    calc _ ≤ ((1 + √D.n₀) * a⁻¹) ^ 2 * (D.C * (D.t a)⁻¹ ^ D.J) := by gcongr
      _ = _ := by rw [hMp]; ring
  have c1 : ContDiff ℝ ∞ fun z : E d => D.ρ e a α v X (α • z) := s2.comp hαs
  have c2 : ContDiff ℝ ∞ fun z : E d => D.ρR e a α v X (α • z) := s3.comp hαs
  have c3 : ContDiff ℝ ∞ fun z : E d => D.Ψ χ e a α v X (α • z) := s4.comp hαs
  have c4 : ContDiff ℝ ∞ fun z : E d => H₁ (α • z) := cH₁.comp hαs
  have c5 : ContDiff ℝ ∞ fun z : E d => heat 1 (D.cX ϑ e a α v X f) (α • z) := cHc.comp hαs
  have cE := (hEc.mul s6).sub c5
  have j6 := (j5.mul (j4.add j2 (c3.sub c1) (c1.sub c2)) cP ((c3.sub c1).add (c1.sub c2))).const_mul (D.l a) (cP.mul ((c3.sub c1).add (c1.sub c2)))
  have j7 := ((j1.add j2 cE (c1.sub c2)).add j3 (cE.add (c1.sub c2)) (c4.sub c1)).add j6 ((cE.add (c1.sub c2)).add (c4.sub c1))
    (contDiff_const.mul (cP.mul ((c3.sub c1).add (c1.sub c2))))
  have j8 := j7.div d2 (((cE.add (c1.sub c2)).add (c4.sub c1)).add (contDiff_const.mul (cP.mul ((c3.sub c1).add (c1.sub c2))))) c2 (fun z => hpos _) hm hm1 d1 hDc
  have hfun : D.Rem ϑ e a α v X f = _ := funext fun z => Rem_eq D ϑ χ e a α v X f hα.ne' z (hpos _).ne' (hcX _)
  intro i hi
  rw [hfun]
  refine (j8 i hi).trans ?_
  -- the exponents
  set x' := Real.exp (-(((D.θ₀ ^ 2 - D.us ^ 2) / 2 - (D.B + 2 * D.L₁) * D.b) / a ^ 2)) with hx'
  set y' := Real.exp (-((D.δ ^ 2 / 16 - (D.J + 2 * D.L₁) * D.b) / a ^ 2)) with hy'
  have hr2 : D.r a ^ 2 = Real.exp (-(2 * D.L₁ * D.b / a ^ 2)) := by rw [Par.r_eq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have E1 : x = D.l a * D.r a ^ 2 * x' := by
    rw [hr2, Par.l_eq, hx, hx', ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have E2 : D.l a * (D.t a)⁻¹ ^ D.J * y = D.l a * D.r a ^ 2 * y' := by
    rw [hr2, Par.inv_t_pow, mul_assoc, mul_assoc, hy, hy', ← Real.exp_add, ← Real.exp_add]; congr 2; field_simp; ring
  have E3 : D.l a * (D.t a)⁻¹ ^ D.J ≤ 1 := by
    have h12 := Par.l_mul D a
    have h13 : 1 ≤ Real.exp (D.us ^ 2 / (2 * a ^ 2)) := Real.one_le_exp (by positivity)
    have h14 : Real.exp (-((D.B - D.J) * D.b / a ^ 2)) ≤ 1 := by
      have : 0 ≤ D.B - D.J := by linarith [hD.B_gt]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h15 : 0 ≤ D.l a * (D.t a)⁻¹ ^ D.J := by positivity
    exact (le_mul_of_one_le_right h15 h13).trans (h12.le.trans h14)
  have hQ0 : 0 ≤ Q := by positivity
  have hMp0 : 0 ≤ Mp := by positivity
  set LJ := D.l a * (D.t a)⁻¹ ^ D.J with hLJ
  have hLJ0 : 0 ≤ LJ := by positivity
  rw [abs_of_pos hl]
  calc _ = Q * (2 * |C₁| * (a⁻¹ ^ d * x) + |C₂| * (a⁻¹ ^ Ch * x) + 4 * Mp * (|C₂| * ((a⁻¹ ^ 2 * a⁻¹ ^ Ch) * (LJ * y)) + |C₁| * ((a⁻¹ ^ 2 * a⁻¹ ^ d) * (LJ * x)))) := by rw [hQ, hLJ]; ring
    _ ≤ Q * (2 * |C₁| * (A * x) + |C₂| * (A * x) + 4 * Mp * (|C₂| * (A * (LJ * y)) + |C₁| * (A * (1 * x)))) := by gcongr
    _ = Q * (A * ((2 * |C₁| + |C₂| + 4 * Mp * |C₁|) * x + 4 * Mp * |C₂| * (LJ * y))) := by ring
    _ = Q * (A * ((2 * |C₁| + |C₂| + 4 * Mp * |C₁|) * (D.l a * D.r a ^ 2 * x') + 4 * Mp * |C₂| * (D.l a * D.r a ^ 2 * y'))) := by rw [E2, ← E1]
    _ ≤ Q * (A * ((2 * |C₁| + |C₂| + 4 * Mp * (|C₂| + |C₁|)) * (D.l a * D.r a ^ 2 * x') + (2 * |C₁| + |C₂| + 4 * Mp * (|C₂| + |C₁|)) * (D.l a * D.r a ^ 2 * y'))) := by
      have p1 : 0 ≤ Mp * |C₂| := by positivity
      have p2 : 0 ≤ Mp * |C₁| := by positivity
      have p3 := abs_nonneg C₁
      have p4 := abs_nonneg C₂
      have p5 : 0 ≤ D.l a * D.r a ^ 2 * x' := by positivity
      have p6 : 0 ≤ D.l a * D.r a ^ 2 * y' := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (by linarith) p5) (mul_le_mul_of_nonneg_right (by linarith) p6)) hA0.le) hQ0
    _ = _ := by ring
end SGF.MeshText
