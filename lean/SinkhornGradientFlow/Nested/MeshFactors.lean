module
public import SinkhornGradientFlow.Nested.MeshInverse
import SinkhornGradientFlow.Nested.MeshMass
import SinkhornGradientFlow.Nested.MeshLow
import SinkhornGradientFlow.Nested.MeshLower
import SinkhornGradientFlow.Flow.AverageLimit

/-! # N217: the bounds of the two factors

Manuscript, (sh:factor-bound), l. 10097-10114, with `η = b/2`: `c_X - u = u (T_a μ_X - 1) + ℓ f` and
`ρ_X - H u = H[u (T_a μ_X - 1)] - (H[u T_a μ_X] - ρ_X)`. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

/-- derivatives of a product -/
theorem norm_mul_jet {p q : E d → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) {A B : ℝ} (hA : 0 ≤ A) {i : ℕ} {x : E d} (h1 : ∀ j ≤ i, ‖iteratedFDeriv ℝ j p x‖ ≤ A)
    (h2 : ∀ j ≤ i, ‖iteratedFDeriv ℝ j q x‖ ≤ B) : ‖iteratedFDeriv ℝ i (fun x => p x * q x) x‖ ≤ 2 ^ i * (A * B) := by
  refine (norm_iteratedFDeriv_mul_le (n := i) hp hq x (by exact_mod_cast le_top)).trans ?_
  calc _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (A * B) := Finset.sum_le_sum fun j hj => by
        have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (h1 j hj') (h2 _ (Nat.sub_le _ _)) (norm_nonneg _) hA) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose i

/-- the heat flow does not increase the bounds of the derivatives -/
theorem heat_jet {p : E d → ℝ} (hp : ContDiff ℝ ∞ p) (hb : ∀ j, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j p x‖ ≤ C) {k : ℕ} {A : ℝ} (h : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j p x‖ ≤ A) :
    ContDiff ℝ ∞ (heat 1 p) ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (heat 1 p) x‖ ≤ A := by
  choose C hC using hb
  obtain ⟨h1, h2⟩ := jets_heat hp (C := fun j => if j ≤ k then A else C j) (fun j x => by
    split_ifs with hj
    · exact h j hj x
    · exact hC j x) 1 1 (by simp)
  simp only [one_smul] at h1 h2
  exact ⟨h1, fun j hj x => by have := h2 j x; rwa [ite_eq_left hj] at this⟩

theorem heat_sub_bdd {p q : E d → ℝ} (hp : Continuous p) (hq : Continuous q) {A B : ℝ} (h1 : ∀ x, |p x| ≤ A) (h2 : ∀ x, |q x| ≤ B) (y : E d) :
    heat 1 (fun x => p x - q x) y = heat 1 p y - heat 1 q y := by
  unfold heat
  exact integral_sub (.of_bound (by fun_prop) A (ae_of_all _ fun g => h1 _)) (.of_bound (by fun_prop) B (ae_of_all _ fun g => h2 _))

theorem heat_bounds {p : E d → ℝ} (hp : Continuous p) {m U : ℝ} (h1 : ∀ x, m ≤ p x) (h2 : ∀ x, |p x| ≤ U) (y : E d) : m ≤ heat 1 p y ∧ heat 1 p y ≤ U := by
  have hi : Integrable (fun g => p (y + √1 • g)) (stdGaussian (E d)) := .of_bound (by fun_prop) U (ae_of_all _ fun g => h2 _)
  have e : ∀ c : ℝ, ∫ _, c ∂stdGaussian (E d) = c := fun c => by simp
  constructor
  · rw [← e m]; exact integral_mono (integrable_const _) hi fun g => h1 _
  · rw [← e U]; exact integral_mono hi (integrable_const _) fun g => (le_abs_self _).trans (h2 _)

/-- **(sh:factor-bound)**, l. 10097–10103, with `η = b/2` -/
theorem factor_bound {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ}
    (hv : IsBandLimitedFactor v) : ∃ C : ℝ, ∀ K : ℝ, 0 < K → Along K lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ i ≤ k, ∀ y,
      ‖iteratedFDeriv ℝ i (fun w => D.cX ϑ e a α v X f w - uu e α v w) y‖ ≤ C * e⁻¹ ^ d * Real.exp (-(D.b / 2 / a ^ 2)) ∧
      ‖iteratedFDeriv ℝ i (fun y => D.ρ e a α v X y - heat 1 (uu e α v) y) y‖ ≤ C * Real.exp (-(D.b / 2 / a ^ 2)) := by
  have hD := hF.ok
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨CT, hCT, hT⟩ := hD.smooth_Tμ hF.symϑ W
  obtain ⟨Cs, hCs, hsum⟩ := hD.exists_sum_bound W
  obtain ⟨CL, hlow⟩ := low_frequency hF hlam k
  obtain ⟨C', hhigh⟩ := high_frequency hF hlam k
  obtain ⟨CH, hhigh⟩ := hhigh v hv
  obtain ⟨CS, hsec⟩ := second_factor_change hF hlam k hv
  obtain ⟨CF, hfou⟩ := (fourier_mass hF hlam).2 v hv
  obtain ⟨m, U, K₀, hm, hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  have hb := hD.b_pos
  have hJ : (0 : ℝ) ≤ D.J := Nat.cast_nonneg _
  have hB := hD.B_gt
  have hL := hD.L₁_gt
  have hB₀ := hD.B₀_pos
  -- the rates
  have r1 := eventually_pow_exp k (show D.b / 2 < D.b by linarith)
  have r2 := eventually_pow_exp (k + 1) (show D.b / 2 < D.L₁ * D.b by nlinarith)
  have r3 := eventually_pow_exp (2 * d + k) (show D.b / 2 < (D.B - D.J) * D.b by nlinarith)
  have r4 := eventually_pow_exp ⌈|C'|⌉₊ (show D.b / 2 < D.θ₀ ^ 2 / 2 by
    have := hD.b_low
    have := sq_nonneg D.us
    nlinarith)
  have he1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ≤ 1 := by filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with a h using h.2.le
  set A := 2 ^ k * (U * (|CL| * 2)) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A + |CS| * (1 + D.B₀) ^ d + |CH|, fun K hK => (((Along.of_scale hK hW).and (along_band h3 hlam K)).and (((hlow K hK).and (hhigh K hK)).and
    (((hsec K hK).and (hfou K hK)).and ((Along.of_eps he1).and (Along.of_scale hK (r1.and (r2.and (r3.and r4)))))))).mono hK
    fun e a α he ha hα hα1 _ ⟨⟨h4, h5⟩, ⟨h6, h7⟩, ⟨h8, h9⟩, h10, h11, h12, h13, h14⟩ X hX f hf i hi y => ?_⟩
  set η := Real.exp (-(D.b / 2 / a ^ 2)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have ha1 : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 h4.2.1
  have hed : 1 ≤ e⁻¹ ^ d := one_le_pow₀ ((one_le_inv₀ he).2 h10)
  obtain ⟨t1, t2⟩ := hT a h4 X (hX.le h4)
  have hu : ContDiff ℝ ∞ (uu e α v) := h5.contDiff
  have hub : ∀ j x, ‖iteratedFDeriv ℝ j (uu e α v) x‖ ≤ U := fun j x => (h5.norm_iteratedFDeriv_le zero_le_one hU.le j x).trans_eq (by rw [one_pow, one_mul])
  have hTb : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fun y => D.Tμ ϑ a X y - 1) x‖ ≤ |CL| * 2 * η := fun j hj x => by
    refine (h6 X hX j hj x).trans ?_
    have h15 : a⁻¹ ^ k * D.t a ≤ η := h11
    have h16 : a⁻¹ ^ (k + 1) * D.r a ≤ η := by rw [Par.r_eq]; exact h12
    have h17 : 0 ≤ a⁻¹ ^ k * D.t a + a⁻¹ ^ (k + 1) * D.r a := by have := Par.t_pos (D := D) a; have := Par.r_pos (D := D) a; positivity
    calc _ ≤ |CL| * (a⁻¹ ^ k * D.t a + a⁻¹ ^ (k + 1) * D.r a) := mul_le_mul_of_nonneg_right (le_abs_self _) h17
      _ ≤ |CL| * (η + η) := by gcongr
      _ = _ := by ring
  have hprod : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fun y => uu e α v y * (D.Tμ ϑ a X y - 1)) x‖ ≤ A * η := fun j hj x => by
    refine (norm_mul_jet hu (t1.sub contDiff_const) hU.le (fun l _ => hub l x) fun l hl => hTb l (hl.trans hj) x).trans ?_
    calc _ ≤ 2 ^ k * (U * (|CL| * 2 * η)) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (by positivity)
      _ = _ := by rw [hA]; ring
  have hle : ∀ (n : ℕ), (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n => by exact_mod_cast le_top
  constructor
  · have hcX : ContDiff ℝ ∞ (D.cX ϑ e a α v X f) := by
      obtain ⟨⟨K', m', hf'⟩, -⟩ := hf
      exact (hu.mul t1).add (contDiff_const.mul (Arr.HasBand.contDiff hf'))
    have e1 : (fun w => D.cX ϑ e a α v X f w - uu e α v w) =
        (fun w => uu e α v w * (D.Tμ ϑ a X w - 1)) + fun w => D.cX ϑ e a α v X f w - uu e α v w * D.Tμ ϑ a X w := by
      funext w; simp only [Pi.add_apply]; ring
    rw [e1, iteratedFDeriv_add_apply ((hu.mul (t1.sub contDiff_const)).of_le (hle i)).contDiffAt ((hcX.sub (hu.mul t1)).of_le (hle i)).contDiffAt]
    refine (norm_add_le _ _).trans ?_
    obtain ⟨s1, s2⟩ := h8 X hX f hf
    have h18 : ‖iteratedFDeriv ℝ i (fun w => D.cX ϑ e a α v X f w - uu e α v w * D.Tμ ϑ a X w) y‖ ≤ |CS| * (1 + D.B₀) ^ d * e⁻¹ ^ d * η := by
      refine ((s1 i hi y).trans s2).trans ?_
      calc _ ≤ |CS| * (1 + D.B₀) ^ d * e⁻¹ ^ d * a⁻¹ ^ (2 * d + k) * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) := by gcongr; exact le_abs_self _
        _ = |CS| * (1 + D.B₀) ^ d * e⁻¹ ^ d * (a⁻¹ ^ (2 * d + k) * Real.exp (-((D.B - D.J) * D.b / a ^ 2))) := by ring
        _ ≤ _ := by gcongr
    have h19 : A * η ≤ A * e⁻¹ ^ d * η := by
      have : A * 1 ≤ A * e⁻¹ ^ d := by gcongr
      nlinarith
    have h20 : 0 ≤ |CH| * e⁻¹ ^ d * η := by positivity
    have h21 := hprod i hi y
    linarith
  · have hTC : ∀ j, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j (fun y => uu e α v y * (D.Tμ ϑ a X y - 1)) x‖ ≤ C := fun j => by
      have hb1 : Arr.HasBand (D.θ₂ / a) (max (CF * (1 + D.R e a) ^ d * a⁻¹ ^ d) 0) (D.Tμ ϑ a X) := Arr.HasBand.mono (h9 X hX).2 le_rfl (le_max_left _ _)
      have hθ : 0 ≤ D.θ₂ / a := div_nonneg ((hD.θ₀_pos.trans (hD.θ₀_lt.trans hD.θ₁_lt))).le ha.le
      have hb2 := h5.mul hb1 hU.le (le_max_right _ _)
      have hb3 := (hb2.mono (K' := 1 + D.θ₂ / a) le_rfl le_rfl).sub (h5.mono (K' := 1 + D.θ₂ / a) (by linarith) le_rfl) (by positivity) hU.le
      refine ⟨(1 + D.θ₂ / a) ^ j * (U * max (CF * (1 + D.R e a) ^ d * a⁻¹ ^ d) 0 + U), fun x => ?_⟩
      have e2 : (fun y => uu e α v y * (D.Tμ ϑ a X y - 1)) = fun y => uu e α v y * D.Tμ ϑ a X y - uu e α v y := by funext y; ring
      rw [e2]
      exact hb3.norm_iteratedFDeriv_le (by positivity) (by positivity) j x
    obtain ⟨g1, g2⟩ := heat_jet (hu.mul (t1.sub contDiff_const)) hTC hprod
    obtain ⟨g3, -⟩ := heat_jet (k := 0) (A := 2 ^ 0 * (U * CT)) (hu.mul t1) (fun j => by
      have hb1 : Arr.HasBand (D.θ₂ / a) (max (CF * (1 + D.R e a) ^ d * a⁻¹ ^ d) 0) (D.Tμ ϑ a X) := Arr.HasBand.mono (h9 X hX).2 le_rfl (le_max_left _ _)
      have hθ : 0 ≤ D.θ₂ / a := div_nonneg ((hD.θ₀_pos.trans (hD.θ₀_lt.trans hD.θ₁_lt))).le ha.le
      exact ⟨_, fun x => (h5.mul hb1 hU.le (le_max_right _ _)).norm_iteratedFDeriv_le (by positivity) (by positivity) j x⟩) fun j hj x => by
        obtain rfl := Nat.le_zero.1 hj
        exact norm_mul_jet hu t1 hU.le (fun l _ => hub l x) fun l hl => by obtain rfl := Nat.le_zero.1 hl; simpa using t2 x
    have s1 := (hsum D.B₀ e a α h4 X hX v m U hm h1 h2).1
    have e3 : (fun y => D.ρ e a α v X y - heat 1 (uu e α v) y) = (heat 1 fun w => uu e α v w * (D.Tμ ϑ a X w - 1)) -
        fun y => heat 1 (fun w => uu e α v w * D.Tμ ϑ a X w) y - D.ρ e a α v X y := by
      funext y
      have e4 : (fun w => uu e α v w * (D.Tμ ϑ a X w - 1)) = fun w => uu e α v w * D.Tμ ϑ a X w - uu e α v w := by funext w; ring
      have e5 := heat_sub_bdd (hu.mul t1).continuous hu.continuous (A := U * CT) (B := U) (fun x => by
        rw [abs_mul]; exact mul_le_mul (h2 _) (t2 x) (abs_nonneg _) hU.le) (fun x => h2 _) y
      simp only [Pi.sub_apply]
      rw [e4, e5]; ring
    rw [e3, iteratedFDeriv_sub_apply (g1.of_le (hle i)).contDiffAt ((g3.sub s1).of_le (hle i)).contDiffAt]
    refine (norm_sub_le _ _).trans ?_
    have h22 : ‖iteratedFDeriv ℝ i (fun y => heat 1 (fun w => uu e α v w * D.Tμ ϑ a X w) y - D.ρ e a α v X y) y‖ ≤ |CH| * η := by
      refine ((h7 X hX y).1 i hi).trans ?_
      have h23 : a⁻¹ ^ C' ≤ a⁻¹ ^ ⌈|C'|⌉₊ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le ha1 ((le_abs_self _).trans (Nat.le_ceil _))
      have e6 : D.θ₀ ^ 2 / (2 * a ^ 2) = D.θ₀ ^ 2 / 2 / a ^ 2 := by field_simp
      rw [e6]
      calc _ ≤ |CH| * a⁻¹ ^ ⌈|C'|⌉₊ * Real.exp (-(D.θ₀ ^ 2 / 2 / a ^ 2)) := by gcongr; exact le_abs_self _
        _ = |CH| * (a⁻¹ ^ ⌈|C'|⌉₊ * Real.exp (-(D.θ₀ ^ 2 / 2 / a ^ 2))) := by ring
        _ ≤ _ := by gcongr
    have h24 : 0 ≤ |CS| * (1 + D.B₀) ^ d * η := by positivity
    have h25 := g2 i hi y
    linarith

/-- the scale in terms of `ε` -/
theorem exp_scale {K e : ℝ} (hK : 0 < K) (he : 0 < e) (he1 : e < 1) (c : ℝ) : Real.exp (-(c / (√(K * Real.log (1 / e)))⁻¹ ^ 2)) = e ^ (c * K) := by
  have h1 : 0 ≤ K * Real.log (1 / e) := mul_nonneg hK.le (Real.log_nonneg (by rw [le_div_iff₀ he]; linarith))
  rw [inv_pow, Real.sq_sqrt h1, div_inv_eq_mul, Real.rpow_def_of_pos he, one_div, Real.log_inv]; congr 1; ring

/-- **l. 10104–10114**: with `K = K_k` the factors lie between two positive constants, uniformly in the motions -/
theorem factors_bounded {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ}
    (hv : IsBandLimitedFactor v) : ∃ m C : ℝ, 0 < m ∧ Along (D.KK k) lam fun e a α =>
      Real.exp (-(D.b / 2 / a ^ 2)) = e ^ (max (d : ℝ) k + k / 2 + 2) ∧ ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ y,
      m ≤ D.cX ϑ e a α v X f y ∧ D.cX ϑ e a α v X f y ≤ C ∧ m ≤ D.ρ e a α v X y ∧ D.ρ e a α v X y ≤ C := by
  have hD := hF.ok
  obtain ⟨CF, hfac⟩ := factor_bound hF hlam 0 hv
  obtain ⟨m, U, K₀, hm, hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  have hK := hD.KK_pos k
  have hb := hD.b_pos
  refine ⟨m / 2, U + m, by positivity, ?_⟩
  have hexp : Along (D.KK k) lam fun e a _ => Real.exp (-(D.b / 2 / a ^ 2)) = e ^ (max (d : ℝ) k + k / 2 + 2) := by
    refine along_iff.2 ?_
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with e he α _ _ _
    rw [exp_scale hK he.1 he.2]; congr 1; rw [Par.KK]; field_simp
  have hsm : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < m / (2 * (|CF| + 1)) ∧ e < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < m / (2 * (|CF| + 1))), Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with e h h' using ⟨h.2, h'.2⟩
  refine ((hexp.and (hfac _ hK)).and ((Along.of_eps hsm).and (along_band h3 hlam _))).mono hK fun e a α he ha hα hα1 _ ⟨⟨h4, h5⟩, ⟨h6, h7⟩, h8⟩ => ⟨h4, fun X hX f hf y => ?_⟩
  obtain ⟨h9, h10⟩ := h5 X hX f hf 0 le_rfl y
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, h4] at h9 h10
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h11 : e⁻¹ ^ d * e ^ (max (d : ℝ) k + k / 2 + 2) ≤ e := by
    have : e⁻¹ ^ d = e ^ (-(d : ℝ)) := by rw [Real.rpow_neg he.le, Real.rpow_natCast, inv_pow]
    rw [this, ← Real.rpow_add he]
    calc _ ≤ e ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge he h7.le (by linarith [le_max_left (d : ℝ) k])
      _ = e := Real.rpow_one e
  have h12 : e ^ (max (d : ℝ) k + k / 2 + 2) ≤ e := by
    calc _ ≤ e ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge he h7.le (by linarith [le_max_right (d : ℝ) k])
      _ = e := Real.rpow_one e
  have h13 : |CF| * e ≤ m / 2 := by
    rw [lt_div_iff₀ (by positivity)] at h6
    nlinarith [abs_nonneg CF]
  have h14 : CF * e⁻¹ ^ d * e ^ (max (d : ℝ) k + k / 2 + 2) ≤ m / 2 := by
    refine le_trans ?_ h13
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self CF) (by positivity)).trans (by gcongr)
  have h15 : CF * e ^ (max (d : ℝ) k + k / 2 + 2) ≤ m / 2 := by
    refine le_trans ?_ h13
    exact (mul_le_mul_of_nonneg_right (le_abs_self CF) (by positivity)).trans (by gcongr)
  have h16 : m ≤ uu e α v y := h1 _
  have h17 : |uu e α v y| ≤ U := h2 _
  have h18 := heat_bounds (p := uu e α v) (h8.contDiff (n := 0)).continuous (fun x => h1 _) (fun x => h2 _) y
  have h19 := abs_le.1 (h9.trans h14)
  have h20 := abs_le.1 (h10.trans h15)
  have h21 := (abs_le.1 h17).2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
end SGF.MeshText
