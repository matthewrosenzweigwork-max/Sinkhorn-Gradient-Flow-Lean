module
public import SinkhornGradientFlow.Nested.MeshLower
import SinkhornGradientFlow.Nested.MeshTruncate
import SinkhornGradientFlow.Background.CutGradient

/-! # N218: the interior region and the exterior integral

Manuscript, l. 10158-10193. `τ = (1 - α²) R = λ α B₀ / a`. The quotient `ρ_X / ρ_R` is compared with one by the lower bound of `ρ_R`;
the factor `a^{-d}` goes into the exponential. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped Nat ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

/-- `τ` and the small quantities; `s` is the constant in `C a` -/
theorem along_tau {D : Par d N} (hD : D.OK) {lam : ℝ} (hlam : 0 < lam) {K : ℝ} (hK : 0 < K) (s : ℝ) : Along K lam fun e a α => α * (lam * D.B₀) / a = (1 - α ^ 2) * D.R e a ∧
    D.α₀ * (lam * D.B₀) / a ≤ (1 - α ^ 2) * D.R e a ∧ 1 ≤ (1 - α ^ 2) * D.R e a ∧ 2 * D.r a + s * a ≤ (1 - α ^ 2) * D.R e a / 12 ∧ 2 * D.r a ≤ (1 - α ^ 2) * D.R e a / 12 := by
  have hc : 0 < D.α₀ * (lam * D.B₀) := mul_pos hD.α₀_pos (mul_pos hlam hD.B₀_pos)
  set c := D.α₀ * (lam * D.B₀)
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), D.r a ≤ 1 * a ^ 1 := hD.r_le 1 one_pos
  have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < c / (12 * (2 + |s|) + 1 + c) := (Ioo_mem_nhdsGT (by positivity : 0 < c / (12 * (2 + |s|) + 1 + c))) |> fun h => by
    filter_upwards [h] with a h using h.2
  refine ((Along.alpha hlam hD.α₀_lt).and (Along.of_scale hK (h1.and h2))).mono hK fun e a α he ha hα hα1 hαe ⟨h3, h4, h5⟩ => ?_
  have e1 : (1 - α ^ 2) * D.R e a = α * (lam * D.B₀) / a := by rw [hαe, Par.R]; field_simp
  have hB := hD.B₀_pos
  rw [lt_div_iff₀ (by positivity)] at h5
  have ha1 : a ≤ 1 := by nlinarith [abs_nonneg s]
  have h6 : c / a ≤ (1 - α ^ 2) * D.R e a := by
    rw [e1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (mul_pos hlam hB).le) ha.le
  have h7 : (12 * (2 + |s|) + 1) ≤ c / a := by rw [le_div_iff₀ ha]; nlinarith
  have hs := abs_nonneg s
  have h8 : s * a ≤ |s| := (mul_le_mul_of_nonneg_right (le_abs_self s) ha.le).trans (mul_le_of_le_one_right hs ha1)
  refine ⟨e1.symm, h6, by linarith, by linarith, by linarith⟩

/-- powers of `a⁻¹` and the Gaussian of `τ` -/
theorem absorb_pow (n : ℕ) {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) : ∃ C : ℝ, 0 < C ∧ ∀ a τ : ℝ, 0 < a → c₁ / a ≤ τ → a⁻¹ ^ n * Real.exp (-(2 * c * τ ^ 2)) ≤ C * Real.exp (-(c * τ ^ 2)) := by
  refine ⟨Real.exp (n * (c * c₁ ^ 2)⁻¹ * n + n + 1), Real.exp_pos _, fun a τ ha h => ?_⟩
  have h1 : a⁻¹ ≤ Real.exp a⁻¹ := by linarith [Real.add_one_le_exp a⁻¹]
  have h2 : a⁻¹ ^ n ≤ Real.exp (n * a⁻¹) := by rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h1 n
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h3 : (c₁ * a⁻¹) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by positivity) (by rwa [← div_eq_mul_inv]) 2
  have h4 : c * (c₁ * a⁻¹) ^ 2 ≤ c * τ ^ 2 := by gcongr
  set κ := c * c₁ ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have h5 : c * (c₁ * a⁻¹) ^ 2 = κ * a⁻¹ ^ 2 := by rw [hκ]; ring
  have h6 : (n : ℝ) * a⁻¹ ≤ κ * a⁻¹ ^ 2 + n * κ⁻¹ * n := by
    have e1 : κ * a⁻¹ ^ 2 + n * κ⁻¹ * n - n * a⁻¹ = κ * ((a⁻¹ - n * κ⁻¹ / 2) ^ 2 + 3 / 4 * (n * κ⁻¹) ^ 2) := by field_simp; ring
    have : 0 ≤ κ * ((a⁻¹ - n * κ⁻¹ / 2) ^ 2 + 3 / 4 * (n * κ⁻¹) ^ 2) := by positivity
    linarith
  have h7 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- the omitted sites seen from a point at distance `s` inside the box -/
theorem Par.OK.exists_omitted {D : Par d N} (hD : D.OK) (W : ℝ) (k : ℕ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (B₀ e a α : ℝ), D.Small W a → ∀ X, (D.withB B₀).IsMotion e a X →
    ∀ (v : E d → ℝ) (m U : ℝ), 0 < m → (∀ x, m ≤ v x) → (∀ x, |v x| ≤ U) → ∀ (y : E d) (s : ℝ), 0 ≤ s → (∀ i, s ≤ (D.withB B₀).R e a - |y i|) → ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (fun y => D.ρ e a α v X y - (D.withB B₀).ρR e a α v X y) y‖ ≤ U * (C * Real.exp (-(c * s ^ 2))) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨C, c, hC, hc, h⟩ := Cut.omitted_sites (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W k
  obtain ⟨C₂, hC₂, hsum⟩ := hD.exists_sum_bound W
  refine ⟨C, c, hC, hc, fun B₀ e a α ha (X : Fin N × D.𝓛 → E d) hX v m U hm h1 h2 y s hs hy i hi => ?_⟩
  have e1 : (fun y => D.ρ e a α v X y - (D.withB B₀).ρR e a α v X y) = _ := funext (hsum B₀ e a α ha X hX v m U hm h1 h2).2.2.2.2.2.1
  rw [e1]
  have hX' : ∀ j, ‖X j‖ ≤ a := fun j => (hX.1 j).trans ha.2.2.1
  refine (h (D.wt (D.t a)) a X ha.2.2.2 ha.1 ha.2.1 hX' (((D.withB B₀).ret e a)ᶜ) (uu e α v) U s y (fun z => h2 _) hs (fun j hj => ?_) i hi).2.2
  have hj' : ¬ ∀ i, |Cut.pos D.𝓛 (D.wt (D.t a)) a j i| ≤ (D.withB B₀).R e a := hj
  push Not at hj'
  obtain ⟨i, hi⟩ := hj'
  have e2 : X j = 0 := hX.2 j hj
  rw [e2, add_zero]
  refine le_trans ?_ (abs_apply_le_norm _ i)
  have h3 := abs_sub_abs_le_abs_sub (Cut.pos D.𝓛 (D.wt (D.t a)) a j i) (y i)
  rw [abs_sub_comm] at h3
  have h4 := hy i
  simp only [PiLp.sub_apply]
  linarith

/-- **l. 10158–10175**: the region `|h| ≤ τ/2` and the points of the box; `c` does not depend on `B₀`, `v`, `ε` -/
theorem interior_region {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ v : E d → ℝ,
    IsBandLimitedFactor v → ∀ B₀ : ℝ, 0 < B₀ → ∃ C : ℝ, Along (D.KK k) lam fun e a α => ∀ X, (D.withB B₀).IsMotion e a X → ∀ z ∈ (D.withB B₀).box e a,
      (∀ w : E d, ‖w - α • z‖ ≤ (1 - α ^ 2) * (D.withB B₀).R e a / 2 → (∀ i, (1 - α ^ 2) * (D.withB B₀).R e a / 3 ≤ (D.withB B₀).R e a - |α * w i|) ∧
        0 ≤ (D.withB B₀).ρ e a α v X (α • w) - (D.withB B₀).ρR e a α v X (α • w) ∧
        (D.withB B₀).ρ e a α v X (α • w) - (D.withB B₀).ρR e a α v X (α • w) ≤ C * Real.exp (-(c * ((1 - α ^ 2) * (D.withB B₀).R e a) ^ 2)) ∧
        |(D.withB B₀).ρ e a α v X (α • w) / (D.withB B₀).ρR e a α v X (α • w) - 1| ≤ C * Real.exp (-(c * ((1 - α ^ 2) * (D.withB B₀).R e a) ^ 2))) ∧
      (∀ i, (1 - α ^ 2) * (D.withB B₀).R e a / 3 ≤ (D.withB B₀).R e a - |α * z i|) ∧
      ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun z => (D.withB B₀).ρ e a α v X (α • z) - (D.withB B₀).ρR e a α v X (α • z)) z‖ ≤
        C * Real.exp (-(c * ((1 - α ^ 2) * (D.withB B₀).R e a) ^ 2)) := by
  have hD := hF.ok
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨Cl, cl, hCl, hcl, hlow⟩ := hD.exists_lower W
  obtain ⟨Co, co, hCo, hco, hom⟩ := hD.exists_omitted W 2
  obtain ⟨C₂, hC₂, hsum⟩ := hD.exists_sum_bound W
  refine ⟨co / 18, by positivity, fun v hv B₀ hB₀ => ?_⟩
  obtain ⟨m, U, K, hm, hU, hK, h1, h2, h3⟩ := band_facts hD.dim hv
  have hDB := hD.withB hB₀
  have hc₁ : 0 < D.α₀ * (lam * B₀) := mul_pos hD.α₀_pos (mul_pos hlam hB₀)
  obtain ⟨Ca, hCa, habs⟩ := absorb_pow d (c := co / 18) (by positivity) hc₁
  set Cq := U * Co * (cl * m * Real.exp (-(Cl ^ 2 / 2)))⁻¹ * Ca
  have hCq : 0 < Cq := by positivity
  refine ⟨U * Co + Cq, ?_⟩
  have hK0 := hD.KK_pos k
  refine (((Along.of_scale hK0 hW).and (Par.R_ge (D := D.withB B₀) hB₀ Cl hK0)).and (along_tau hDB hlam hK0 0)).mono hK0
    fun e a α he ha hα hα1 hαe ⟨⟨h4, h5, h6⟩, h7, h8, h9, _, h10⟩ X hX z hz => ?_
  set R := (D.withB B₀).R e a with hR
  set τ := (1 - α ^ 2) * R with hτ
  have hr0 : 0 < D.r a := Par.r_pos a
  have h10' : 2 * D.r a ≤ τ / 12 := h10
  obtain ⟨s1, s2, s3, s4, s5, -, -⟩ := hsum B₀ e a α h4 X hX v m U hm h1 h2
  have hgeo := truncation_geometry hDB he ha hα hα1 hαe (by change 2 * D.r a ≤ τ; linarith) hz
  have hexp : co * (τ / 3) ^ 2 = 2 * (co / 18) * τ ^ 2 := by ring
  have hsq : 0 ≤ co / 18 * τ ^ 2 := by positivity
  have hmono : Real.exp (-(2 * (co / 18) * τ ^ 2)) ≤ Real.exp (-(co / 18 * τ ^ 2)) := Real.exp_le_exp.2 (by linarith)
  have hE := Real.exp_pos (-(co / 18 * τ ^ 2))
  refine ⟨fun w hw => ?_, ?_⟩
  · have hin : ∀ i, τ / 3 ≤ R - |α * w i| := fun i => by
      have h11 := (hgeo.2.2 w).2 i
      have h12 : α * ‖w - α • z‖ ≤ ‖w - α • z‖ := mul_le_of_le_one_left (norm_nonneg _) hα1.le
      change τ - 2 * D.r a - α * ‖w - α • z‖ ≤ R - |α * w i| at h11
      linarith
    have hdiff : D.ρ e a α v X (α • w) - (D.withB B₀).ρR e a α v X (α • w) ≤ U * Co * Real.exp (-(2 * (co / 18) * τ ^ 2)) := by
      have h13 := hom B₀ e a α h4 X hX v m U hm h1 h2 (α • w) (τ / 3) (by linarith) (by simpa using hin) 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hexp] at h13
      linarith [le_abs_self (D.ρ e a α v X (α • w) - (D.withB B₀).ρR e a α v X (α • w))]
    have hnn : 0 ≤ D.ρ e a α v X (α • w) - (D.withB B₀).ρR e a α v X (α • w) := sub_nonneg.2 (s3 _)
    have hlo : cl * m * Real.exp (-(Cl ^ 2 / 2)) * a ^ d ≤ (D.withB B₀).ρR e a α v X (α • w) := by
      refine le_trans ?_ (hlow B₀ e a α h4 h5 X hX v m U hm h1 h2 (α • w))
      have hmem : α • w ∈ (D.withB B₀).Q e a := fun i => by
        have := hin i
        change |α * w i| ≤ R
        linarith
      rw [Metric.infDist_zero_of_mem hmem, zero_add]
      have h14 : (Cl * a) ^ 2 ≤ Cl ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ha.le h4.2.1)
      calc _ = cl * m * a ^ d * Real.exp (-(Cl ^ 2 / 2)) := by ring
        _ ≤ _ := by gcongr
    have hlo0 : 0 < cl * m * Real.exp (-(Cl ^ 2 / 2)) * a ^ d := by positivity
    refine ⟨hin, hnn, ?_, ?_⟩
    · refine hdiff.trans ?_
      calc _ ≤ U * Co * Real.exp (-(co / 18 * τ ^ 2)) := by gcongr
        _ ≤ _ := by gcongr; linarith
    · have hρ := hlo0.trans_le hlo
      change |D.ρ e a α v X (α • w) / (D.withB B₀).ρR e a α v X (α • w) - 1| ≤ _
      rw [div_sub_one hρ.ne', abs_of_nonneg (div_nonneg hnn hρ.le)]
      calc _ ≤ U * Co * Real.exp (-(2 * (co / 18) * τ ^ 2)) / (cl * m * Real.exp (-(Cl ^ 2 / 2)) * a ^ d) := by gcongr
        _ = U * Co * (cl * m * Real.exp (-(Cl ^ 2 / 2)))⁻¹ * (a⁻¹ ^ d * Real.exp (-(2 * (co / 18) * τ ^ 2))) := by rw [inv_pow]; field_simp
        _ ≤ U * Co * (cl * m * Real.exp (-(Cl ^ 2 / 2)))⁻¹ * (Ca * Real.exp (-(co / 18 * τ ^ 2))) := by
          have := habs a τ ha h8
          gcongr
        _ = Cq * Real.exp (-(co / 18 * τ ^ 2)) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · have hin : ∀ i, τ / 3 ≤ R - |α * z i| := fun i => by
      rw [abs_mul, abs_of_pos hα]
      have h11 : |z i| ≤ R + 2 * D.r a := hz i
      have h12 : α * |z i| ≤ α * (R + 2 * D.r a) := by gcongr
      have h13 : α * (2 * D.r a) ≤ 2 * D.r a := mul_le_of_le_one_left (by linarith) hα1.le
      have h14 : τ / 2 ≤ (1 - α) * R := by
        have : τ = (1 - α) * R * (1 + α) := by rw [hτ]; ring
        have h15 : 0 ≤ (1 - α) * R := mul_nonneg (by linarith) h6.le
        nlinarith
      linarith
    refine ⟨hin, fun i hi => ?_⟩
    have hcd : ContDiff ℝ ∞ fun y => D.ρ e a α v X y - (D.withB B₀).ρR e a α v X y := s1.sub s2
    change ‖iteratedFDeriv ℝ i (fun z => (fun y => D.ρ e a α v X y - (D.withB B₀).ρR e a α v X y) (α • z)) z‖ ≤ _
    rw [iteratedFDeriv_comp_const_smul α (hcd.of_le (by exact_mod_cast le_top)), norm_smul, norm_pow, Real.norm_of_nonneg hα.le]
    have h13 := hom B₀ e a α h4 X hX v m U hm h1 h2 (α • z) (τ / 3) (by linarith) (by simpa using hin) i hi
    rw [hexp] at h13
    calc _ ≤ 1 * (U * (Co * Real.exp (-(2 * (co / 18) * τ ^ 2)))) := mul_le_mul (pow_le_one₀ hα.le hα1.le) h13 (norm_nonneg _) zero_le_one
      _ ≤ 1 * (U * (Co * Real.exp (-(co / 18 * τ ^ 2)))) := by gcongr
      _ = U * Co * Real.exp (-(co / 18 * τ ^ 2)) := by ring
      _ ≤ _ := by gcongr; linarith

/-- the exterior integral with the weight `(1 + |h|)² e^{-|h|²/2}`; it bounds all derivatives of order at most two -/
theorem exterior_weight {D : Par d N} (hD : D.OK) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ}
    (hv : IsBandLimitedFactor v) {B₀ : ℝ} (hB₀ : 0 < B₀) : ∃ C : ℝ, 0 < C ∧ Along (D.KK k) lam fun e a α => ∀ X, (D.withB B₀).IsMotion e a X → ∀ z ∈ (D.withB B₀).box e a,
      IntegrableOn (fun w => (1 + ‖w - α • z‖) ^ 2 * gauss (w - α • z) / (D.withB B₀).ρR e a α v X (α • w)) {w : E d | (1 - α ^ 2) * (D.withB B₀).R e a / 2 ≤ ‖w - α • z‖} ∧
        ∫ w in {w : E d | (1 - α ^ 2) * (D.withB B₀).R e a / 2 ≤ ‖w - α • z‖}, (1 + ‖w - α • z‖) ^ 2 * gauss (w - α • z) /
          (D.withB B₀).ρR e a α v X (α • w) ≤ C * a⁻¹ ^ d * Real.exp (-(3 / 64 * ((1 - α ^ 2) * (D.withB B₀).R e a) ^ 2)) := by
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨Cl, cl, hCl, hcl, hlow⟩ := hD.exists_lower W
  obtain ⟨C₂, hC₂, hsum⟩ := hD.exists_sum_bound W
  obtain ⟨m, U, K, hm, hU, hK, h1, h2, h3⟩ := band_facts hD.dim hv
  have hDB := hD.withB hB₀
  have hI : Integrable fun h : E d => (1 + ‖h‖) ^ 2 * Real.exp (-(3 / 32 * ‖h‖)) := by
    have h := (integrable_one_add_norm (E := E d) (μ := volume) (r := (d + 1 : ℕ)) (by simp)).const_mul ((d + 3) ! * (32 / 3) ^ (d + 3) * Real.exp (3 / 32))
    refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    have h4 : 0 < 1 + ‖x‖ := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg h4.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h5 := Real.pow_div_factorial_le_exp (3 / 32 * (1 + ‖x‖)) (by positivity) (d + 3)
    rw [div_le_iff₀ (by positivity)] at h5
    calc _ = (32 / 3) ^ (d + 3) * (3 / 32 * (1 + ‖x‖)) ^ (d + 3) * Real.exp (-(3 / 32 * ‖x‖)) := by
          rw [← mul_pow, ← mul_assoc]; norm_num; ring
      _ ≤ (32 / 3) ^ (d + 3) * (Real.exp (3 / 32 * (1 + ‖x‖)) * (d + 3) !) * Real.exp (-(3 / 32 * ‖x‖)) := by gcongr
      _ = (d + 3) ! * (32 / 3) ^ (d + 3) * (Real.exp (3 / 32 * (1 + ‖x‖)) * Real.exp (-(3 / 32 * ‖x‖))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  set I := ∫ h : E d, (1 + ‖h‖) ^ 2 * Real.exp (-(3 / 32 * ‖h‖)) with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun h => by positivity
  refine ⟨(cl * m)⁻¹ * (I + 1), by positivity, ?_⟩
  have hK0 := hD.KK_pos k
  refine (((Along.of_scale hK0 hW).and (Par.R_ge (D := D.withB B₀) hB₀ Cl hK0)).and (along_tau hDB hlam hK0 Cl)).mono hK0
    fun e a α he ha hα hα1 hαe ⟨⟨h4, h5, h6⟩, h7, h8, h9, h10, h10'⟩ X hX z hz => ?_
  set R := (D.withB B₀).R e a with hR
  set τ := (1 - α ^ 2) * R with hτ
  have hr0 : 0 < D.r a := Par.r_pos a
  replace h10 : 2 * D.r a + Cl * a ≤ τ / 12 := h10
  replace h10' : 2 * D.r a ≤ τ / 12 := h10'
  obtain ⟨s1, s2, s3, s4, s5, -, -⟩ := hsum B₀ e a α h4 X hX v m U hm h1 h2
  have hgeo := truncation_geometry hDB he ha hα hα1 hαe (by change 2 * D.r a ≤ τ; linarith) hz
  set S := {w : E d | τ / 2 ≤ ‖w - α • z‖} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hbd : ∀ w ∈ S, (1 + ‖w - α • z‖) ^ 2 * gauss (w - α • z) / (D.withB B₀).ρR e a α v X (α • w) ≤
      (cl * m)⁻¹ * a⁻¹ ^ d * Real.exp (-(3 / 64 * τ ^ 2)) * ((1 + ‖w - α • z‖) ^ 2 * Real.exp (-(3 / 32 * ‖w - α • z‖))) := fun w (hw : τ / 2 ≤ ‖w - α • z‖) => by
    set h := ‖w - α • z‖
    have hx0 := Metric.infDist_nonneg (x := α • w) (s := (D.withB B₀).Q e a)
    have hx : Metric.infDist (α • w) ((D.withB B₀).Q e a) ≤ max (h - τ + 2 * D.r a) 0 := by
      refine ((hgeo.2.2 w).1).trans (max_le_max ?_ le_rfl)
      change α * h - τ + 2 * D.r a ≤ _
      have := mul_le_of_le_one_left (norm_nonneg (w - α • z)) hα1.le
      linarith
    obtain ⟨-, i2, i3, i4⟩ := exterior_inequalities (s := Cl * a) (r := D.r a) (by linarith) hw (by positivity) hr0.le (by linarith) hx0 hx
    have i4' := i4 h9
    have hlo := hlow B₀ e a α h4 h5 X hX v m U hm h1 h2 (α • w)
    set x := Metric.infDist (α • w) ((D.withB B₀).Q e a)
    have hgs : gauss (w - α • z) = Real.exp (-h ^ 2 / 2) := by rw [gauss]; congr 1; ring
    have hgs0 := gauss_pos (w - α • z)
    calc _ ≤ (1 + h) ^ 2 * gauss (w - α • z) / (cl * m * a ^ d * Real.exp (-((x + Cl * a) ^ 2 / 2))) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
      _ = (cl * m)⁻¹ * a⁻¹ ^ d * ((1 + h) ^ 2 * Real.exp (-h ^ 2 / 2 + (x + Cl * a) ^ 2 / 2)) := by
        rw [hgs, Real.exp_add, Real.exp_neg ((x + Cl * a) ^ 2 / 2), inv_pow]; field_simp
      _ ≤ (cl * m)⁻¹ * a⁻¹ ^ d * ((1 + h) ^ 2 * Real.exp (-(3 / 64 * τ ^ 2) + -(3 / 32 * h))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (by positivity)
        nlinarith
      _ = _ := by rw [Real.exp_add]; ring
  have hI1 : Integrable fun w : E d => (cl * m)⁻¹ * a⁻¹ ^ d * Real.exp (-(3 / 64 * τ ^ 2)) * ((1 + ‖w - α • z‖) ^ 2 * Real.exp (-(3 / 32 * ‖w - α • z‖))) :=
    (hI.comp_sub_right (α • z)).const_mul _
  have hnn : ∀ w : E d, 0 ≤ (1 + ‖w - α • z‖) ^ 2 * gauss (w - α • z) / (D.withB B₀).ρR e a α v X (α • w) := fun w =>
    div_nonneg (mul_nonneg (by positivity) (gauss_pos _).le) (s4 _)
  have hon : IntegrableOn (fun w => (1 + ‖w - α • z‖) ^ 2 * gauss (w - α • z) / (D.withB B₀).ρR e a α v X (α • w)) S := by
    refine hI1.integrableOn.mono' ?_ ((ae_restrict_iff' hSm).2 (ae_of_all _ fun w hw => ?_))
    · have e2 := s2.continuous.measurable
      have e3 := (continuous_gauss (V := E d)).measurable
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (hnn w)]; exact hbd w hw
  refine ⟨hon, (setIntegral_mono_on hon hI1.integrableOn hSm hbd).trans ?_⟩
  refine (setIntegral_le_integral hI1 (ae_of_all _ fun w => by positivity)).trans ?_
  rw [integral_const_mul, integral_sub_right_eq_self (fun h : E d => (1 + ‖h‖) ^ 2 * Real.exp (-(3 / 32 * ‖h‖))) (α • z), ← hIdef]
  calc _ = (cl * m)⁻¹ * I * a⁻¹ ^ d * Real.exp (-(3 / 64 * τ ^ 2)) := by ring
    _ ≤ _ := by gcongr; linarith

/-- the derivatives in `z` of the shifted Gaussian -/
theorem iteratedFDeriv_shift_eq (α : ℝ) (i : ℕ) (w z : E d) :
    iteratedFDeriv ℝ i (fun z => g (w - α • z)) z = α ^ i • iteratedFDeriv ℝ i (Arr.g : E d → ℝ) (α • z - w) := by
  have hsym : ∀ x : E d, Arr.g (-x) = Arr.g x := fun x => by unfold Arr.g; rw [norm_neg]
  have e1 : (fun z : E d => g (w - α • z)) = fun z => (fun y => Arr.g (y - w)) (α • z) := by
    funext z; change Arr.g _ = Arr.g _; rw [← hsym]; congr 1; abel
  have hcd : ContDiff ℝ i fun y : E d => Arr.g (y - w) := Cut.contDiff_g.comp (contDiff_id.sub contDiff_const)
  rw [e1, iteratedFDeriv_comp_const_smul α hcd]
  exact congrArg _ (Cut.iteratedFDeriv_shift Arr.g i w (α • z))

theorem norm_iteratedFDeriv_shift_le {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {i : ℕ} (hi : i ≤ 2) (w z : E d) :
    ‖iteratedFDeriv ℝ i (fun z => g (w - α • z)) z‖ ≤ 8 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((1 + ‖w - α • z‖) ^ 2 * gauss (w - α • z)) := by
  rw [iteratedFDeriv_shift_eq, norm_smul, norm_pow, Real.norm_of_nonneg hα]
  have h1 := Cut.norm_iteratedFDeriv_g_le i (α • z - w)
  have e2 : ‖α • z - w‖ = ‖w - α • z‖ := norm_sub_rev _ _
  have e3 : gauss (α • z - w) = gauss (w - α • z) := by rw [gauss, gauss, e2]
  rw [e2, e3] at h1
  have hg := gauss_pos (w - α • z)
  have h2 : (2 : ℝ) ^ i * i ! ≤ 8 := by interval_cases i <;> norm_num [Nat.factorial]
  calc _ ≤ 1 * (2 ^ i * i ! * (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((1 + ‖w - α • z‖) ^ i * gauss (w - α • z))) :=
        mul_le_mul (pow_le_one₀ hα hα1) h1 (norm_nonneg _) zero_le_one
    _ ≤ _ := by
      rw [one_mul]
      gcongr
      exact le_add_of_nonneg_right (norm_nonneg (w - α • z))

/-- **l. 10186–10193**: the exterior integral. The integrand is integrable, and `c` does not depend on
`B₀`, `v`, `ε` -/
theorem exterior_integral {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ v : E d → ℝ,
    IsBandLimitedFactor v → ∀ B₀ : ℝ, 0 < B₀ → ∃ C : ℝ, Along (D.KK k) lam fun e a α => ∀ X, (D.withB B₀).IsMotion e a X → ∀ z ∈ (D.withB B₀).box e a, ∀ i ≤ 2,
      IntegrableOn (fun w => ‖iteratedFDeriv ℝ i (fun z => g (w - α • z)) z‖ / (D.withB B₀).ρR e a α v X (α • w))
          {w : E d | (1 - α ^ 2) * (D.withB B₀).R e a / 2 ≤ ‖w - α • z‖} ∧
        ∫ w in {w : E d | (1 - α ^ 2) * (D.withB B₀).R e a / 2 ≤ ‖w - α • z‖}, ‖iteratedFDeriv ℝ i (fun z => g (w - α • z)) z‖ /
          (D.withB B₀).ρR e a α v X (α • w) ≤ C * a⁻¹ ^ d * Real.exp (-(c * ((1 - α ^ 2) * (D.withB B₀).R e a) ^ 2)) := by
  have hD := hF.ok
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨C₂, hC₂, hsum⟩ := hD.exists_sum_bound W
  refine ⟨3 / 64, by norm_num, fun v hv B₀ hB₀ => ?_⟩
  obtain ⟨m, U, K, hm, hU, hK, h1, h2, h3⟩ := band_facts hD.dim hv
  obtain ⟨C, hC, hE⟩ := exterior_weight hD hlam k hv hB₀
  have hK0 := hD.KK_pos k
  set c' := 8 * (2 * Real.pi) ^ (-(d : ℝ) / 2) with hc'
  have hc0 : 0 < c' := by positivity
  refine ⟨c' * C, ((Along.of_scale hK0 hW).and hE).mono hK0 fun e a α he ha hα hα1 hαe ⟨h4, h5⟩ X hX z hz i hi => ?_⟩
  obtain ⟨h6, h7⟩ := h5 X hX z hz
  obtain ⟨s1, s2, s3, s4, s5, -, -⟩ := hsum B₀ e a α h4 X hX v m U hm h1 h2
  have hSm : MeasurableSet {w : E d | (1 - α ^ 2) * (D.withB B₀).R e a / 2 ≤ ‖w - α • z‖} := measurableSet_le measurable_const (by fun_prop)
  have hbd : ∀ w : E d, ‖iteratedFDeriv ℝ i (fun z => g (w - α • z)) z‖ / (D.withB B₀).ρR e a α v X (α • w) ≤
      c' * ((1 + ‖w - α • z‖) ^ 2 * gauss (w - α • z) / (D.withB B₀).ρR e a α v X (α • w)) := fun w => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (norm_iteratedFDeriv_shift_le hα.le hα1.le hi w z) (s4 _)
  have hmeas : Continuous fun w : E d => ‖iteratedFDeriv ℝ i (fun z => g (w - α • z)) z‖ := by
    simp_rw [iteratedFDeriv_shift_eq]
    have h8 : Continuous (iteratedFDeriv ℝ i (Arr.g : E d → ℝ)) := (Cut.contDiff_g (n := i)).continuous_iteratedFDeriv le_rfl
    have h9 : Continuous fun w : E d => iteratedFDeriv ℝ i (Arr.g : E d → ℝ) (α • z - w) := h8.comp (by fun_prop)
    exact (h9.const_smul (α ^ i)).norm
  have hon : IntegrableOn (fun w => ‖iteratedFDeriv ℝ i (fun z => g (w - α • z)) z‖ / (D.withB B₀).ρR e a α v X (α • w))
      {w : E d | (1 - α ^ 2) * (D.withB B₀).R e a / 2 ≤ ‖w - α • z‖} := by
    refine (h6.const_mul c').mono' ?_ (ae_of_all _ fun w => ?_)
    · have e2 := s2.continuous.measurable
      have e3 := hmeas.measurable
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (s4 _))]; exact hbd w
  refine ⟨hon, (setIntegral_mono_on hon (h6.const_mul c') hSm fun w _ => hbd w).trans ?_⟩
  rw [integral_const_mul]
  calc _ ≤ c' * (C * a⁻¹ ^ d * Real.exp (-(3 / 64 * ((1 - α ^ 2) * (D.withB B₀).R e a) ^ 2))) := by gcongr
    _ = _ := by ring
end SGF.MeshText
