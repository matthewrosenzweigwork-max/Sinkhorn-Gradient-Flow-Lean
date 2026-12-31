module
public import SinkhornGradientFlow.Violation.FinePlus

/-! # The logarithmic correction to the distance: the contradiction

Manuscript, Appendix B, lines 14951–14992, (sc:shortfall). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **l. 14951–14969, (sc:shortfall)**, with the lower bound of l. 14963 for the distance -/
theorem shortfall {A c₀ c C R₀ c₁ C₁ R : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR₀ : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hR : 1 ≤ R)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ 1 y l → l ≤ R * w.L → let s := w.r y + w.dens (w.t y) / l
        l + (2 * Real.log l - C₂) / l ≤ y - w.xk ∧ 0 < w.q.meas.quantile s - y ∧ w.q.meas.quantile s - y ≤ l - (2 * Real.log l - C₂) / l := by
  have A0 : 0 < A := by linarith
  have R0 : 0 < R := by linarith
  obtain ⟨Ce, hCe, He⟩ := two_ell hA hc₀ hc hC hR₀ h₁ hC₁ hR hP
  obtain ⟨Cf, hCf, Hf⟩ := fine_plus hA hc₀ hc hC hR₀ h₁ hC₁ hR hP
  obtain ⟨Ct, _, Ht⟩ := target_rank hA hc₀ hc hC hR₀ h₁ hC₁ one_pos le_rfl hP
  obtain ⟨cp, hcp, Hb⟩ := branch_moment (c := c) (C := C) hA hc₀ hR₀ hP
  set X := 2 * Real.log (Cf / cp) + 1 with hX
  set Y := |X| + 1 with hY
  have Y0 : 0 < Y := by positivity
  refine ⟨Y + Ce, by linarith, fun a₀ C₀ ha => ?_⟩
  have elog : ∀ᶠ l : ℝ in atTop, Real.log l ≤ l / 4 ∧ 1 + 2 * Y ≤ l := by
    refine Eventually.and ?_ (eventually_ge_atTop _)
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 4 by norm_num), eventually_ge_atTop 1] with l h1 h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos (by linarith : 0 < l)] at h1
    linarith [le_abs_self (Real.log l)]
  filter_upwards [He a₀ C₀ ha, Hf a₀ C₀ ha, Ht 1 one_pos a₀ C₀ ha, Hb a₀ C₀ ha, far_large A0 h₁ elog, chain_large A0 (eventually_ge_atTop (1 + 12 * (R * A) + 2 * A))] with
    S He Hf Ht Hb Hl hL w hwS hw y l hlong hlR
  subst hwS
  obtain ⟨e1, e2, -⟩ := He w rfl hw y l hlong hlR
  have f1 := Hf w rfl hw y l hlong hlR
  obtain ⟨-, -, -, -, t1, -⟩ := Ht w rfl hw y l hlong
  obtain ⟨x1, x2, m0, -, Hb⟩ := Hb w rfl hw y hlong.right
  obtain ⟨g1, g2⟩ := Hl hw.chain l hlong.large
  have bigL := hL hw.chain
  have p1 : 0 < R * A := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  have l1 : 1 ≤ l := by linarith
  have l0 : 0 < l := by linarith
  have ll := Real.log_nonneg l1
  have s0 : 0 < √w.m := Real.sqrt_pos.2 m0
  set D := y - w.xk with hD
  have D0 : 0 ≤ D := by linarith
  have k1 := (Hb l l0).trans (((signed w.q y l).1 (by have := hlong.self; rwa [one_mul] at this)).trans f1)
  -- the width of `I_k` is negligible
  have wd : (D + A * w.L ^ (-3 : ℤ)) ^ 2 ≤ D ^ 2 + 1 := by
    set z := A * w.L ^ (-3 : ℤ) with hz
    have z0 : 0 < z := by positivity
    have z1 : z ≤ A * (w.L⁻¹ * w.L⁻¹) := by
      rw [hz]; gcongr
      calc w.L ^ (-3 : ℤ) ≤ w.L ^ (-2 : ℤ) := zpow_le_zpow_right₀ L1 (by norm_num)
        _ = _ := by rw [zpow_neg, ← mul_inv]; congr 1; norm_cast; ring
    have Li0 : 0 < w.L⁻¹ := inv_pos.2 L0
    have Li : w.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
    have z2 : z ≤ 1 / 2 := by
      have : A * (w.L⁻¹ * w.L⁻¹) ≤ A * (w.L⁻¹ * 1) := by gcongr
      have a2 : A * w.L⁻¹ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ L0]; linarith
      linarith
    have z3 : 2 * D * z ≤ 1 / 2 := by
      calc _ ≤ 2 * (3 * (R * w.L)) * (A * (w.L⁻¹ * w.L⁻¹)) := by gcongr; linarith
        _ = 6 * (R * A) / w.L := by field_simp; ring
        _ ≤ _ := by rw [div_le_iff₀ L0]; linarith
    nlinarith
  have k2 : l ^ 2 * cp * Real.exp (-(D ^ 2 + 1) / 2) ≤ Cf * Real.exp (-l ^ 2 / 2) := by
    have a1 : l * Real.exp (-(D ^ 2 + 1) / 2) * (cp * √w.m) ≤ Cf * √w.m * Real.exp (-l ^ 2 / 2) / l := by
      refine le_trans ?_ k1
      gcongr
    rw [le_div_iff₀ l0] at a1
    refine le_of_mul_le_mul_left ?_ s0
    calc _ = l * Real.exp (-(D ^ 2 + 1) / 2) * (cp * √w.m) * l := by ring
      _ ≤ _ := a1
      _ = _ := by ring
  have k3 : l ^ 2 + 4 * Real.log l - X ≤ D ^ 2 := by
    have a1 := Real.log_le_log (by positivity) k2
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) hcp.ne', Real.log_mul hCf.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
      Real.log_pow] at a1
    push_cast at a1
    rw [hX, Real.log_div hCf.ne' hcp.ne']
    linarith
  set a := 2 * Real.log l - Y with ha'
  have k4 : l + a / l ≤ D := by
    by_contra hne
    push Not at hne
    have b1 : D ^ 2 < (l + a / l) ^ 2 := pow_lt_pow_left₀ hne D0 two_ne_zero
    have b2 : (l + a / l) ^ 2 = l ^ 2 + 2 * a + (a / l) ^ 2 := by field_simp; ring
    have b3 : |a / l| ≤ 1 := by
      rw [abs_div, abs_of_pos l0, div_le_one l0, abs_le]; constructor <;> linarith
    have b4 : (a / l) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) b3
    have b5 := le_abs_self X
    have b6 := abs_nonneg X
    linarith
  have k5 : (2 * Real.log l - (Y + Ce)) / l = a / l - Ce / l := by rw [ha']; ring
  have k6 : 0 < Ce / l := by positivity
  refine ⟨by rw [k5]; linarith, by linarith, ?_⟩
  rw [k5]
  linarith

/-- **l. 14970–14992**: the mass between `y` and `X(s)` makes the left side of (sc:signed) larger than (sc:fineplus) allows -/
theorem signed_lower {A c₀ c C R₀ c₁ C₁ R : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR₀ : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hR : 1 ≤ R)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ 1 y l → l ≤ R * w.L →
        c₂ * √w.m * (Real.log l / l) * Real.exp (-l ^ 2 / 2) ≤ ∫ z in Iio (y + l), (l - (z - y)) * wt y z ∂rowFactor w.q := by
  have A0 : 0 < A := by linarith
  have R0 : 0 < R := by linarith
  obtain ⟨Ce, hCe, He⟩ := two_ell hA hc₀ hc hC hR₀ h₁ hC₁ hR hP
  obtain ⟨Cs, hCs, Hs⟩ := shortfall hA hc₀ hc hC hR₀ h₁ hC₁ hR hP
  obtain ⟨Ct, _, Ht⟩ := target_rank hA hc₀ hc hC hR₀ h₁ hC₁ one_pos le_rfl hP
  obtain ⟨D, hD, Hw⟩ := wide_factor (c₀ := c₀) (c := c) (C := C) hA hR₀ (by positivity : 0 < 4 * R) hP
  obtain ⟨cp, _, Hb⟩ := branch_moment (c := c) (C := C) hA hc₀ hR₀ hP
  have Ce0 : 0 < Ce := by linarith
  refine ⟨Real.exp (-Cs - 1 / 2) * (c₁ / (Ce * D)), by positivity, fun a₀ C₀ ha => ?_⟩
  have elog : ∀ᶠ l : ℝ in atTop, Real.log l ≤ l / 4 ∧ 1 + Ce ≤ l ∧ Cs ≤ Real.log l := by
    refine Eventually.and ?_ ((eventually_ge_atTop _).and (Real.tendsto_log_atTop.eventually_ge_atTop Cs))
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 4 by norm_num), eventually_ge_atTop 1] with l h1 h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos (by linarith : 0 < l)] at h1
    linarith [le_abs_self (Real.log l)]
  filter_upwards [He a₀ C₀ ha, Hs a₀ C₀ ha, Ht 1 one_pos a₀ C₀ ha, Hw a₀ C₀, Hb a₀ C₀ ha, far_large A0 h₁ elog] with S He Hs Ht Hw Hb Hl w hwS hw y l hlong hlR
  subst hwS
  obtain ⟨e1, e2, e3, -⟩ := He w rfl hw y l hlong hlR
  obtain ⟨-, g1, g2⟩ := Hs w rfl hw y l hlong hlR
  obtain ⟨-, r0, s1, -⟩ := Ht w rfl hw y l hlong
  obtain ⟨x1, x2, m0, L1, -⟩ := Hb w rfl hw y hlong.right
  obtain ⟨j1, j2, j3⟩ := Hl hw.chain l hlong.large
  have L0 : 0 < w.L := by linarith
  have l1 : 1 ≤ l := by linarith
  have l0 : 0 < l := by linarith
  have ll := Real.log_nonneg l1
  have s0 : 0 < √w.m := Real.sqrt_pos.2 m0
  have mL : 0 < w.m / w.L := by positivity
  set p := w.dens (w.t y) / l with hp
  have dp : 0 < w.dens (w.t y) := lt_of_lt_of_le (by positivity) e3
  have p0 : 0 < p := by positivity
  set s := w.r y + p with hs
  set b := w.q.meas.quantile s with hb
  set a := 2 * Real.log l - Cs with ha'
  have a1 : Real.log l ≤ a := by linarith
  have a2 : a ≤ l := by linarith
  have near : ∀ z ∈ Ioc y b, |y - z| ≤ l := fun z hz => by
    have : 0 ≤ a / l := div_nonneg (by linarith) l0.le
    rw [abs_sub_comm, abs_of_pos (by linarith [hz.1])]; linarith [hz.2]
  have fA : rowFactor w.q (Ioc y b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (factor_le_of_near w.q measurableSet_Ioc near)
  have C1 : Ce / l ≤ 1 := by rw [div_le_one l0]; linarith
  have k1 : w.q.meas.real (Ioc y b) ≤ D * √w.m * (rowFactor w.q).real (Ioc y b) :=
    mass_le_factor w.q measurableSet_Ioc (by positivity) (fun z hz => Hw w rfl hw z (by rw [abs_le]; constructor <;> linarith [hz.1, hz.2])) fA
  have k2 : p ≤ w.q.meas.real (Ioc y b) := by
    have b1 : s ≤ w.q.meas.real (Iic b) := (isRank_quantile ⟨by linarith, s1⟩).2
    have b2 : w.q.meas.real (Iic b) = w.r y + w.q.meas.real (Ioc y b) := by
      rw [← Iic_union_Ioc_eq_Iic (by linarith : y ≤ b), measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]; rfl
    linarith
  set β := (rowFactor w.q).real (Ioc y b) with hβ
  have k3 : c₁ / (Ce * D) * √w.m ≤ l ^ 2 * β := by
    have b1 : c₁ / l ≤ 1 / w.L := by rw [div_le_div_iff₀ l0 L0]; linarith [hlong.large]
    have b2 : Ce⁻¹ * (w.m * (c₁ / l)) / l ≤ p := by
      rw [hp]; gcongr
      refine le_trans ?_ e3
      gcongr
      calc _ ≤ w.m * (1 / w.L) := by gcongr
        _ = _ := by ring
    have b3 := (b2.trans k2).trans k1
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < D * √w.m)
    calc _ = Ce⁻¹ * (w.m * (c₁ / l)) / l * l ^ 2 := by
          have e (t : ℝ) : D * t * (c₁ / (Ce * D) * t) = Ce⁻¹ * (t * t * (c₁ / l)) / l * l ^ 2 := by field_simp
          rw [e, Real.mul_self_sqrt m0.le]
      _ ≤ D * √w.m * β * l ^ 2 := by gcongr
      _ = _ := by ring
  refine le_trans ?_ (lower_moment_ge w.q (y := y) (l := l) (κ := Real.log l / l * (Real.exp (-l ^ 2 / 2) * (l ^ 2 * Real.exp (-Cs - 1 / 2)))) measurableSet_Ioc
    (fun z hz => mem_Iio.2 ?_) fA fun z hz => ?_)
  · calc _ = Real.log l / l * (Real.exp (-l ^ 2 / 2) * Real.exp (-Cs - 1 / 2)) * (c₁ / (Ce * D) * √w.m) := by ring
      _ ≤ Real.log l / l * (Real.exp (-l ^ 2 / 2) * Real.exp (-Cs - 1 / 2)) * (l ^ 2 * β) := by gcongr
      _ = _ := by ring
  · have : 0 < a / l := div_pos (by linarith) l0
    linarith [hz.2]
  · have v0 : 0 < z - y := by linarith [hz.1]
    have v1 : z - y ≤ l - a / l := by linarith [hz.2]
    have d1 : Real.log l / l ≤ l - (z - y) := by
      have : Real.log l / l ≤ a / l := by gcongr
      linarith
    have d2 : Real.exp (-l ^ 2 / 2) * (l ^ 2 * Real.exp (-Cs - 1 / 2)) ≤ wt y z := by
      have e : l ^ 2 = Real.exp (2 * Real.log l) := by rw [two_mul, Real.exp_add, Real.exp_log l0]; ring
      have b1 : (y - z) ^ 2 ≤ (l - a / l) ^ 2 := by rw [← neg_sq, neg_sub]; exact pow_le_pow_left₀ v0.le v1 2
      have b2 : (l - a / l) ^ 2 = l ^ 2 - 2 * a + (a / l) ^ 2 := by field_simp; ring
      have b4 : (a / l) ^ 2 ≤ 1 := pow_le_one₀ (div_nonneg (by linarith) l0.le) ((div_le_one l0).2 a2)
      rw [wt]
      nth_rw 2 [e]
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    exact mul_le_mul d1 d2 (by positivity) (by linarith [div_nonneg ll l0.le])

end RankData
end SGF
