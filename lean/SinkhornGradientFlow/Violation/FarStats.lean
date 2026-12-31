module
public import SinkhornGradientFlow.Violation.TargetStats
public import SinkhornGradientFlow.Violation.GoodRanks

/-! # The target near a distant position

Manuscript, Appendix B, lines 14759–14816: the tangent to `log P` at `t`, and (sc:scoret), (sc:stats) for `|t - c_*| ≲ ℓ`, `ℓ ≳ L`, with small constants. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the density of the rescaled target -/
@[expose] def rdens (S : RankData) (z : ℝ) : ℝ := S.τ * lineDensity S.U (S.τ * z)

theorem rdens_pos {S : RankData} (hS : S.Valid) (z : ℝ) : 0 < S.rdens z := mul_pos hS.tau_pos (hS.target.density_pos _)

theorem setIntegral_P {S : RankData} (hS : S.Valid) {s : Set ℝ} (hs : MeasurableSet s) (F : ℝ → ℝ) : ∫ y in s, F y ∂S.P.meas = ∫ y in s, F y * S.rdens y := by
  have hp := (hS.target.rescaled hS.tau_pos hS.rescaled).2.2.2
  rw [hp.setIntegral_density hs]
  refine setIntegral_congr_fun hs fun y _ => ?_
  have e : ∫ x, Real.exp (-S.U (S.τ * x)) = S.τ⁻¹ * ∫ x, Real.exp (-S.U x) := by
    have := Measure.integral_comp_mul_left (fun x => Real.exp (-S.U x)) S.τ
    rw [this, abs_of_pos (inv_pos.2 hS.tau_pos), smul_eq_mul]
  have t0 := hS.tau_pos
  simp only [rdens, lineDensity]
  rw [e]; field_simp

theorem real_P {S : RankData} (hS : S.Valid) {s : Set ℝ} (hs : MeasurableSet s) : S.P.meas.real s = ∫ y in s, S.rdens y := by
  have := setIntegral_P hS hs fun _ => 1
  simpa using this

theorem continuous_rdens {S : RankData} (hS : S.Valid) : Continuous S.rdens := by
  have := hS.target.continuous_density
  unfold rdens; fun_prop

/-- the tangent to `log P` at `t` -/
theorem rdens_le {S : RankData} (hS : S.Valid) (t z : ℝ) : S.rdens z ≤ S.rdens t * Real.exp (S.τ * |deriv S.U (S.τ * t)| * |z - t|) := by
  have t0 := hS.tau_pos
  have k := (hS.target.taylor (S.τ * t) (S.τ * z)).1
  have a : -(deriv S.U (S.τ * t) * (S.τ * z - S.τ * t)) ≤ S.τ * |deriv S.U (S.τ * t)| * |z - t| := by
    have e : S.τ * |deriv S.U (S.τ * t)| * |z - t| = |deriv S.U (S.τ * t) * (S.τ * z - S.τ * t)| := by
      rw [← mul_sub, abs_mul, abs_mul, abs_of_pos t0]; ring
    rw [e]; exact neg_le_abs _
  rw [rdens, rdens, hS.target.density_eq (S.τ * t) (S.τ * z), mul_assoc]
  have := hS.target.density_pos (S.τ * t)
  gcongr
  nlinarith [sq_nonneg (S.τ * z - S.τ * t)]

theorem le_rdens {S : RankData} (hS : S.Valid) (t z : ℝ) : S.rdens t * Real.exp (-(S.τ * |deriv S.U (S.τ * t)| * |z - t| + S.τ ^ 2 * (z - t) ^ 2)) ≤ S.rdens z := by
  have t0 := hS.tau_pos
  have k := (hS.target.taylor (S.τ * t) (S.τ * z)).2
  have a : deriv S.U (S.τ * t) * (S.τ * z - S.τ * t) ≤ S.τ * |deriv S.U (S.τ * t)| * |z - t| := by
    have e : S.τ * |deriv S.U (S.τ * t)| * |z - t| = |deriv S.U (S.τ * t) * (S.τ * z - S.τ * t)| := by
      rw [← mul_sub, abs_mul, abs_mul, abs_of_pos t0]; ring
    rw [e]; exact le_abs_self _
  rw [rdens, rdens, hS.target.density_eq (S.τ * t) (S.τ * z), mul_assoc]
  have := hS.target.density_pos (S.τ * t)
  gcongr
  have e : (S.τ * z - S.τ * t) ^ 2 = S.τ ^ 2 * (z - t) ^ 2 := by ring
  linarith

/-- lines 14766–14776: the two integrals of the swaps -/
theorem swap_integrals_le {S : RankData} (hS : S.Valid) {t Δ a : ℝ} (ha : S.τ * |deriv S.U (S.τ * t)| ≤ a) (hΔ : a < Δ) :
    ∫ z in Iic t, Real.exp (-(Δ * (t - z))) ∂S.P.meas + ∫ z in Ici t, Real.exp (-(Δ * (z - t))) ∂S.P.meas ≤ 2 * (S.rdens t / (Δ - a)) := by
  have d : 0 < Δ - a := by linarith
  have p := rdens_pos hS t
  have h1 : ∫ z in Iic t, Real.exp (-(Δ * (t - z))) ∂S.P.meas ≤ S.rdens t / (Δ - a) := by
    rw [setIntegral_P hS measurableSet_Iic]
    have i : IntegrableOn (fun z => S.rdens t * Real.exp (-((Δ - a) * t)) * Real.exp ((Δ - a) * z)) (Iic t) := (integrableOn_exp_mul_Iic d t).const_mul _
    have e : ∫ z in Iic t, S.rdens t * Real.exp (-((Δ - a) * t)) * Real.exp ((Δ - a) * z) = S.rdens t / (Δ - a) := by
      rw [integral_const_mul, integral_exp_mul_Iic d]
      have : Real.exp (-((Δ - a) * t)) * Real.exp ((Δ - a) * t) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [mul_div_assoc', mul_assoc, this, mul_one]
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => (mul_pos (Real.exp_pos _) (rdens_pos hS z)).le) i ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun z (hz : z ≤ t) => ?_))
    have k := rdens_le hS t z
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hz)] at k
    calc _ ≤ Real.exp (-(Δ * (t - z))) * (S.rdens t * Real.exp (a * (t - z))) := by
          refine mul_le_mul_of_nonneg_left (k.trans ?_) (Real.exp_pos _).le
          gcongr
      _ = S.rdens t * (Real.exp (-(Δ * (t - z))) * Real.exp (a * (t - z))) := by ring
      _ = S.rdens t * (Real.exp (-((Δ - a) * t)) * Real.exp ((Δ - a) * z)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = _ := by ring
  have h2 : ∫ z in Ici t, Real.exp (-(Δ * (z - t))) ∂S.P.meas ≤ S.rdens t / (Δ - a) := by
    rw [setIntegral_P hS measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have d' : -(Δ - a) < 0 := by linarith
    have i : IntegrableOn (fun z => S.rdens t * Real.exp ((Δ - a) * t) * Real.exp (-(Δ - a) * z)) (Ioi t) := (integrableOn_exp_mul_Ioi d' t).const_mul _
    have e : ∫ z in Ioi t, S.rdens t * Real.exp ((Δ - a) * t) * Real.exp (-(Δ - a) * z) = S.rdens t / (Δ - a) := by
      rw [integral_const_mul, integral_exp_mul_Ioi d']
      have : Real.exp ((Δ - a) * t) * Real.exp (-(Δ - a) * t) = 1 := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      rw [neg_div_neg_eq, mul_div_assoc', mul_assoc, this, mul_one]
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => (mul_pos (Real.exp_pos _) (rdens_pos hS z)).le) i ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z (hz : t < z) => ?_))
    have k := rdens_le hS t z
    rw [abs_of_nonneg (sub_nonneg.2 hz.le)] at k
    calc _ ≤ Real.exp (-(Δ * (z - t))) * (S.rdens t * Real.exp (a * (z - t))) := by
          refine mul_le_mul_of_nonneg_left (k.trans ?_) (Real.exp_pos _).le
          gcongr
      _ = S.rdens t * (Real.exp (-(Δ * (z - t))) * Real.exp (a * (z - t))) := by ring
      _ = S.rdens t * (Real.exp ((Δ - a) * t) * Real.exp (-(Δ - a) * z)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = _ := by ring
  linarith

/-- lines 14808–14812: the distribution function of the target near `t` -/
theorem Phi_shift {S : RankData} (hS : S.Valid) {t e : ℝ} (he : 0 ≤ e) (h : S.τ * |deriv S.U (S.τ * t)| * e + S.τ ^ 2 * e ^ 2 ≤ 1 / 2) :
    S.P.meas.real (Iic t) + S.rdens t * e / 2 ≤ S.P.meas.real (Iic (t + e)) ∧ S.P.meas.real (Iic (t - e)) + S.rdens t * e / 2 ≤ S.P.meas.real (Iic t) := by
  have t0 := hS.tau_pos
  have p := rdens_pos hS t
  have low (z : ℝ) (hz : |z - t| ≤ e) : S.rdens t / 2 ≤ S.rdens z := by
    refine le_trans ?_ (le_rdens hS t z)
    rw [div_eq_mul_inv]
    gcongr
    have e2 : (z - t) ^ 2 ≤ e ^ 2 := by rw [← sq_abs]; gcongr
    have k : S.τ * |deriv S.U (S.τ * t)| * |z - t| + S.τ ^ 2 * (z - t) ^ 2 ≤ 1 / 2 := le_trans (by gcongr) h
    have := Real.add_one_le_exp (-(S.τ * |deriv S.U (S.τ * t)| * |z - t| + S.τ ^ 2 * (z - t) ^ 2))
    linarith
  have key {a b : ℝ} (hab : a ≤ b) (hb : b - a = e) (hn : ∀ z ∈ Ioc a b, |z - t| ≤ e) : S.P.meas.real (Iic a) + S.rdens t * e / 2 ≤ S.P.meas.real (Iic b) := by
    have k1 : S.P.meas.real (Iic b) = S.P.meas.real (Iic a) + S.P.meas.real (Ioc a b) := by
      rw [← measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic hab]
    have k2 : S.rdens t / 2 * e ≤ S.P.meas.real (Ioc a b) := by
      rw [real_P hS measurableSet_Ioc]
      have := setIntegral_mono_on (μ := volume) (s := Ioc a b) (f := fun _ => S.rdens t / 2) (g := S.rdens) (integrableOn_const (by simp))
        ((continuous_rdens hS).integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun z hz => low z (hn z hz)
      rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, hb, mul_comm] at this
    rw [k1]; linarith
  constructor
  · exact key (by linarith) (by ring) fun z hz => by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
  · exact key (by linarith) (by ring) fun z hz => by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]

/-- (sc:scoret), (sc:stats) with small constants, for `|t - c_*| ≤ D ℓ`, `ℓ ≥ c₁ L` -/
theorem far_stats {A c₁ D : ℝ} (hA : 1 ≤ A) (h₁ : 0 < c₁) (hD : 0 < D) : ∀ ε > 0, ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ}
    {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ t l : ℝ, c₁ * L ≤ l → |t - cs| ≤ D * l →
      S.Valid ∧ 0 < m ∧ ε⁻¹ ≤ L ∧ ε⁻¹ ≤ l ∧ S.τ ≤ ε ∧ S.τ * |deriv S.U (S.τ * t)| ≤ ε * l ∧ m / L * Real.exp (-(ε * l ^ 2)) ≤ S.rdens t ∧
        S.rdens t ≤ m / L * Real.exp (ε * l ^ 2) ∧ S.mu (S.P.meas.real (Iic t)) ≤ m * Real.exp (ε * l ^ 2) := by
  intro ε hε
  have A0 : 0 < A := by linarith
  obtain ⟨B, hB, He⟩ := chain_ends hA
  obtain ⟨C, hC, Ht⟩ := target_stats hB.le
  have lA : 0 ≤ Real.log (A ^ 2) := Real.log_nonneg (one_le_pow₀ hA)
  set X := C * (1 + A * D) + Real.log (A ^ 2) + C * A with hX
  have X0 : 0 < X := by positivity
  set Y := C * D ^ 2 + 2 * D with hY
  have Y0 : 0 < Y := by positivity
  filter_upwards [big_valid, He, Ht, chain_large A0 (eventually_ge_atTop (1 + c₁⁻¹ + (c₁⁻¹) ^ 2 + ε⁻¹ + c₁⁻¹ * ε⁻¹ + 2 * X / ε)),
    tendsto_inv_tau.eventually_ge_atTop (1 + ε⁻¹ + 2 * Y / ε)] with S hS He Ht hL hu c₀ h m L cs ss Q ν k J uj vj aj bj hc t l hl ht
  have big := hL hc
  have m0 := hc.m_pos hS A0
  have t0 := hS.tau_pos
  have ci : 0 < c₁⁻¹ := inv_pos.2 h₁
  have ei : 0 < ε⁻¹ := inv_pos.2 hε
  have p1 : 0 < 2 * X / ε := by positivity
  have p2 : 0 < 2 * Y / ε := by positivity
  have p3 : 0 < c₁⁻¹ * ε⁻¹ := by positivity
  have L1 : 1 ≤ L := by nlinarith [sq_nonneg c₁⁻¹]
  have L0 : 0 < L := by linarith
  have lc (x : ℝ) (hx : c₁⁻¹ * x ≤ L) : x ≤ l := by
    refine le_trans ?_ hl
    calc x = c₁ * (c₁⁻¹ * x) := by field_simp
      _ ≤ _ := by gcongr
  have l1 : 1 ≤ l := lc 1 (by nlinarith [sq_nonneg c₁⁻¹])
  have l0 : 0 < l := by linarith
  have le : ε⁻¹ ≤ l := lc _ (by nlinarith [sq_nonneg c₁⁻¹])
  have lL : L ≤ l ^ 2 := by
    have a1 : c₁⁻¹ ^ 2 ≤ L := by linarith
    calc L = c₁ ^ 2 * (c₁⁻¹ ^ 2 * L) := by field_simp
      _ ≤ c₁ ^ 2 * (L * L) := by gcongr
      _ = (c₁ * L) ^ 2 := by ring
      _ ≤ _ := by gcongr
  -- `τ` is small
  have τ1 : S.τ ≤ 1 := by
    have : 1 ≤ S.τ⁻¹ := by linarith
    exact (one_le_inv₀ t0).1 this
  have τ2 : S.τ ≤ ε := by
    have : ε⁻¹ ≤ S.τ⁻¹ := by linarith
    exact (inv_le_inv₀ hε t0).1 this
  have τ3 : Y * S.τ ^ 2 ≤ ε / 2 := by
    have a1 : 2 * Y / ε * S.τ ≤ 1 := by
      calc _ ≤ S.τ⁻¹ * S.τ := by gcongr; linarith
        _ = 1 := inv_mul_cancel₀ t0.ne'
    have a2 : Y * S.τ = ε / 2 * (2 * Y / ε * S.τ) := by field_simp
    calc Y * S.τ ^ 2 = Y * S.τ * S.τ := by ring
      _ ≤ Y * S.τ * 1 := by gcongr
      _ ≤ ε / 2 * 1 := by rw [mul_one, a2]; gcongr
      _ = _ := mul_one _
  have u2 : X * L⁻¹ ≤ ε / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ L0]
    have : 2 * X / ε ≤ L := by nlinarith [sq_nonneg c₁⁻¹]
    rw [div_le_iff₀ hε] at this; linarith
  -- the scales at `u_k`
  set s₀ := uj k with hs₀
  obtain ⟨m1, m2, L2, L3⟩ := hc.scales k (by omega) (by omega) _ (.inl rfl)
  rw [← hs₀] at m1 m2 L2 L3
  obtain ⟨-, e1⟩ := He hc k (by omega) (by omega)
  have mem := (hc.rank_mem hS (by omega : k ≤ k + 1) (by omega)).1
  have L4 := hS.L_pos s₀
  have m4 := hS.mu_pos s₀
  have e2 : |S.τ * cs - S.pos s₀| ≤ B * S.len s₀ := by
    rw [hS.Y_clip] at e1
    have : S.τ * cs - S.pos s₀ = S.τ * (cs - S.pos s₀ / S.τ) := by field_simp
    rw [this, abs_mul, abs_of_pos t0, hS.len_eq]
    calc _ ≤ S.τ * (B * S.L s₀) := by gcongr
      _ = _ := by ring
  obtain ⟨k1, k2⟩ := Ht s₀ mem cs e2 t
  have iL : (S.L s₀)⁻¹ ≤ A * L⁻¹ := by
    have := inv_anti₀ (by positivity) L2
    rwa [mul_inv, inv_inv] at this
  have T0 := abs_nonneg (t - cs)
  refine ⟨hS, m0, by nlinarith [sq_nonneg c₁⁻¹], le, τ2, ?_, ?_⟩
  · refine k1.trans ?_
    calc _ ≤ C * (A * L⁻¹) + 2 * S.τ ^ 2 * (D * l) := by rw [div_eq_mul_inv]; gcongr
      _ = C * A * L⁻¹ * 1 + 2 * D * S.τ ^ 2 * l := by ring
      _ ≤ X * L⁻¹ * l + Y * S.τ ^ 2 * l := by
        have a1 : C * A ≤ X := by
          have : 0 ≤ C * (1 + A * D) + Real.log (A ^ 2) := by positivity
          linarith
        have a2 : 2 * D ≤ Y := by
          have : 0 ≤ C * D ^ 2 := by positivity
          linarith
        gcongr
      _ ≤ ε / 2 * l + ε / 2 * l := by gcongr
      _ = _ := by ring
  have k3 : C * (1 + |t - cs| / S.L s₀ + S.τ ^ 2 * (t - cs) ^ 2) + Real.log (A ^ 2) ≤ ε * l ^ 2 := by
    have b1 : |t - cs| / S.L s₀ ≤ A * D * L⁻¹ * l ^ 2 := by
      rw [div_eq_mul_inv]
      calc _ ≤ D * l * (A * L⁻¹) := by gcongr
        _ = A * D * L⁻¹ * (l * 1) := by ring
        _ ≤ A * D * L⁻¹ * (l * l) := by gcongr
        _ = _ := by ring
    have b2 : (t - cs) ^ 2 ≤ D ^ 2 * l ^ 2 := by rw [← sq_abs, ← mul_pow]; gcongr
    have b3 : 1 ≤ L⁻¹ * l ^ 2 := by rw [← inv_mul_cancel₀ L0.ne']; gcongr
    calc _ ≤ C * (L⁻¹ * l ^ 2 + A * D * L⁻¹ * l ^ 2 + S.τ ^ 2 * (D ^ 2 * l ^ 2)) + Real.log (A ^ 2) * (L⁻¹ * l ^ 2) := by
          refine add_le_add (by gcongr) (le_mul_of_one_le_right lA b3)
      _ = ((C * (1 + A * D) + Real.log (A ^ 2)) * L⁻¹ + C * D ^ 2 * S.τ ^ 2) * l ^ 2 := by ring
      _ ≤ (X * L⁻¹ + Y * S.τ ^ 2) * l ^ 2 := by
        have a1 : C * (1 + A * D) + Real.log (A ^ 2) ≤ X := by
          have : 0 ≤ C * A := by positivity
          linarith
        have a2 : C * D ^ 2 ≤ Y := by linarith
        gcongr
      _ ≤ (ε / 2 + ε / 2) * l ^ 2 := by gcongr
      _ = _ := by ring
  have pp := rdens_pos hS t
  have pr := hS.mu_pos (S.P.meas.real (Iic t))
  have j1 := (abs_le.1 ((le_add_of_nonneg_right (abs_nonneg _)).trans k2))
  have j2 := (abs_le.1 ((le_add_of_nonneg_left (abs_nonneg _)).trans k2)).2
  have r0 : 0 < S.mu s₀ / S.L s₀ := div_pos m4 L4
  have A2 : 0 < A ^ 2 := by positivity
  change _ ≤ Real.log (S.rdens t / _) ∧ Real.log (S.rdens t / _) ≤ _ at j1
  have r1 : S.mu s₀ / S.L s₀ ≤ A ^ 2 * (m / L) := by
    calc _ ≤ A * m / (A⁻¹ * L) := by gcongr
      _ = _ := by field_simp
  have r2 : m / L ≤ A ^ 2 * (S.mu s₀ / S.L s₀) := by
    calc _ = A ^ 2 * (A⁻¹ * m / (A * L)) := by field_simp
      _ ≤ _ := by gcongr
  have eA : Real.exp (Real.log (A ^ 2)) = A ^ 2 := Real.exp_log A2
  refine ⟨?_, ?_, ?_⟩
  · have a1 : Real.exp (-(ε * l ^ 2) + Real.log (A ^ 2)) ≤ S.rdens t / (S.mu s₀ / S.L s₀) := by
      rw [← Real.le_log_iff_exp_le (by positivity)]; linarith [j1.1]
    rw [le_div_iff₀ r0, Real.exp_add, eA] at a1
    calc _ ≤ A ^ 2 * (S.mu s₀ / S.L s₀) * Real.exp (-(ε * l ^ 2)) := by gcongr
      _ ≤ _ := by linarith
  · have a1 : S.rdens t / (S.mu s₀ / S.L s₀) ≤ Real.exp (ε * l ^ 2 - Real.log (A ^ 2)) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith [j1.2]
    rw [div_le_iff₀ r0, Real.exp_sub, eA] at a1
    calc _ ≤ _ := a1
      _ ≤ Real.exp (ε * l ^ 2) / A ^ 2 * (A ^ 2 * (m / L)) := by gcongr
      _ = _ := by field_simp
  · have a1 : S.mu (S.P.meas.real (Iic t)) / S.mu s₀ ≤ Real.exp (ε * l ^ 2 - Real.log (A ^ 2)) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    rw [div_le_iff₀ m4, Real.exp_sub, eA] at a1
    calc _ ≤ _ := a1
      _ ≤ Real.exp (ε * l ^ 2) / A ^ 2 * (A * m) := by gcongr
      _ ≤ Real.exp (ε * l ^ 2) / A ^ 2 * (A ^ 2 * m) := by gcongr; exact le_self_pow₀ hA two_ne_zero
      _ = _ := by field_simp

end RankData
end SGF
