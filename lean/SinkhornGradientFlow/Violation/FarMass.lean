module
public import SinkhornGradientFlow.Violation.Comparable
public import SinkhornGradientFlow.Violation.RemoteReflect
public import SinkhornGradientFlow.Violation.TailEvent
public import SinkhornGradientFlow.Admissible.Terminal

/-! # The barrier beyond the range, and masses of powers of `τ`

Manuscript, Appendix B, lines 15053–15084. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- lines 15071–15074: `μ ≥ c τ³` -/
theorem mu_lower (X : ℝ) : ∀ᶠ S in big, ∀ s, X * S.τ ^ 4 ≤ S.mu s := by
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  filter_upwards [big_cells, tendsto_K.eventually_ge_atTop 1, tendsto_inv_tau.eventually_ge_atTop (1 + |X| * G ^ 2)] with S hc hK hu s
  obtain ⟨hS, hc⟩ := hc
  have t0 := hS.tau_pos
  have n0 := hS.n_pos
  have q0 := hS.third_pos s
  have nt : S.n * S.τ ≤ 1 := by
    rw [RankData.K, le_div_iff₀ (by positivity)] at hK; linarith
  have k1 : S.τ * S.L s ≤ G := by
    calc _ ≤ S.τ * (G * S.τ⁻¹) := by gcongr; exact hc.L_le hS s
      _ = G := by field_simp
  rw [hS.tau_mul_L] at k1
  have k2 : 1 ≤ G * (S.n * S.third s) := by rwa [inv_le_iff_one_le_mul₀ (by positivity)] at k1
  have k3 : 1 ≤ G ^ 2 * (S.n * S.third s) ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ k2
  have k4 : X * G ^ 2 * S.τ ≤ 1 := by
    have a1 : |X| * G ^ 2 ≤ S.τ⁻¹ := by linarith
    calc _ ≤ |X| * G ^ 2 * S.τ := by gcongr; exact le_abs_self X
      _ ≤ S.τ⁻¹ * S.τ := by gcongr
      _ = 1 := by field_simp
  have k5 : (S.n * S.τ) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) nt
  rw [hS.mu_eq, le_div_iff₀ n0]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < G ^ 2 * (S.n : ℝ) ^ 2)
  calc _ = (X * G ^ 2 * S.τ) * (S.n * S.τ) ^ 3 := by ring
    _ ≤ 1 * 1 := mul_le_mul k4 k5 (by positivity) zero_le_one
    _ ≤ _ := by rw [mul_one]; exact k3.trans (le_of_eq (by ring))

/-- lines 15071–15074: `η_e ≥ τ^{P₀}`, `P₀ = 2 H₁ + 100` -/
theorem eta_lower (H₁ : ℕ) : ∀ᶠ S in big, S.τ ^ (2 * H₁ + 100) ≤ (1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ)) := by
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  filter_upwards [big_cells, mu_lower G, tendsto_inv_tau.eventually_ge_atTop G] with S hc hm hu
  obtain ⟨hS, hc⟩ := hc
  have h3 := hS.three_le
  have t0 := hS.tau_pos
  have L0 := hS.L_pos 1
  have t1 : S.τ ≤ 1 := by
    have : 1 ≤ S.τ⁻¹ := G1.trans hu
    exact (one_le_inv₀ t0).1 this
  have e : S.n - 1 + 1 = S.n := by omega
  have k1 := (hc.mass (S.n - 1) (by omega) 1 ⟨(hS.cut_lt_one (by omega)).le, by rw [e, hS.cut_n]⟩).1
  rw [e, hS.cut_n, inv_mul_le_iff₀ G0] at k1
  have k2 : S.τ ^ 4 ≤ 1 - S.cut (S.n - 1) := le_of_mul_le_mul_left ((hm 1).trans k1) G0
  have k3 : S.L 1 ≤ (S.τ ^ 2)⁻¹ := by
    calc _ ≤ G * S.τ⁻¹ := hc.L_le hS 1
      _ ≤ S.τ⁻¹ * S.τ⁻¹ := by gcongr
      _ = _ := by rw [← mul_inv, pow_two]
  have k4 : S.τ ^ (2 * H₁) ≤ S.L 1 ^ (-(H₁ : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    calc _ = (((S.τ ^ 2)⁻¹) ^ H₁)⁻¹ := by rw [inv_pow, inv_inv, ← pow_mul]
      _ ≤ _ := by gcongr
  calc _ = S.τ ^ 96 * (S.τ ^ 4 * S.τ ^ (2 * H₁)) := by ring
    _ ≤ 1 * (S.τ ^ 4 * S.τ ^ (2 * H₁)) := by gcongr; exact pow_le_one₀ t0.le t1
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul k2 k4 (by positivity) (k2.trans' (by positivity))

/-- (sc:recurrence) and (sc:xposition) for `k ≥ J_τ` -/
theorem centre_dist {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ D : ℝ, 0 < D ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big,
    ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → firstTime S.τ ≤ w.k →
      |w.xk - w.cs| ≤ D * w.L⁻¹ ∧ |w.aj (w.k + 1) - w.cs| ≤ D * w.L⁻¹ ∧ |w.bj (w.k + 1) - w.cs| ≤ D * w.L⁻¹ := by
  have A0 : 0 < A := by linarith
  obtain ⟨Cl, hCl, Hl⟩ := x_late hA hc₀ hR hP
  obtain ⟨Cr, hCr, Hr⟩ := recurrence hA hc₀ hR hP
  refine ⟨Cl + Cr + A, by positivity, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, Hl a₀ C₀ ha, Hr a₀ C₀ ha, chain_large A0 (eventually_ge_atTop 1)] with S hS Hl Hr hL w hwS hw hk
  subst hwS
  have L1 := hL hw.chain
  have L0 : 0 < w.L := by linarith
  have Li : 0 < w.L⁻¹ := inv_pos.2 L0
  have m0 := hw.chain.m_pos hS A0
  have k1 := Hl w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.enough hw.test hw.chain (.inl hk)
  change |w.xk - _| ≤ _ at k1
  have k2 := Hr w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.test hw.chain w.k le_rfl (by omega)
  change |_ - (1 - w.h) * w.xk - _| ≤ _ at k2
  have k3 := x_mem A0 m0 hw.chain (w.k + 1) le_rfl (by omega)
  set x' := (orbit w.ν w.q₀ w.h (w.k + 1)).meas.quantile w.ss
  have k4 := hw.chain.last
  have hh := hw.data.step
  have k5 : |x' - w.cs| ≤ (Cl + Cr) * w.L⁻¹ := by
    have e : x' - w.cs = (x' - (1 - w.h) * w.xk - w.h * w.cs) + (1 - w.h) * (w.xk - w.cs) := by ring
    rw [e, add_mul, add_comm (Cl * _)]
    refine (abs_add_le _ _).trans (add_le_add k2 ?_)
    rw [abs_mul, abs_of_nonneg (by linarith [hh.2])]
    calc _ ≤ 1 * |w.xk - w.cs| := by gcongr; linarith [hh.1]
      _ ≤ _ := by rw [one_mul]; exact k1
  have k6 := abs_le.1 k5
  have pA : 0 < A * w.L⁻¹ := by positivity
  have pr : 0 < Cr * w.L⁻¹ := by positivity
  have e : (Cl + Cr + A) * w.L⁻¹ = (Cl + Cr) * w.L⁻¹ + A * w.L⁻¹ := by ring
  have e' : (Cl + Cr) * w.L⁻¹ = Cl * w.L⁻¹ + Cr * w.L⁻¹ := by ring
  rw [e]
  refine ⟨by linarith, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [k3.1, k3.2]

theorem Barrier.neg {τ H₀ : ℝ} {P₀ : ℕ} {q ν : PTwo ℝ} {h : ℝ} (hν : HasGaussianMoment ν.meas) (hb : Barrier τ H₀ P₀ q ν h) :
    Barrier τ H₀ P₀ (negLaw q) (negLaw ν) h := by
  have ici (x : ℝ) : (negLaw q).meas.real (Ici x) = q.meas.real (Iic (-x)) := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, ← neg_neg x, negLaw_Iio, neg_neg, sub_sub_cancel]
  have iic (x : ℝ) : (negLaw q).meas.real (Iic x) = q.meas.real (Ici (-x)) := by
    rw [← neg_neg x, negLaw_Iic, neg_neg, ← probReal_compl_eq_one_sub measurableSet_Iio, compl_Iio]
  intro A₀ hA
  obtain ⟨h1, h2⟩ := hb (-A₀) (by rwa [abs_neg])
  refine ⟨fun h3 y hy => ?_, fun h3 y hy => ?_⟩
  · have := h2 (by rwa [ici] at h3) (-y) (by linarith)
    rw [← neg_neg y, mapT_neg hν]; linarith
  · have := h1 (by rwa [iic] at h3) (-y) (by linarith)
    rw [← neg_neg y, mapT_neg hν]; linarith

/-- lines 15076–15082: no return from the right if the mass beyond `sup I_k + ρ L` is at least `τ^{P₀}` -/
theorem far_right {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) {ρ : ℝ} (hρ : 0 < ρ) (P₀ : ℕ) :
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → firstTime S.τ ≤ w.k → Barrier S.τ 1 P₀ w.q w.ν w.h →
      S.τ ^ P₀ ≤ w.q.meas.real (Ioi (w.bj w.k + ρ * w.L)) → ∀ y, 1 / S.τ ^ 10 ≤ y → w.bj (w.k + 1) < w.T y := by
  intro a₀ C₀ ha
  have A0 : 0 < A := by linarith
  obtain ⟨D, hD, Hd⟩ := centre_dist (c := c) (C := C) hA hc₀ hR hP
  obtain ⟨N, N0, Hn⟩ := late_centre (c := c) (C := C) hA hc₀ hR hP
  filter_upwards [big_valid, Hd a₀ C₀ ha, Hn a₀ C₀ ha, chain_large A0 (eventually_ge_atTop (1 + 2 * D / ρ)), tendsto_inv_tau.eventually_ge_atTop (1 + N + 2 * D)]
    with S hS Hd Hn hL hu w hwS hw hk hb hm y hy
  subst hwS
  have big := hL hw.chain
  have p : 0 < 2 * D / ρ := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have Li := inv_le_one_of_one_le₀ L1
  have DL : D * w.L⁻¹ ≤ D := mul_le_of_le_one_right hD.le Li
  obtain ⟨d1, -, d2⟩ := Hd w rfl hw hk
  have d1 := abs_le.1 d1
  have d2 := abs_le.1 d2
  have x1 := abs_le.1 (Hn w rfl hw hk).1
  have hx := x_mem A0 (hw.chain.m_pos hS A0) hw.chain w.k (by omega) (by omega)
  change w.xk ∈ _ at hx
  set u := w.S.τ⁻¹ with hu'
  have u1 : 1 ≤ u := by linarith
  have u2 : 1 ≤ u ^ 2 := one_le_pow₀ u1
  have k1 : (N + 2 * D) * u ^ 2 ≤ u ^ 3 := by
    calc _ ≤ u * u ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have k2 : 2 * D ≤ 2 * D * u ^ 2 := le_mul_of_one_le_right (by positivity) u2
  have k3 : 2 * D ≤ ρ * w.L := by
    have : 2 * D / ρ ≤ w.L := by linarith
    rw [div_le_iff₀ hρ] at this; linarith
  refine (hb (w.bj (w.k + 1)) ?_).1 (hm.trans (measureReal_mono fun z hz => ?_)) y hy
  · rw [one_div, ← inv_pow, abs_le]; constructor <;> linarith
  · have hz : w.bj w.k + ρ * w.L < z := hz
    change w.bj (w.k + 1) ≤ z
    linarith [hx.2]

/-- the same on the left -/
theorem far_left {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) {ρ : ℝ} (hρ : 0 < ρ) (P₀ : ℕ) :
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → firstTime S.τ ≤ w.k → Barrier S.τ 1 P₀ w.q w.ν w.h →
      S.τ ^ P₀ ≤ w.q.meas.real (Iio (w.aj w.k - ρ * w.L)) → ∀ y, y ≤ -(1 / S.τ ^ 10) → w.T y < w.aj (w.k + 1) := by
  intro a₀ C₀ ha
  filter_upwards [big_reflect_pair (far_right (c := c) (C := C) hA hc₀ hR hP hρ P₀ a₀ C₀ ha)] with S H w hwS hw hk hb hm y hy
  obtain ⟨hS, S', hS', hr, H⟩ := H
  subst hwS
  obtain ⟨o1, o2, o3, -⟩ := ok_neg hS hS' hr hw
  have e : S'.τ = w.S.τ := hr.2.1
  have k := H (w.neg S') rfl o1 (by rw [e]; exact hk) (by rw [e, o2]; exact hb.neg (hw.data.gmoment hS)) (by
    rw [e, o2]
    change _ ≤ (negLaw w.q).meas.real (Ioi (-w.aj w.k + ρ * w.L))
    rw [show -w.aj w.k + ρ * w.L = -(w.aj w.k - ρ * w.L) by ring, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, negLaw_Iic, sub_sub_cancel]
    exact hm) (-y) (by rw [e]; linarith)
  rw [o3] at k
  change -w.aj (w.k + 1) < _ at k
  linarith

end RankData
end SGF
