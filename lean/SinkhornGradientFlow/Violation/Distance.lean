module
public import SinkhornGradientFlow.Violation.TargetRank

/-! # A first bound for the distance between preimages

Manuscript, Appendix B, lines 14829–14840, (sc:Drough). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- lines 14829–14838: the interval `I_k` in the lower part of the moment at `y` -/
theorem branch_moment {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ cp : ℝ, 0 < cp ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ y, w.x + w.L⁻¹ ≤ y → w.xk ≤ w.bj w.k ∧ w.bj w.k ≤ y ∧ 0 < w.m ∧ 1 ≤ w.L ∧
      ∀ l, 0 < l → l * Real.exp (-(y - w.xk + A * w.L ^ (-3 : ℤ)) ^ 2 / 2) * (cp * √w.m) ≤ ∫ z in Iio (y + l), (l - (z - y)) * wt y z ∂rowFactor w.q := by
  have A0 : 0 < A := by linarith
  obtain ⟨cp, Cp, hcp, hCp, Hp⟩ := packet_bounds hA hc₀ hR hP
  refine ⟨cp, hcp, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, Hp a₀ C₀ ha, chain_large A0 (eventually_ge_atTop 1)] with S hS Hp hL w hwS hw y hy
  subst hwS
  have L1 := hL hw.chain
  have L0 : 0 < w.L := by linarith
  have m0 := hw.chain.m_pos hS A0
  have hx := x_mem A0 m0 hw.chain w.k (by omega) (by omega)
  change w.xk ∈ _ at hx
  have hb : w.bj w.k ≤ y := by
    have := hw.centre.half.2.2
    have e : (2 * w.L)⁻¹ ≤ w.L⁻¹ := inv_anti₀ L0 (by linarith)
    linarith
  refine ⟨hx.2, hb, m0, L1, fun l hl => ?_⟩
  obtain ⟨-, b1, -⟩ := Hp w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.test hw.chain w.k le_rfl (by omega)
  change _ ≤ rowFactor w.q _ at b1
  have hw3 := hw.chain.width w.k le_rfl (by omega)
  set I := Icc (w.aj w.k) (w.bj w.k) with hI
  set D := y - w.xk + A * w.L ^ (-3 : ℤ) with hD
  have near : ∀ z ∈ I, |y - z| ≤ D := fun z hz => by
    rw [abs_of_nonneg (by linarith [hz.2])]; linarith [hz.1, hx.2]
  have fI : rowFactor w.q I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (factor_le_of_near w.q measurableSet_Icc near)
  have k1 : cp * √w.m ≤ (rowFactor w.q).real I := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (show 0 ≤ cp * √w.m by positivity)]
    exact ENNReal.toReal_mono fI b1
  refine le_trans ?_ (lower_moment_ge w.q (y := y) (l := l) (κ := l * Real.exp (-D ^ 2 / 2)) measurableSet_Icc (fun z hz => mem_Iio.2 (by linarith [hz.2])) fI fun z hz => ?_)
  · gcongr
  · have a1 : Real.exp (-D ^ 2 / 2) ≤ wt y z := by
      rw [wt]; refine Real.exp_le_exp.2 ?_
      have : (y - z) ^ 2 ≤ D ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (near z hz) 2
      linarith
    exact mul_le_mul (by linarith [hz.2]) a1 (Real.exp_pos _).le (by linarith [hz.2])

/-- **l. 14829–14840, (sc:Drough)**, from `𝖲(y) - y ≥ θ ℓ` -/
theorem rough_distance {A c₀ c C R₀ c₁ C₁ θ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∀ δ > 0, ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ θ y l → (θ - δ) * l ≤ y - w.xk := by
  intro δ hδ a₀ C₀ ha
  have A0 : 0 < A := by linarith
  obtain ⟨cp, hcp, Hb⟩ := branch_moment (c := c) (C := C) hA hc₀ hR hP
  obtain ⟨Cr, hCr, Hr⟩ := rough_plus
  obtain ⟨_, _, Ht⟩ := target_rank hA hc₀ hc hC hR h₁ hC₁ hθ hθ1 hP
  have Cr0 : 0 < Cr := by linarith
  set ε := δ * θ / 4 with hε
  have ε0 : 0 < ε := by positivity
  have ev : ∀ᶠ l : ℝ in atTop, Cr / (cp * θ) * l ^ 0 ≤ Real.exp (ε / 2 * l ^ 2) ∧ 1 + 1 / θ + 2 * A / δ + 2 * Cr * θ / ε ≤ l :=
    (exp_sq_large _ 0 (by positivity)).and (eventually_ge_atTop _)
  filter_upwards [Hb a₀ C₀ ha, Hr, Ht ε ε0 a₀ C₀ ha, spread_high hR (by omega : 2 ≤ P₂), far_large A0 h₁ ev, big_valid] with S Hb Hr Ht Hsp Hl hS w hwS hw y l hlong
  subst hwS
  obtain ⟨x1, x2, m0, L1, Hb⟩ := Hb w rfl hw y hlong.right
  obtain ⟨-, -, -, -, -, m1, -⟩ := Ht w rfl hw y l hlong
  obtain ⟨e1, l1⟩ := Hl hw.chain l hlong.large
  rw [pow_zero, mul_one] at e1
  have q1 : 0 < 1 / θ := by positivity
  have q2 : 0 < 2 * A / δ := by positivity
  have q3 : 0 < 2 * Cr * θ / ε := by positivity
  have l0 : 0 < l := by linarith
  have l1' : 1 ≤ l := by linarith
  have tl : 1 ≤ θ * l := by
    have : 1 / θ ≤ l := by linarith
    rwa [div_le_iff₀ hθ, mul_comm] at this
  by_contra hne
  push Not at hne
  have D0 : 0 ≤ y - w.xk := by linarith
  have θδ : 0 < θ - δ := pos_of_mul_pos_left (D0.trans_lt hne) l0.le
  have L3 : A * w.L ^ (-3 : ℤ) ≤ δ / 2 * l := by
    have a1 : w.L ^ (-3 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ L1 (by norm_num)
    have a2 : 2 * A / δ ≤ l := by linarith
    rw [div_le_iff₀ hδ] at a2
    calc _ ≤ A * 1 := by gcongr
      _ ≤ _ := by linarith
  have L4 : 0 ≤ A * w.L ^ (-3 : ℤ) := by positivity
  have k1 := Hb (θ * l) (by positivity)
  have k2 := (signed w.q y (θ * l)).1 hlong.self
  have k3 := Hr w.q (Hsp w.q.meas (hw.test w.k le_rfl)) y (w.r y) (isRank_Iic y) (θ * l) tl
  have k4 := k1.trans (k2.trans k3)
  have s1 : √(w.S.mu (w.r y)) ≤ √w.m * Real.exp (ε / 2 * l ^ 2) := by
    refine (Real.sqrt_le_sqrt m1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul m0.le, show ε * l ^ 2 = ε / 2 * l ^ 2 + ε / 2 * l ^ 2 by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have s0 : 0 < √w.m := Real.sqrt_pos.2 m0
  have e2 : Real.exp (-((θ - δ / 2) * l) ^ 2 / 2) ≤ Real.exp (-(y - w.xk + A * w.L ^ (-3 : ℤ)) ^ 2 / 2) := by
    refine Real.exp_le_exp.2 ?_
    have : (y - w.xk + A * w.L ^ (-3 : ℤ)) ^ 2 ≤ ((θ - δ / 2) * l) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have k5 : θ * l * Real.exp (-((θ - δ / 2) * l) ^ 2 / 2) * (cp * √w.m) ≤ Cr * (√w.m * Real.exp (ε / 2 * l ^ 2)) * Real.exp (-(θ * l) ^ 2 / 2 + Cr * (θ * l)) := by
    refine le_trans (by gcongr) (k4.trans ?_)
    refine (div_le_self (by positivity) tl).trans ?_
    gcongr
  -- comparison of the exponents
  have x3 : ε / 2 * l ^ 2 + (-(θ * l) ^ 2 / 2 + Cr * (θ * l)) + ε / 2 * l ^ 2 ≤ -((θ - δ / 2) * l) ^ 2 / 2 := by
    have a1 : 2 * Cr * θ ≤ ε * l := by
      have : 2 * Cr * θ / ε ≤ l := by linarith
      rw [div_le_iff₀ ε0] at this; linarith
    have a2 : Cr * (θ * l) ≤ ε / 2 * l ^ 2 := by nlinarith
    have a3 : δ ^ 2 ≤ δ * θ := by nlinarith
    have a4 : -((θ - δ / 2) * l) ^ 2 / 2 + (θ * l) ^ 2 / 2 = (δ * θ / 2 - δ ^ 2 / 8) * l ^ 2 := by ring
    have a5 : ε / 2 * l ^ 2 + ε / 2 * l ^ 2 + ε / 2 * l ^ 2 = (3 / 8 * (δ * θ)) * l ^ 2 := by rw [hε]; ring
    have a6 : (3 / 8 * (δ * θ)) * l ^ 2 ≤ (δ * θ / 2 - δ ^ 2 / 8) * l ^ 2 := by gcongr; linarith
    linarith
  have k6 : Cr < θ * l * cp * Real.exp (ε / 2 * l ^ 2) := by
    rw [div_le_iff₀ (by positivity)] at e1
    have a1 : Real.exp (ε / 2 * l ^ 2) * (cp * θ) < Real.exp (ε / 2 * l ^ 2) * (cp * θ) * l := by
      refine lt_mul_of_one_lt_right (by positivity) (by linarith)
    calc Cr ≤ _ := e1
      _ < _ := a1
      _ = _ := by ring
  set E := Real.exp (-((θ - δ / 2) * l) ^ 2 / 2) with hE
  have E0 : 0 < E := Real.exp_pos _
  have k7 : Real.exp (ε / 2 * l ^ 2) * Real.exp (-(θ * l) ^ 2 / 2 + Cr * (θ * l)) * Real.exp (ε / 2 * l ^ 2) ≤ E := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 x3
  set F := Real.exp (ε / 2 * l ^ 2) with hF
  set H := Real.exp (-(θ * l) ^ 2 / 2 + Cr * (θ * l)) with hH
  have F0 : 0 < F := Real.exp_pos _
  have H0 : 0 < H := Real.exp_pos _
  have c1 : θ * l * cp * √w.m * (F * H * F) ≤ θ * l * cp * √w.m * E := by gcongr
  have c2 : Cr * (√w.m * F * H) < θ * l * cp * F * (√w.m * F * H) := by gcongr
  linarith

end RankData
end SGF
