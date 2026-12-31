module
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Ranges.CubatureProd
import SinkhornGradientFlow.Independent.CubatureThreeFour
import SinkhornGradientFlow.Independent.CubatureFive
import SinkhornGradientFlow.Independent.NineAssembly
import SinkhornGradientFlow.Independent.TorusCubature
import SinkhornGradientFlow.Independent.InterpolationAssembly
import Mathlib.Algebra.Module.ZLattice.Basic

/-! # The choice of the cubature

(eq:gap) and the table of admissible ranges, l. 7332–7374 of the manuscript. -/

public section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

theorem LatticeCubature.unitCubature {d : ℕ} {M n₀ : ℝ} (hM : 0 < M) (h : LatticeCubature d M n₀ False) : UnitCubature (E d) (n₀ / M) := by
  obtain ⟨𝓛, h1, h2, h3⟩ := h
  exact unitCubature_of_dilation h2 hM h3 (LinearIsometryEquiv.refl ℝ _)

theorem UnitCubature.add {m n : ℕ} {r : ℝ} (h₁ : UnitCubature (E m) r) (h₂ : UnitCubature (E n) r) : UnitCubature (E (m + n)) r := by
  obtain ⟨𝓛, h1, h2, J, h3⟩ := h₁.prod h₂ le_rfl le_rfl
  have hf : Module.finrank ℝ (WithLp 2 (E m × E n)) = m + n := by
    rw [(WithLp.linearEquiv 2 ℝ (E m × E n)).finrank_eq, Module.finrank_prod]; simp
  have := unitCubature_of_dilation h2 one_pos h3 ((stdOrthonormalBasis ℝ (WithLp 2 (E m × E n))).reindex (finCongr hf)).repr
  rwa [div_one] at this

theorem unitCubature_four : UnitCubature (E 4) (7 / 8) := by
  have := cubature_three_four.2.unitCubature (by norm_num); norm_num at this; exact this

/-- **products**, l. 6896–6901: every `d ≥ 6` is a sum of threes and fours; with five, `11/12` suffices for `d ≥ 3` -/
theorem unitCubature_of_three_le {d : ℕ} (hd : 3 ≤ d) : UnitCubature (E d) (11 / 12) := by
  have h3 : UnitCubature (E 3) (11 / 12) := by have := cubature_three_four.1.unitCubature (by norm_num); norm_num at this; exact this
  have h4 : UnitCubature (E 4) (11 / 12) := unitCubature_four.mono (by norm_num)
  have h5 : UnitCubature (E 5) (11 / 12) := by have := cubature_five.unitCubature (by norm_num); norm_num at this; exact this
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.lt_or_ge d 6 with h | h
    · interval_cases d <;> assumption
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
      exact h3.add (ih n (by omega) (by omega))

theorem unitCubature_eight : UnitCubature (E 8) (7 / 8) := unitCubature_four.add unitCubature_four

theorem standardPeriods_full (d : ℕ) : DiscreteTopology (standardPeriods d) ∧ Submodule.span ℝ (standardPeriods d : Set (E d)) = ⊤ := by
  let b : Module.Basis (Fin d) ℝ (E d) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.isUnitSMul (w := fun _ => 2 * Real.pi) fun _ => (by positivity : (2 * Real.pi : ℝ) ≠ 0).isUnit
  have hb : range (fun i : Fin d => (2 * Real.pi) • EuclideanSpace.single i (1 : ℝ)) = range b := by
    congr 1; funext i; simp [b, Module.Basis.isUnitSMul_apply]
  constructor
  · rw [standardPeriods, hb]; infer_instance
  · refine top_unique ?_
    rw [← b.span_eq, ← hb]
    exact Submodule.span_mono Submodule.subset_span

theorem unitCubature_of_nine_le {d : ℕ} (hd : 9 ≤ d) : UnitCubature (E d) (3 / 4) := by
  obtain ⟨h1, h2⟩ := standardPeriods_full d
  obtain ⟨N, w, om, hc, c, C, hc0, hC0, hev⟩ := cubature_nine hd
  have := unitCubature_of_dilation h2 (M := 8) (n₀ := 6) (J := 1) (by norm_num)
    ⟨N, w, om, hc, c, C, hc0, hC0, hev.mono fun t ⟨w', P, hP, h⟩ => ⟨w', P, hP, fun i => ⟨(h i).1, False.elim, (h i).2.2⟩⟩⟩ (LinearIsometryEquiv.refl ℝ _)
  norm_num at this; exact this

/-- l. 7336: cubature with `M = 2k+2` and interpolants with `n₀ = k+3`, in large dimension -/
theorem unitCubature_large {k : ℕ} (hk : 1 ≤ k) : ∀ᶠ d : ℕ in atTop, UnitCubature (E d) (((k : ℝ) + 3) / (2 * k + 2)) := by
  obtain ⟨C, hC⟩ := torus_cubature k hk
  filter_upwards [hC, torus_interpolation k hk (max C 1) (by positivity)] with d ⟨N, w, om, hN, hc⟩ hI
  obtain ⟨h1, h2⟩ := standardPeriods_full d
  obtain ⟨C', J, hC', hev⟩ := hI N w (hN.trans (by gcongr; exact le_max_left _ _))
  refine unitCubature_of_dilation h2 (by positivity) (J := J) ⟨N, w, om, hc, 1, C', one_pos, hC', ?_⟩ (LinearIsometryEquiv.refl ℝ _)
  filter_upwards [hev] with t ⟨w', P, hP, h⟩
  refine ⟨w', P, hP, fun i => ⟨(h i).1, False.elim, (h i).2.2.1, fun v => ?_⟩⟩
  rw [(h i).2.2.2, real_inner_self_eq_norm_sq, neg_one_mul]

/-- **the first display of l. 7340**: `α² > r ⟺ (1-α²)/α < (1-r)/√r` -/
theorem lt_sq_iff_range {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) : r < β ^ 2 ↔ (1 - β ^ 2) / β < (1 - r) / √r := by
  have hs := Real.sqrt_pos.2 hr
  have e : √r ^ 2 = r := Real.sq_sqrt hr.le
  have key : (1 - r) / √r - (1 - β ^ 2) / β = (β - √r) * ((1 + √r * β) / (√r * β)) := by
    nth_rewrite 1 [← e]; field_simp; ring
  have hq : 0 < (1 + √r * β) / (√r * β) := by positivity
  rw [← sub_pos (b := (1 - β ^ 2) / β), key, mul_pos_iff_of_pos_right hq, sub_pos]
  exact (Real.sqrt_lt' hβ).symm

/-- **the table**, l. 7353–7362 -/
theorem range_table : (1 - 11 / 12) / √(11 / 12 : ℝ) = 1 / √132 ∧ (1 - 7 / 8) / √(7 / 8 : ℝ) = 1 / √56 ∧ (1 - 3 / 4) / √(3 / 4 : ℝ) = 1 / √12 := by
  have key : ∀ {r c n : ℝ}, 0 < r → 0 < c → n = r * c ^ 2 → 1 - r = c⁻¹ → (1 - r) / √r = 1 / √n := fun {r c n} hr hc hn h => by
    rw [hn, Real.sqrt_mul hr.le, Real.sqrt_sq hc.le, h]
    field_simp
  exact ⟨key (c := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num), key (c := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    key (c := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- **the last range**, l. 7363–7368: `(k+3)/(2k+2) → 1/2`, so `k` can be chosen as a function of `a < 1/√2` alone -/
theorem exists_gap {a : ℝ} (ha : a < 1 / √2) : ∃ k : ℕ, 1 ≤ k ∧ a < (1 - ((k : ℝ) + 3) / (2 * k + 2)) / √(((k : ℝ) + 3) / (2 * k + 2)) := by
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 3) / (2 * k + 2)) atTop (𝓝 (1 / 2)) := by
    have h2 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (1 / 2 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    rw [add_zero] at h2
    refine h2.congr fun k => ?_
    field_simp; ring
  have h3 : Tendsto (fun k : ℕ => (1 - ((k : ℝ) + 3) / (2 * k + 2)) / √(((k : ℝ) + 3) / (2 * k + 2))) atTop (𝓝 ((1 - 1 / 2) / √(1 / 2))) :=
    (tendsto_const_nhds.sub h1).div ((Real.continuous_sqrt.tendsto _).comp h1) (by positivity)
  have h4 : (1 - 1 / 2) / √(1 / 2 : ℝ) = 1 / √2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp; nlinarith
  rw [h4] at h3
  obtain ⟨k, hk, hk1⟩ := ((h3.eventually (Ioi_mem_nhds ha)).and (eventually_ge_atTop 1)).exists
  exact ⟨k, hk1, hk⟩

/-- **(eq:gap)**: for `α² > 1/2` there is `k` with `(k+3)/α² < 2k+2` -/
theorem exists_gap_sq {α : ℝ} (hα : 0 < α) (h : 1 / 2 < α ^ 2) : ∃ k : ℕ, 1 ≤ k ∧ ((k : ℝ) + 3) / α ^ 2 < 2 * k + 2 := by
  have h2 : (1 - 1 / 2) / √(1 / 2 : ℝ) = 1 / √2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp; nlinarith
  obtain ⟨k, hk1, hk⟩ := exists_gap (h2 ▸ (lt_sq_iff_range (by norm_num) hα).1 h)
  refine ⟨k, hk1, ?_⟩
  rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ (by positivity)]
  exact (lt_sq_iff_range (by positivity) hα).2 hk

/-- **the choice of the cubature**, l. 7340–7374: a function `D` of `a` alone such that in each of the admissible ranges at `a` there are a full lattice
and an interpolated cubature with `n₀/β² < M` for all `β` with `(1-β²)/β ≤ a` -/
theorem exists_admissible_cubature : ∃ D : ℝ → ℕ, ∀ (d : ℕ) (a : ℝ), (ExplicitRange d a ∨ (D a ≤ d ∧ a < 1 / √2)) →
    ∃ (𝓛 : Submodule ℤ (E d)) (_ : DiscreteTopology 𝓛) (_ : IsZLattice ℝ 𝓛) (M n₀ : ℝ) (J : ℕ), HasInterpolatedCubature 𝓛 M n₀ J False ∧
      ∀ β : ℝ, 0 < β → (1 - β ^ 2) / β ≤ a → n₀ / β ^ 2 < M := by
  classical
  have hD : ∀ a : ℝ, ∃ D : ℕ, a < 1 / √2 → ∃ k : ℕ, a < (1 - ((k : ℝ) + 3) / (2 * k + 2)) / √(((k : ℝ) + 3) / (2 * k + 2)) ∧
      ∀ d ≥ D, UnitCubature (E d) (((k : ℝ) + 3) / (2 * k + 2)) := fun a => by
    by_cases ha : a < 1 / √2
    · obtain ⟨k, hk1, hk⟩ := exists_gap ha
      obtain ⟨D, hD⟩ := eventually_atTop.1 (unitCubature_large hk1)
      exact ⟨D, fun _ => ⟨k, hk, hD⟩⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose D hD using hD
  refine ⟨D, fun d a h => ?_⟩
  have key : ∃ r, 0 < r ∧ a < (1 - r) / √r ∧ UnitCubature (E d) r := by
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact ⟨11 / 12, by norm_num, by rwa [range_table.1], unitCubature_of_three_le h1⟩
    · refine ⟨7 / 8, by norm_num, by rwa [range_table.2.1], ?_⟩
      rcases h1 with rfl | rfl
      · exact unitCubature_four
      · exact unitCubature_eight
    · exact ⟨3 / 4, by norm_num, by rwa [range_table.2.2], unitCubature_of_nine_le h1⟩
    · obtain ⟨k, hk, hk'⟩ := hD a h2
      exact ⟨_, by positivity, hk, hk' d h1⟩
  obtain ⟨r, hr, har, 𝓛, h1, h2, J, h3⟩ := key
  refine ⟨𝓛, h1, ⟨h2⟩, 1, r, J, h3, fun β hβ hβa => ?_⟩
  rw [div_lt_one (by positivity)]
  exact (lt_sq_iff_range hr hβ).2 (hβa.trans_lt har)

end SGF
