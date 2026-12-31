module

public import SinkhornGradientFlow.Slow.Decay
public import SinkhornGradientFlow.Slow.Sharp
public import SinkhornGradientFlow.Slow.Initial
public import SinkhornGradientFlow.Slow.MakeRun

/-! # Proposition C.11: the energy stays in the sublevel set and the bound for the speed (l. 17941–17974) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

/-- a continuous function that does not increase while it is in `(m, K]` does not cross this strip upwards -/
theorem barrier {E : ℝ → ℝ} {T m K : ℝ} (hmK : m < K) (cont : ContinuousOn E (Icc 0 T)) (E0 : E 0 ≤ m)
    (dec : ∀ b c, 0 ≤ b → b ≤ c → c ≤ T → (∀ u ∈ Ioo b c, m < E u ∧ E u ≤ K) → E c ≤ E b) : ∀ u ∈ Icc 0 T, E u ≤ K := by
  refine time_induction (A := fun u => E u ≤ K) (E0.trans hmK.le) (fun u hu h => ?_) fun u hu h => ?_
  · have lt : E u < K := by
      by_contra hn
      have hu' : u ∈ Icc 0 T := ⟨hu.1, hu.2.le⟩
      have hS : IsCompact (Icc 0 u ∩ E ⁻¹' Iic m) := by
        refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
        exact (cont.mono (Icc_subset_Icc_right hu.2.le)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have mem := hS.sSup_mem ⟨0, ⟨le_rfl, hu.1⟩, E0⟩
      set b := sSup (Icc 0 u ∩ E ⁻¹' Iic m) with hb
      have h1 := dec b u mem.1.1 mem.1.2 hu.2.le fun r hr => ⟨not_le.1 fun hr' => ?_, h r ⟨mem.1.1.trans hr.1.le, hr.2.le⟩⟩
      · have h2 : E b ≤ m := mem.2
        exact hn (lt_of_le_of_lt (h1.trans h2) hmK)
      · exact absurd (le_csSup hS.bddAbove ⟨⟨mem.1.1.trans hr.1.le, hr.2.le⟩, hr'⟩) (not_le.2 hr.1)
    have h1 : Tendsto E (𝓝[>] u) (𝓝 (E u)) := ((cont u ⟨hu.1, hu.2.le⟩).mono_left (nhdsWithin_le_of_mem (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu.2)] with r h1 h2 using ⟨hu.1.trans (le_of_lt h1), le_of_lt h2⟩)))
    exact (h1.eventually (gt_mem_nhds lt)).mono fun _ h => le_of_lt h
  · have h1 : Tendsto E (𝓝[<] u) (𝓝 (E u)) := ((cont u ⟨hu.1.le, hu.2⟩).mono_left (nhdsWithin_le_of_mem (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu.1)] with r h1 h2 using ⟨le_of_lt h2, (le_of_lt h1).trans hu.2⟩)))
    refine le_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu.1)] with r h1 h2 using h r ⟨le_of_lt h2, h1⟩

namespace Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

theorem Run.continuousOn_en {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T) (ht : t ∈ Ioo 0 D.t₁)
    (hV : ∀ u, ∃ R', ∀ᵐ w ∂Λ.P, ‖(R.st u).V w‖ ≤ R') : ContinuousOn (fun u => (R.st u).en) (Icc 0 T) := by
  have h1 := R.energy_ftc ht hV le_rfl R.time le_rfl
  have h2 := (ac_integral h1.1).continuousOn
  rw [uIcc_of_le R.time] at h2
  refine (((h2.add (continuousOn_const (c := Λ.energy (R.st 0).ε t (R.st 0).X))).const_smul (t ^ 48)⁻¹)).congr fun u hu => ?_
  have h3 := (R.energy_ftc ht hV le_rfl hu.1 hu.2).2
  show (R.st u).en = (t ^ 48)⁻¹ * ((∫ v in (0 : ℝ)..u, (∫ w, ⟪Λ.gradE (R.st v).ε t (R.st v).X w, (R.st v).V w⟫ ∂Λ.P)) + Λ.energy (R.st 0).ε t (R.st 0).X)
  rw [h3, sub_add_cancel, State.en]

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- **l. 17941–17974, (ng:eq:speed)**: the energy stays below `K₀ t^48`, and the bound for the speed -/
theorem speed : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ K₀ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ)
    (R : Run s cs Ccut t Λ T), (∀ u ∈ Icc 0 T, (R.st u).en ≤ K₀) ∧
      ∀ b c, 0 ≤ b → b ≤ c → c ≤ T → c ≤ b + 1 → ∫ u in b..c, (R.st u).v ^ 2 ≤ C := by
  obtain ⟨Cc, h0⟩ := initial_energy s hcs
  refine ⟨Cc, fun Ccut hC => ?_⟩
  obtain ⟨C₁, t₁, t10, h1⟩ := h0 Ccut hC
  obtain ⟨Qb, t₂, t20, h2⟩ := state_moments s hcs Ccut
  obtain ⟨C₃, t₃, t30, h3⟩ := slow_energy s hcs Ccut (|Qb| + 3)
  obtain ⟨C₄, t₄, t40, h4⟩ := energy_decay s hcs Ccut
  obtain ⟨t₅, t50, h5⟩ := velocity_bounded s hcs Ccut
  obtain ⟨t₆, t60, t61, h6⟩ := state_ball (s := s) hcs.1 Ccut
  obtain ⟨c₇, C₇, t₇, c70, t70, h7⟩ := rough s hcs Ccut 0
  obtain ⟨t₈, t80, h8⟩ := (Pl.self (Ccut := Ccut) C₁).small_nat (n := 4) (by norm_num) one_pos
  obtain ⟨t₉, t90, h9⟩ := (Pl.self (Ccut := Ccut) C₃).small_nat (n := 1) (by norm_num) one_pos
  obtain ⟨t₀, t00, h10⟩ := (Pl.self (Ccut := Ccut) C₄).small_nat (n := 2) (by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨|Qb| + 3, 4 * |Qb| + 7, min (min (min t₁ t₂) (min t₃ t₄)) (min (min t₅ t₆) (min t₇ (min t₈ (min t₉ t₀)))), by positivity, fun t ht ht₁ Λ T R => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨tp, ⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, g7, g8, g9, g10⟩ := ht
  have hL : 0 ≤ EndText.cutL Ccut t := by linarith [(h6 t ⟨tp, g6⟩ Λ (R.st 0)).1]
  have h1 := h1 t ⟨tp, g1⟩ ht₁ Λ (R.st 0) R.start
  have h2 := fun u => (h2 t ⟨tp, g2⟩ ht₁ Λ (R.st u)).2.trans (le_abs_self Qb)
  have h3 := h3 t ⟨tp, g3⟩ ht₁ Λ
  have h4 := h4 t ⟨tp, g4⟩ ht₁ Λ T R
  have h7 := fun u => (h7 t ⟨tp, g7⟩ ht₁ Λ (R.st u)).1
  have k8 := (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg tp.le 4)).trans (h8 t ⟨tp, g8⟩ hL)
  have k9 := (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg tp.le 1)).trans (h9 t ⟨tp, g9⟩ hL)
  have k10 := (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg tp.le 2)).trans (h10 t ⟨tp, g10⟩ hL)
  rw [pow_one] at k9
  have low : ∀ u, -|Qb| ≤ (R.st u).en := fun u => by
    have a1 : 0 ≤ t ^ 48 * ((R.st u).en - (R.st u).Q) := (mul_nonneg c70.le (add_nonneg (mul_nonneg (pow_nonneg tp.le _) (sq_nonneg _)) (sq_nonneg _))).trans (h7 u)
    have a2 := nonneg_of_mul_nonneg_right a1 (pow_pos tp 48)
    linarith [neg_abs_le (R.st u).Q, h2 u]
  have ii : ∀ b c, IntervalIntegrable (fun u => -(1 / 2) * (R.st u).v ^ 2 + cP Ccut t C₄ * t ^ 2) volume b c := fun b c =>
    ((R.integrable_v_sq b c).const_mul _).add intervalIntegrable_const
  have up := barrier (E := fun u => (R.st u).en) (T := T) (m := |Qb| + 2) (K := |Qb| + 3) (by linarith) (R.continuousOn_en ⟨tp, ht₁⟩ fun u => h5 t ⟨tp, g5⟩ ht₁ Λ (R.st u))
    (by linarith [h1.2.2, h2 0]) fun b c hb hbc hc hu => by
      refine sub_nonpos.1 ((h4.2 b c hb hbc hc).trans ?_)
      refine (intervalIntegral.integral_mono_on_of_le_Ioo hbc (ii b c) (g := fun _ => 0) intervalIntegrable_const fun u hu' => ?_).trans (by simp)
      have a1 : 1 < (R.st u).v := by
        by_contra hv
        have := h3 (R.st u) (hu u hu').2 (not_lt.1 hv)
        linarith [(hu u hu').1, le_abs_self (R.st u).Q, h2 u]
      nlinarith
  refine ⟨up, fun b c hb hbc hc hbc1 => ?_⟩
  have a1 := h4.2 b c hb hbc hc
  rw [intervalIntegral.integral_add ((R.integrable_v_sq b c).const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at a1
  have a2 := up b ⟨hb, hbc.trans hc⟩
  have a3 := low c
  have a4 : (c - b) * (cP Ccut t C₄ * t ^ 2) ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left k10 (sub_nonneg.2 hbc)
    linarith

  linarith

end Data

end SGF.SlowText
