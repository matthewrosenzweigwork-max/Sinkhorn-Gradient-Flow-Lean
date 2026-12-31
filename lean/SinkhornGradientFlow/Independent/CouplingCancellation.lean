module
public import SinkhornGradientFlow.Independent.CancellationChain

/-! # Lemma 8.1 (`sh:cancel`, manuscript line 9847): cancelling common mass in two couplings -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace Cancellation

variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

/-- The coupling of `μ` and `ν` given by the return chain. -/
lemma exists_coupling_of_chain (κ lam : Kernel V V) [IsMarkovKernel κ] [IsMarkovKernel lam]
    (μ ν α β : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure α]
    [IsFiniteMeasure β] {r s : V → ℝ≥0∞} (hr : Measurable r) (hs : Measurable s)
    (hrs : ∀ y, r y + s y = 1) (hκ : κ ∘ₘ (μ + α) = ν + β) (hrν : (ν + β).withDensity r = ν)
    (hsβ : (ν + β).withDensity s = β) (hlam : lam ∘ₘ β = α) {ρ cp cm : ℝ≥0}
    (hρ0 : ρ ≠ 0) (hρ1 : ρ < 1) (hcp : cp ≠ 0) (hcm : cm ≠ 0)
    (hθ : α ≤ ((ρ ^ 2 : ℝ≥0) : ℝ≥0∞) • (μ + α))
    (hCp : ∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ^ 2 ∂(κ x) ∂(μ + α) ≤ (cp : ℝ≥0∞) ^ 2)
    (hCm : ∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ^ 2 ∂(lam x) ∂β ≤ (cm : ℝ≥0∞) ^ 2) :
    ∃ Q, IsCoupling Q μ ν ∧
      ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂Q ≤ (((cp + cm) / (1 - ρ) : ℝ≥0) : ℝ≥0∞) ^ 2 := by
  set θ : ℝ≥0∞ := ((ρ ^ 2 : ℝ≥0) : ℝ≥0∞) with hθdef
  have hθ1 : θ < 1 := by
    rw [hθdef, ENNReal.coe_lt_one_iff]
    exact pow_lt_one₀ zero_le hρ1 two_ne_zero
  set W : ℝ≥0 := (cp + cm) / (1 - ρ) with hWdef
  set wp : ℕ → ℝ≥0 := fun j => ρ ^ j * cp with hwp
  set wm : ℕ → ℝ≥0 := fun j => ρ ^ j * cm with hwm
  have hwp0 : ∀ j, wp j ≠ 0 := fun j => mul_ne_zero (pow_ne_zero _ hρ0) hcp
  have hwm0 : ∀ j, wm j ≠ 0 := fun j => mul_ne_zero (pow_ne_zero _ hρ0) hcm
  set S : ℕ → ℝ≥0 := fun j => ∑ i ∈ Finset.range j, (wp i + wm i) with hS
  have hSW : ∀ j, S j ≤ W := by
    intro j
    have h1 : S j = (cp + cm) * ∑ i ∈ Finset.range j, ρ ^ i := by
      rw [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [hwp, hwm]; ring
    rw [h1, hWdef, div_eq_mul_inv]
    gcongr
    have h2 := geom_sum_mul_of_le_one hρ1.le j
    rw [← one_div, le_div_iff₀ (tsub_pos_of_lt hρ1), h2]
    exact tsub_le_self
  -- the chain
  obtain ⟨st, hst⟩ : ∃ st, st = chain κ lam s wp wm μ := ⟨_, rfl⟩
  have hst0 : st 0 = μ.map fun x => (x, x, 0) := by rw [hst]; rfl
  have hstfin : ∀ j, SFinite (st j) := fun j => by rw [hst]; infer_instance
  obtain ⟨mid, hmid⟩ : ∃ mid : ℕ → Measure (V × V × ℝ≥0∞), mid = fun j => move κ (wp j) (st j) :=
    ⟨_, rfl⟩
  have hmid' : ∀ j, mid j = move κ (wp j) (st j) := fun j => by rw [hmid]
  have hmfin : ∀ j, SFinite (mid j) := fun j => by rw [hmid']; infer_instance
  obtain ⟨stop, hstop⟩ : ∃ stop : ℕ → Measure (V × V × ℝ≥0∞),
      stop = fun j => (mid j).withDensity fun p => r p.2.1 := ⟨_, rfl⟩
  have hstop' : ∀ j, stop j = (mid j).withDensity fun p => r p.2.1 := fun j => by rw [hstop]
  obtain ⟨cont, hcont⟩ : ∃ cont : ℕ → Measure (V × V × ℝ≥0∞),
      cont = fun j => (mid j).withDensity fun p => s p.2.1 := ⟨_, rfl⟩
  have hcont' : ∀ j, cont j = (mid j).withDensity fun p => s p.2.1 := fun j => by rw [hcont]
  have hcfin : ∀ j, SFinite (cont j) := fun j => by rw [hcont']; infer_instance
  have hsfin' : ∀ j, SFinite (stop j) := fun j => by rw [hstop']; infer_instance
  have hstsucc : ∀ j, st (j + 1) = move lam (wm j) (cont j) := fun j => by
    rw [hcont', hmid', hst]; rfl
  have hr1 : ∀ y, r y ≤ 1 := fun y => (hrs y) ▸ le_self_add
  have hs1 : ∀ y, s y ≤ 1 := fun y => (hrs y) ▸ le_add_self
  -- position laws
  set m : ℕ → Measure V := fun j => pos (st j) with hm
  have hm0 : m 0 = μ := by
    rw [hm]; dsimp only
    rw [hst0, pos, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hcontpos : ∀ j, pos (cont j) = (κ ∘ₘ m j).withDensity s := fun j => by
    have := hstfin j
    rw [hcont', hmid', pos_withDensity _ hs, pos_move]
  have hstoppos : ∀ j, pos (stop j) = (κ ∘ₘ m j).withDensity r := fun j => by
    have := hstfin j
    rw [hstop', hmid', pos_withDensity _ hr, pos_move]
  have hmsucc : ∀ j, m (j + 1) = lam ∘ₘ (κ ∘ₘ m j).withDensity s := fun j => by
    have := hcfin j
    rw [← hcontpos j, ← pos_move lam (wm j), ← hstsucc]
  -- the linear map of one round
  let P : Measure V → Measure V := fun a => lam ∘ₘ (κ ∘ₘ a).withDensity s
  have hPadd : ∀ a b, P (a + b) = P a + P b := fun a b => by
    simp only [P, Measure.comp_add, withDensity_add_measure]
  have hPmono : ∀ a b, a ≤ b → P a ≤ P b := fun a b hab => by
    have h1 : κ ∘ₘ a ≤ κ ∘ₘ b := Measure.le_intro fun B hB _ => by
      rw [Measure.bind_apply hB κ.aemeasurable, Measure.bind_apply hB κ.aemeasurable]
      exact lintegral_mono' hab le_rfl
    have h2 : (κ ∘ₘ a).withDensity s ≤ (κ ∘ₘ b).withDensity s := Measure.le_intro fun B hB _ => by
      rw [withDensity_apply _ hB, withDensity_apply _ hB]
      exact lintegral_mono' (Measure.restrict_mono subset_rfl h1) le_rfl
    refine Measure.le_intro fun B hB _ => ?_
    simp only [P, Measure.bind_apply hB lam.aemeasurable]
    exact lintegral_mono' h2 le_rfl
  have hPsmul : ∀ (c : ℝ≥0∞) a, P (c • a) = c • P a := fun c a => by
    simp only [P, Measure.comp_smul, withDensity_smul_measure]
  have hPμα : P (μ + α) = α := by simp only [P, hκ, hsβ, hlam]
  have hPα : P α ≤ θ • α := by
    refine le_trans (hPmono _ _ hθ) ?_
    rw [hPsmul, hPμα]
  have hPit : ∀ j, P (m j) = m (j + 1) := fun j => (hmsucc j).symm
  -- `P^{n}(μ+α)`
  let R : ℕ → Measure V := fun n => Nat.rec (μ + α) (fun _ q => P q) n
  have hRsucc : ∀ n, R (n + 1) = P (R n) := fun _ => rfl
  have hR1 : R 1 = α := hPμα
  have hRθ : ∀ n, R (n + 1) ≤ θ • R n := by
    intro n
    induction n with
    | zero => show R 1 ≤ θ • (μ + α); rw [hR1]; exact hθ
    | succ n ih =>
      rw [hRsucc (n + 1)]
      refine le_trans (hPmono _ _ ih) ?_
      rw [hPsmul]
  have hRpow : ∀ n, R n ≤ θ ^ n • (μ + α) := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_smul]; exact le_rfl
    | succ n ih =>
      refine (hRθ n).trans (Measure.le_iff.2 fun B hB => ?_)
      have := Measure.le_iff.1 ih B hB
      simp only [smul_apply, smul_eq_mul] at this ⊢
      rw [pow_succ', mul_assoc]
      gcongr
  have hmR : ∀ j, m j ≤ R j := by
    intro j
    induction j with
    | zero => rw [hm0]; exact Measure.le_add_right le_rfl
    | succ j ih => rw [← hPit j]; exact hPmono _ _ ih
  have hmθ : ∀ j, m j ≤ θ ^ j • (μ + α) := fun j => (hmR j).trans (hRpow j)
  have hstep : ∀ n, m n + R (n + 1) = R n := by
    intro n
    induction n with
    | zero => show m 0 + R 1 = μ + α; rw [hm0, hR1]
    | succ k ih => rw [← hPit k, hRsucc (k + 1), ← hPadd, ih, ← hRsucc]
  have hsum : ∀ n, ∑ j ∈ Finset.range n, m j + R (n + 1 - 1) = μ + α := by
    intro n
    induction n with
    | zero => rw [Finset.sum_range_zero, zero_add]; rfl
    | succ n ih =>
      rw [Nat.add_sub_cancel] at ih ⊢
      rw [Finset.sum_range_succ, add_assoc, hstep, ih]
  simp only [Nat.add_sub_cancel] at hsum
  -- the remainder vanishes
  have hvanish : ∀ c : ℝ≥0∞, c ≠ ∞ → Tendsto (fun n => θ ^ n * c) atTop (𝓝 0) := fun c hc => by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ1)
      (b := c) (Or.inr hc)
    rwa [zero_mul] at this
  have hfull : ∀ (f : ℕ → ℝ≥0∞) (rem : ℕ → ℝ≥0∞) (a c : ℝ≥0∞), c ≠ ∞ →
      (∀ n, ∑ j ∈ Finset.range n, f j + rem n = a) → (∀ n, rem n ≤ θ ^ n * c) → ∑' j, f j = a := by
    intro f rem a c hc h h'
    refine le_antisymm (ENNReal.tsum_le_of_sum_range_le fun n => h n ▸ le_self_add) ?_
    have ht : Tendsto (fun n => ∑' j, f j + θ ^ n * c) atTop (𝓝 (∑' j, f j + 0)) :=
      tendsto_const_nhds.add (hvanish c hc)
    rw [add_zero] at ht
    exact ge_of_tendsto' ht fun n => h n ▸ add_le_add (sum_le_tsum _) (h' n)
  have hmsum : Measure.sum m = μ + α := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.sum_apply _ hB]
    refine hfull (fun j => m j B) (fun n => R n B) _ ((μ + α) univ) (measure_ne_top _ _)
      (fun n => ?_) (fun n => ?_)
    · rw [← hsum n, add_apply, sum_apply]
    · have := Measure.le_iff.1 (hRpow n) B hB
      rw [smul_apply, smul_eq_mul] at this
      exact this.trans (by gcongr; exact subset_univ _)
  -- the coupling
  let Q : Measure (V × V) := Measure.sum fun j => (stop j).map fun p => (p.1, p.2.1)
  have hQsnd : Q.snd = ν := by
    have h1 : Q.snd = Measure.sum fun j => (κ ∘ₘ m j).withDensity r := by
      refine Measure.ext fun B hB => ?_
      rw [Measure.snd_apply hB, Measure.sum_apply _ (measurable_snd hB), Measure.sum_apply _ hB]
      refine tsum_congr fun j => ?_
      rw [← hstoppos j, pos, Measure.map_apply (by fun_prop) (measurable_snd hB),
        Measure.map_apply (by fun_prop) hB]
      rfl
    have h2 : Measure.sum (fun j => κ ∘ₘ m j) = κ ∘ₘ Measure.sum m := by
      refine Measure.ext fun B hB => ?_
      rw [Measure.sum_apply _ hB, Measure.bind_apply hB κ.aemeasurable, lintegral_sum_measure]
      exact tsum_congr fun j => Measure.bind_apply hB κ.aemeasurable
    rw [h1, ← withDensity_sum, h2, hmsum, hκ, hrν]
  -- starting points
  have hstartstep : ∀ j, (start (stop j)) + start (st (j + 1)) = start (st j) := by
    intro j
    have := hstfin j
    have := hcfin j
    have := hmfin j
    have h1 : start (st (j + 1)) = start (cont j) := by rw [hstsucc, start_move]
    have h2 : start (st j) = start (mid j) := by rw [hmid', start_move]
    rw [h1, h2, start, start, start, ← Measure.map_add _ _ (by fun_prop), hstop', hcont',
      withDensity_add_one_sub _ (r := fun p : V × V × ℝ≥0∞ => r p.2.1)
        (s := fun p : V × V × ℝ≥0∞ => s p.2.1)
        (by fun_prop) fun p => hrs _]
  have hstartsum : ∀ n, ∑ j ∈ Finset.range n, start (stop j) + start (st n) = μ := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, zero_add, start, hst0,
        Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.map_id
    | succ n ih => rw [Finset.sum_range_succ, add_assoc, hstartstep, ih]
  have hQfst : Q.fst = μ := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.fst_apply hB, Measure.sum_apply _ (measurable_fst hB)]
    have h1 : ∀ j, (stop j).map (fun p => (p.1, p.2.1)) (Prod.fst ⁻¹' B) = start (stop j) B := by
      intro j
      rw [start, Measure.map_apply (by fun_prop) (measurable_fst hB),
        Measure.map_apply (by fun_prop) hB]
      rfl
    simp_rw [h1]
    refine hfull (fun j => start (stop j) B) (fun n => start (st n) B) _ ((μ + α) univ)
      (measure_ne_top _ _) (fun n => ?_) (fun n => ?_)
    · rw [← congrArg (fun a : Measure V => a B) (hstartsum n), add_apply,
        sum_apply]
    · have h2 : start (st n) B ≤ m n univ := by
        refine (measure_mono (subset_univ B)).trans_eq ?_
        rw [hm]; dsimp only
        rw [start, pos, Measure.map_apply (by fun_prop) .univ,
          Measure.map_apply (by fun_prop) .univ, preimage_univ, preimage_univ]
      have := Measure.le_iff.1 (hmθ n) univ .univ
      rw [smul_apply, smul_eq_mul] at this
      exact h2.trans this
  -- the action
  have hmovele : ∀ (k : Kernel V V) (w : ℝ≥0) (a b : Measure V) (c : ℝ≥0∞), w ≠ 0 →
      a ≤ c • b → moveCost k w a ≤ c * (∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ^ 2 ∂(k x) ∂b) / w := by
    intro k w a b c hw hab
    refine (lintegral_mono' hab le_rfl).trans_eq ?_
    rw [lintegral_smul_measure, smul_eq_mul, mul_div_assoc]
    congr 1
    simp_rw [div_eq_mul_inv]
    have hwi : (w : ℝ≥0∞)⁻¹ ≠ ∞ := by simpa using hw
    simp_rw [lintegral_mul_const' _ _ hwi]
  have hcost : ∀ (j : ℕ) (c : ℝ≥0), c ≠ 0 →
      θ ^ j * (c : ℝ≥0∞) ^ 2 / ((ρ ^ j * c : ℝ≥0) : ℝ≥0∞) = ((ρ ^ j * c : ℝ≥0) : ℝ≥0∞) := by
    intro j c hc
    rw [hθdef, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_mul,
      ← ENNReal.coe_div (mul_ne_zero (pow_ne_zero _ hρ0) hc), ENNReal.coe_inj]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ hρ0) hc)]
    ring
  set e : ℕ → ℝ≥0∞ := fun j => ((wp j + wm j : ℝ≥0) : ℝ≥0∞) with he
  have hpot : ∀ j, pot (stop j) + pot (st (j + 1)) ≤ pot (st j) + e j := by
    intro j
    have := hstfin j
    have := hcfin j
    have := hmfin j
    have h1 : pot (stop j) + pot (cont j) = pot (mid j) := by
      rw [pot, pot, pot, ← lintegral_add_measure, hstop', hcont',
        withDensity_add_one_sub _ (r := fun p : V × V × ℝ≥0∞ => r p.2.1)
        (s := fun p : V × V × ℝ≥0∞ => s p.2.1)
          (by fun_prop) fun p => hrs _]
    have hA : moveCost κ (wp j) (m j) ≤ (wp j : ℝ≥0∞) := by
      refine (hmovele κ (wp j) _ _ _ (hwp0 j) (hmθ j)).trans ?_
      refine le_trans ?_ (hcost j cp hcp).le
      exact ENNReal.div_le_div_right (by gcongr) _
    have hn : pos (cont j) ≤ θ ^ j • β := by
      rw [hcontpos]
      have h2 : κ ∘ₘ m j ≤ θ ^ j • (ν + β) := by
        rw [← hκ, ← Measure.comp_smul]
        refine Measure.le_iff.2 fun B hB => ?_
        rw [Measure.bind_apply hB κ.aemeasurable, Measure.bind_apply hB κ.aemeasurable]
        exact lintegral_mono' (hmθ j) le_rfl
      refine Measure.le_iff.2 fun B hB => ?_
      rw [smul_apply, smul_eq_mul, withDensity_apply _ hB]
      conv_rhs => rw [← hsβ, withDensity_apply _ hB]
      rw [← smul_eq_mul, ← lintegral_smul_measure, ← Measure.restrict_smul]
      exact lintegral_mono' (Measure.restrict_mono subset_rfl h2) le_rfl
    have hB' : moveCost lam (wm j) (pos (cont j)) ≤ (wm j : ℝ≥0∞) := by
      refine (hmovele lam (wm j) _ _ _ (hwm0 j) hn).trans ?_
      refine le_trans ?_ (hcost j cm hcm).le
      exact ENNReal.div_le_div_right (by gcongr) _
    have h3 : pot (mid j) = pot (st j) + moveCost κ (wp j) (m j) := by
      rw [hmid', pot_move]
    rw [hstsucc, pot_move lam (wm j) (cont j), ← add_assoc, h1, h3, he]
    dsimp only
    rw [ENNReal.coe_add, add_assoc]
    gcongr
  have hpotsum : ∀ n, ∑ j ∈ Finset.range n, pot (stop j) + pot (st n)
      ≤ ∑ j ∈ Finset.range n, e j := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, Finset.sum_range_zero, zero_add, pot, hst0,
        lintegral_map (by fun_prop) (by fun_prop), lintegral_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      refine (add_le_add le_rfl (hpot n)).trans ?_
      rw [← add_assoc]
      exact add_le_add ih le_rfl
  have hesum : ∀ n, ∑ j ∈ Finset.range n, e j ≤ (W : ℝ≥0∞) := by
    intro n
    rw [he, ← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe]
    exact hSW n
  have hinv : ∀ j, Inv (S j) (st j) := by
    intro j
    induction j with
    | zero =>
      rw [Inv, hst0]
      have hmeas : MeasurableSet {p : V × V × ℝ≥0∞ | ‖p.1 - p.2.1‖ₑ ^ 2 ≤ (S 0 : ℝ≥0∞) * p.2.2} := by
        have : Measurable fun p : V × V × ℝ≥0∞ => p.1 - p.2.1 := by fun_prop
        exact measurableSet_le (this.eNorm.pow_const 2) (by fun_prop)
      rw [ae_map_iff (by fun_prop) hmeas]
      exact ae_of_all _ fun x => by simp
    | succ j ih =>
      have := hstfin j
      have := hcfin j
      have h1 : Inv (S j + wp j) (mid j) := by rw [hmid']; exact inv_move κ (hwp0 j) ih
      have h2 : Inv (S j + wp j) (cont j) := by
        rw [hcont']; exact (withDensity_absolutelyContinuous _ _).ae_le h1
      have h3 := inv_move lam (hwm0 j) h2
      have h4 : S (j + 1) = S j + wp j + wm j := by
        simp only [hS, Finset.sum_range_succ, add_assoc]
      rw [h4, hstsucc]
      exact h3
  have hstopcost : ∀ j, ∫⁻ p, ‖p.1 - p.2.1‖ₑ ^ 2 ∂(stop j) ≤ (W : ℝ≥0∞) * pot (stop j) := by
    intro j
    have := hstfin j
    have h1 : Inv (S j + wp j) (stop j) := by
      rw [hstop', hmid']
      exact (withDensity_absolutelyContinuous _ _).ae_le (inv_move κ (hwp0 j) (hinv j))
    have h2 : S j + wp j ≤ W := by
      refine le_trans ?_ (hSW (j + 1))
      simp only [hS, Finset.sum_range_succ, ← add_assoc]
      exact le_self_add
    rw [pot, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono_ae (h1.mono fun p hp => hp.trans ?_)
    gcongr
  refine ⟨Q, ⟨hQfst, hQsnd⟩, ?_⟩
  have hmeas : Measurable fun z : V × V => ‖z.1 - z.2‖ₑ ^ 2 := by
    have : Measurable fun z : V × V => z.1 - z.2 := by fun_prop
    exact this.eNorm.pow_const 2
  rw [lintegral_sum_measure, sq]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have h1 : ∀ j, ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂((stop j).map fun p => (p.1, p.2.1))
      ≤ (W : ℝ≥0∞) * pot (stop j) := fun j => by
    rw [lintegral_map hmeas (by fun_prop)]
    exact hstopcost j
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  exact (le_self_add.trans (hpotsum n)).trans (hesum n)

end Cancellation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem coupling_cancellation {μ ν : PTwo V} {α β : Measure V}
    (hmass : α univ = β univ) {K : ℝ≥0} (hK : 0 < K) (hα : α ≤ K • μ.meas)
    {Γp Γm : Measure (V × V)} (hp : IsCoupling Γp (μ.meas + α) (ν.meas + β)) (hm : IsCoupling Γm α β) :
    edist μ ν ≤ ((∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂Γp) ^ (1 / 2 : ℝ) + (∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂Γm) ^ (1 / 2 : ℝ)) /
      ENNReal.ofReal (1 - √(K / (1 + K))) := by
  set Cp := ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂Γp with hCpdef
  set Cm := ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂Γm with hCmdef
  -- the ratio
  set ρ : ℝ≥0 := NNReal.sqrt (K / (1 + K)) with hρdef
  have h1K : (1 + K : ℝ≥0) ≠ 0 := by positivity
  have hρ0 : ρ ≠ 0 := by
    rw [hρdef]
    simp only [ne_eq, NNReal.sqrt_eq_zero, div_eq_zero_iff, not_or]
    exact ⟨hK.ne', h1K⟩
  have hρ1 : ρ < 1 := by
    conv_rhs => rw [← NNReal.sqrt_one]
    rw [hρdef, NNReal.sqrt_lt_sqrt,
      div_lt_one (pos_iff_ne_zero.2 h1K)]
    exact lt_one_add K
  have hρ2 : ρ ^ 2 = K / (1 + K) := NNReal.sq_sqrt _
  have hD : ENNReal.ofReal (1 - √(K / (1 + K) : ℝ)) = ((1 - ρ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hρ1.le, hρdef, Real.coe_sqrt]
    push_cast
    rfl
  have hD0 : (1 - ρ : ℝ≥0) ≠ 0 := (tsub_pos_of_lt hρ1).ne'
  have hDtop : ((1 - ρ : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hD0' : ((1 - ρ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa only [ne_eq, ENNReal.coe_eq_zero] using hD0
  rw [hD]
  rcases eq_or_ne Cp ⊤ with hCp | hCp
  · rw [hCp, ENNReal.top_rpow_of_pos (by norm_num), top_add, ENNReal.top_div_of_ne_top hDtop]
    exact le_top
  rcases eq_or_ne Cm ⊤ with hCm | hCm
  · rw [hCm, ENNReal.top_rpow_of_pos (by norm_num), add_top, ENNReal.top_div_of_ne_top hDtop]
    exact le_top
  -- finiteness of all the measures
  have hαfin : IsFiniteMeasure α := by
    have : IsFiniteMeasure (K • μ.meas) := inferInstance
    exact isFiniteMeasure_of_le _ hα
  have hβfin : IsFiniteMeasure β := ⟨by rw [← hmass]; exact measure_lt_top _ _⟩
  have hΓpfin : IsFiniteMeasure Γp := hp.isFiniteMeasure
  have hΓmfin : IsFiniteMeasure Γm := hm.isFiniteMeasure
  have hΓm'fin : IsFiniteMeasure (Γm.map Prod.swap) := inferInstance
  -- the two conditional kernels
  set κ := Γp.condKernel with hκdef
  set lam := (Γm.map Prod.swap).condKernel with hlamdef
  have hfstp : Γp.fst = μ.meas + α := hp.fst_eq
  have hfstm : (Γm.map Prod.swap).fst = β := by rw [Measure.fst_map_swap, hm.snd_eq]
  have hsndm : (Γm.map Prod.swap).snd = α := by rw [Measure.snd_map_swap, hm.fst_eq]
  have hdp : (μ.meas + α) ⊗ₘ κ = Γp := by rw [← hfstp]; exact Γp.disintegrate _
  have hdm : β ⊗ₘ lam = Γm.map Prod.swap := by rw [← hfstm]; exact (Γm.map Prod.swap).disintegrate _
  have hκ : κ ∘ₘ (μ.meas + α) = ν.meas + β := by
    rw [← Measure.snd_compProd, hdp, hp.snd_eq]
  have hlam : lam ∘ₘ β = α := by
    rw [← Measure.snd_compProd, hdm, hsndm]
  -- the densities
  set r : V → ℝ≥0∞ := fun y => min (ν.meas.rnDeriv (ν.meas + β) y) 1 with hrdef
  set s : V → ℝ≥0∞ := fun y => 1 - r y with hsdef
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).min measurable_const
  have hs : Measurable s := measurable_const.sub hr
  have hrs : ∀ y, r y + s y = 1 := fun y => add_tsub_cancel_of_le (min_le_right _ _)
  have hrν : (ν.meas + β).withDensity r = ν.meas := by
    have hac : ν.meas ≪ ν.meas + β := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
    have h1 : r =ᵐ[ν.meas + β] ν.meas.rnDeriv (ν.meas + β) := by
      filter_upwards [Measure.rnDeriv_le_one_of_le (μ := ν.meas) (ν := ν.meas + β)
        (Measure.le_add_right le_rfl)] with y hy
      exact min_eq_left hy
    rw [withDensity_congr_ae h1, Measure.withDensity_rnDeriv_eq _ _ hac]
  have hsβ : (ν.meas + β).withDensity s = β := by
    have h := Cancellation.withDensity_add_one_sub (ν.meas + β) hr hrs
    rw [hrν] at h
    exact (Measure.add_right_inj _ _ _).1 h
  have hθ : α ≤ ((ρ ^ 2 : ℝ≥0) : ℝ≥0∞) • (μ.meas + α) := by
    refine Measure.le_iff.2 fun B hB => ?_
    have h1 := Measure.le_iff.1 hα B hB
    rw [Measure.coe_nnreal_smul_apply] at h1
    rw [smul_apply, smul_eq_mul, add_apply, hρ2]
    have ha : α B ≠ ⊤ := measure_ne_top _ _
    have hb : μ.meas B ≠ ⊤ := measure_ne_top _ _
    lift α B to ℝ≥0 using ha with a
    lift μ.meas B to ℝ≥0 using hb with b
    rw [← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_le_coe, div_mul_eq_mul_div,
      le_div_iff₀ (pos_iff_ne_zero.2 h1K)]
    have h2 : a ≤ K * b := by exact_mod_cast h1
    calc a * (1 + K) = a + K * a := by ring
      _ ≤ K * b + K * a := add_le_add h2 le_rfl
      _ = K * (b + a) := by ring
  -- the costs
  have hcost : Measurable fun z : V × V => ‖z.1 - z.2‖ₑ ^ 2 := by
    have : Measurable fun z : V × V => z.1 - z.2 := by fun_prop
    exact this.eNorm.pow_const 2
  have hIp : ∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ^ 2 ∂(κ x) ∂(μ.meas + α) = Cp := by
    rw [hCpdef, ← hdp, Measure.lintegral_compProd hcost]
  have hIm : ∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ^ 2 ∂(lam x) ∂β = Cm := by
    rw [hCmdef, ← Measure.lintegral_compProd (f := fun z : V × V => ‖z.1 - z.2‖ₑ ^ 2) hcost,
      hdm, lintegral_map hcost measurable_swap]
    exact lintegral_congr fun z => by
      rw [Prod.fst_swap, Prod.snd_swap, eNorm_sub_rev]
  -- the bound with slack `δ`
  have hsq : ∀ C : ℝ≥0∞, C ≠ ⊤ → ∀ δ : ℝ≥0,
      C ≤ (((NNReal.sqrt C.toNNReal + δ : ℝ≥0)) : ℝ≥0∞) ^ 2 := by
    intro C hC δ
    conv_lhs => rw [← ENNReal.coe_toNNReal hC]
    rw [← ENNReal.coe_pow, ENNReal.coe_le_coe]
    calc C.toNNReal = NNReal.sqrt C.toNNReal ^ 2 := (NNReal.sq_sqrt _).symm
      _ ≤ (NNReal.sqrt C.toNNReal + δ) ^ 2 := pow_le_pow_left₀ zero_le le_self_add 2
  have hhalf : ∀ C : ℝ≥0∞, C ≠ ⊤ → C ^ (1 / 2 : ℝ) = (NNReal.sqrt C.toNNReal : ℝ≥0∞) := by
    intro C hC
    conv_lhs => rw [← ENNReal.coe_toNNReal hC]
    rw [NNReal.sqrt_eq_rpow, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  have key : ∀ δ : ℝ≥0, 0 < δ → edist μ ν
      ≤ (Cp ^ (1 / 2 : ℝ) + Cm ^ (1 / 2 : ℝ) + ((2 * δ : ℝ≥0) : ℝ≥0∞)) / ((1 - ρ : ℝ≥0) : ℝ≥0∞) := by
    intro δ hδ
    obtain ⟨Q, hQ, hQc⟩ := Cancellation.exists_coupling_of_chain κ lam μ.meas ν.meas α β
      (r := r) (s := s) hr hs hrs hκ hrν hsβ hlam (ρ := ρ)
      (cp := NNReal.sqrt Cp.toNNReal + δ) (cm := NNReal.sqrt Cm.toNNReal + δ) hρ0 hρ1
      (by positivity) (by positivity) hθ (hIp.le.trans (hsq Cp hCp δ))
      (hIm.le.trans (hsq Cm hCm δ))
    have h1 : edist μ ν ≤ eLpNorm (fun z : V × V => edist z.1 z.2) 2 Q := by
      rw [WassersteinSpace.edist_def]
      exact wassersteinEDist_le hQ 2
    have h2 : eLpNorm (fun z : V × V => edist z.1 z.2) 2 Q ^ 2
        = ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂Q := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      · simp [eDist_eq_eNorm_sub]
      · exact measurable_edist.aestronglyMeasurable
    have h3 : eLpNorm (fun z : V × V => edist z.1 z.2) 2 Q
        ≤ ((((NNReal.sqrt Cp.toNNReal + δ) + (NNReal.sqrt Cm.toNNReal + δ)) / (1 - ρ) : ℝ≥0) : ℝ≥0∞) :=
      (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h2.le.trans hQc)
    refine (h1.trans h3).trans_eq ?_
    rw [hhalf Cp hCp, hhalf Cm hCm, ENNReal.coe_div hD0]
    congr 1
    push_cast
    ring
  have ht : Tendsto (fun δ : ℝ≥0 => (Cp ^ (1 / 2 : ℝ) + Cm ^ (1 / 2 : ℝ) + ((2 * δ : ℝ≥0) : ℝ≥0∞))
      / ((1 - ρ : ℝ≥0) : ℝ≥0∞)) (𝓝[>] 0)
      (𝓝 ((Cp ^ (1 / 2 : ℝ) + Cm ^ (1 / 2 : ℝ) + ((2 * 0 : ℝ≥0) : ℝ≥0∞)) / ((1 - ρ : ℝ≥0) : ℝ≥0∞))) := by
    refine ENNReal.Tendsto.div_const (Tendsto.add tendsto_const_nhds ?_) (Or.inr hD0')
    exact (ENNReal.continuous_coe.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  rw [mul_zero, ENNReal.coe_zero, add_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)

end SGF
