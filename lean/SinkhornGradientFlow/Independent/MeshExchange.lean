module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Basic.Real.Basic

/-! # The exchange of two paths on a finite mesh

Helper statement of the rows N242–N247 (not a row of the manuscript): the finite-mesh form of the exchange of two
paths after their first collision (manuscript l. 11207–11222, where it is made at the collision time by the strong
Markov property). `z i k` is the step `k` of the path `i`; all paths have the same step law at each time -/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace SGF.BridgeText

variable {l N : ℕ}

/-- position after `j` steps of the path `i` started at `y i` -/
def meshPos (y : Fin l → ℝ) (z : Fin l → Fin N → ℝ) (i : Fin l) (j : ℕ) : ℝ :=
  y i + ∑ k : Fin N, if (k : ℕ) < j then z i k else 0

/-- the paths are strictly ordered at all mesh times -/
def MeshOrdered (y : Fin l → ℝ) (z : Fin l → Fin N → ℝ) : Prop := ∀ j ≤ N, StrictMono fun i => meshPos y z i j

/-- the steps of two paths exchanged from the time `J` on -/
def exchange (p q : Fin l) (J : ℕ) (z : Fin l → Fin N → ℝ) : Fin l → Fin N → ℝ :=
  fun i k => if J ≤ (k : ℕ) then z (Equiv.swap p q i) k else z i k

theorem measurePreserving_exchange (ν : Fin N → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)] (p q : Fin l) (J : ℕ) :
    MeasurePreserving (exchange p q J) (Measure.pi fun _ : Fin l => Measure.pi ν)
      (Measure.pi fun _ : Fin l => Measure.pi ν) := by
  set e : Fin l × Fin N → Fin l × Fin N := fun a => (if J ≤ (a.2 : ℕ) then Equiv.swap p q a.1 else a.1, a.2) with he
  have inv : Function.Involutive e := fun a => by
    obtain ⟨i, k⟩ := a
    by_cases h : J ≤ (k : ℕ) <;> simp [he, h]
  set E : Fin l × Fin N ≃ Fin l × Fin N := inv.toPerm e with hE
  -- the array as one product over pairs
  have mC : MeasurePreserving (MeasurableEquiv.curry (Fin l) (Fin N) ℝ).symm
      (Measure.pi fun _ : Fin l => Measure.pi ν) (Measure.pi fun a : Fin l × Fin N => ν a.2) := by
    refine ⟨(MeasurableEquiv.curry (Fin l) (Fin N) ℝ).symm.measurable, ?_⟩
    have := Measure.infinitePi_map_curry_symm (ι := Fin l) (κ := Fin N) (X := ℝ) fun _ k => ν k
    simpa only [Measure.infinitePi_eq_pi] using this
  have mE : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin l × Fin N => ℝ) E)
      (Measure.pi fun a : Fin l × Fin N => ν a.2) (Measure.pi fun a : Fin l × Fin N => ν a.2) :=
    measurePreserving_piCongrLeft (fun a : Fin l × Fin N => ν a.2) E
  have mC' := mC.symm (MeasurableEquiv.curry (Fin l) (Fin N) ℝ).symm
  rw [MeasurableEquiv.symm_symm] at mC'
  have all := mC'.comp (mE.comp mC)
  convert all using 1
  funext z i k
  change _ = (MeasurableEquiv.piCongrLeft (fun _ : Fin l × Fin N => ℝ) E)
    ((MeasurableEquiv.curry (Fin l) (Fin N) ℝ).symm z) (i, k)
  have a : (i, k) = E (e (i, k)) := (inv (i, k)).symm
  conv_rhs => rw [a]
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  by_cases h : J ≤ (k : ℕ) <;> simp [exchange, he, h, MeasurableEquiv.curry, Function.uncurry]

/-- the pairs of paths in the wrong order at the time `j` -/
def badPairs (y : Fin l → ℝ) (z : Fin l → Fin N → ℝ) (j : ℕ) : Finset (Fin l × Fin l) :=
  Finset.univ.filter fun a => a.1 < a.2 ∧ meshPos y z a.2 j ≤ meshPos y z a.1 j

theorem badPairs_nonempty_iff (y : Fin l → ℝ) (z : Fin l → Fin N → ℝ) (j : ℕ) :
    (badPairs y z j).Nonempty ↔ ¬StrictMono fun i => meshPos y z i j := by
  simp only [StrictMono, not_forall, not_lt, badPairs, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, exists_prop]

/-- there is a measure-preserving map which, on the arrays that are not ordered, exchanges the steps of two paths
from a mesh time `J` on, where `J` is a time at which their order is lost and was still there one step before; it
leaves the ordered arrays alone -/
theorem mesh_exchange (ν : Fin N → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)] {y : Fin l → ℝ} (hy : StrictMono y) :
    ∃ Φ : (Fin l → Fin N → ℝ) → (Fin l → Fin N → ℝ),
      MeasurePreserving Φ (Measure.pi fun _ : Fin l => Measure.pi ν) (Measure.pi fun _ : Fin l => Measure.pi ν) ∧
      (∀ z, MeshOrdered y z → Φ z = z) ∧
      ∀ z, ¬MeshOrdered y z → ¬MeshOrdered y (Φ z) ∧
        ∃ p q : Fin l, p < q ∧ ∃ J : ℕ, 1 ≤ J ∧ J ≤ N ∧ meshPos y z q J ≤ meshPos y z p J ∧
          meshPos y z p (J - 1) < meshPos y z q (J - 1) ∧
          ∀ i (k : Fin N), Φ z i k = if J ≤ (k : ℕ) then z (Equiv.swap p q i) k else z i k := by
  classical
  set bad : (Fin l → Fin N → ℝ) → Finset (Fin (N + 1)) := fun z =>
    Finset.univ.filter fun j => (badPairs y z j).Nonempty with hbad
  set pick : Finset (Fin l × Fin l) → Option (Fin l × Fin l) := fun T =>
    if h : T.Nonempty then some h.choose else none with hpick
  set code : (Fin l → Fin N → ℝ) → Option (Fin (N + 1) × Fin l × Fin l) := fun z =>
    if h : (bad z).Nonempty then (pick (badPairs y z ((bad z).min' h))).map fun a => ((bad z).min' h, a) else none
    with hcode
  set σ : Option (Fin (N + 1) × Fin l × Fin l) → (Fin l → Fin N → ℝ) → (Fin l → Fin N → ℝ) := fun c =>
    c.elim id fun a => exchange a.2.1 a.2.2 a.1 with hσ
  set Φ := fun z => σ (code z) z with hΦ
  -- what a code says
  have spec (z : Fin l → Fin N → ℝ) (J : Fin (N + 1)) (p q : Fin l) (h : code z = some (J, p, q)) :
      (p, q) ∈ badPairs y z J ∧ ∀ j : Fin (N + 1), j < J → ¬(badPairs y z j).Nonempty := by
    simp only [hcode] at h
    split_ifs at h with hb
    obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only at e1 e2
    subst e2
    rw [e1] at ha
    simp only [hpick] at ha
    split_ifs at ha with hn
    refine ⟨?_, fun j hj hne => ?_⟩
    · rw [← Option.some.inj ha]; exact hn.choose_spec
    · have : j ∈ bad z := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
      exact absurd ((bad z).min'_le j this) (by rw [e1]; exact not_le.2 hj)
  have none_iff (z : Fin l → Fin N → ℝ) : code z = none ↔ MeshOrdered y z := by
    have a : (bad z).Nonempty ↔ ¬MeshOrdered y z := by
      constructor
      · rintro ⟨j, hj⟩ H
        exact (badPairs_nonempty_iff y z j).1 (Finset.mem_filter.1 hj).2 (H j (Nat.lt_succ_iff.1 j.2))
      · intro H
        simp only [MeshOrdered, not_forall] at H
        obtain ⟨j, hj, hm⟩ := H
        exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (badPairs_nonempty_iff y z j).2 hm⟩⟩
    have b : (bad z).Nonempty → code z ≠ none := fun hb => by
      have hm := (Finset.mem_filter.1 ((bad z).min'_mem hb)).2
      simp only [hcode, dite_eq_left hb, hpick, dite_eq_left hm, Option.map_some, ne_eq, reduceCtorEq, not_false_eq_true]
    constructor
    · intro h
      by_contra H
      exact b (a.2 H) h
    · intro H
      have : ¬(bad z).Nonempty := fun hb => a.1 hb H
      simp only [hcode, dite_eq_right this]
  -- positions up to the time `J` are not changed
  have keep (p q : Fin l) (J j : ℕ) (hj : j ≤ J) (z : Fin l → Fin N → ℝ) (i : Fin l) :
      meshPos y (exchange p q J z) i j = meshPos y z i j := by
    simp only [meshPos]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · simp only [exchange, ite_eq_right (not_le.2 (h.trans_le hj))]
    · rfl
  have keepB (p q : Fin l) (J j : ℕ) (hj : j ≤ J) (z : Fin l → Fin N → ℝ) :
      badPairs y (exchange p q J z) j = badPairs y z j := by
    simp only [badPairs, keep p q J j hj]
  have inv (z : Fin l → Fin N → ℝ) : code (Φ z) = code z := by
    rcases h : code z with _ | ⟨J, p, q⟩
    · simp only [hΦ, hσ, h, Option.elim_none, id_eq]
    · have s := spec z J p q h
      have eΦ : Φ z = exchange p q J z := by simp only [hΦ, hσ, h, Option.elim_some]
      have same (j : Fin (N + 1)) (hj : j ≤ J) : badPairs y (Φ z) j = badPairs y z j := by
        rw [eΦ]; exact keepB p q J j (Fin.le_def.1 hj) z
      have hb : (bad z).Nonempty := ⟨J, Finset.mem_filter.2 ⟨Finset.mem_univ _, _, s.1⟩⟩
      have hb' : (bad (Φ z)).Nonempty := ⟨J, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [same J le_rfl]; exact ⟨_, s.1⟩⟩⟩
      have mz : (bad z).min' hb = J := by
        refine le_antisymm ((bad z).min'_le J (Finset.mem_filter.2 ⟨Finset.mem_univ _, _, s.1⟩))
          (Finset.le_min' _ _ _ fun j hj => le_of_not_gt fun hlt => s.2 j hlt (Finset.mem_filter.1 hj).2)
      have mz' : (bad (Φ z)).min' hb' = J := by
        refine le_antisymm ((bad (Φ z)).min'_le J (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [same J le_rfl]; exact ⟨_, s.1⟩⟩))
          (Finset.le_min' _ _ _ fun j hj => le_of_not_gt fun hlt => s.2 j hlt ?_)
        have := (Finset.mem_filter.1 hj).2
        rwa [same j hlt.le] at this
      rw [← h]
      simp only [hcode, dite_eq_left hb, dite_eq_left hb', mz, mz', same J le_rfl]
  -- the sets of constant code are measurable
  have mpos (i : Fin l) (j : ℕ) : Measurable fun z : Fin l → Fin N → ℝ => meshPos y z i j := by
    refine measurable_const.add (Finset.measurable_sum _ fun k _ => ?_)
    split_ifs
    · exact (measurable_pi_apply k).comp (measurable_pi_apply i)
    · exact measurable_const
  have mset (c : Option (Fin (N + 1) × Fin l × Fin l)) : MeasurableSet {z : Fin l → Fin N → ℝ | code z = c} := by
    set D : (Fin l → Fin N → ℝ) → Fin (N + 1) → Finset (Fin l × Fin l) := fun z j => badPairs y z j with hD
    set F : (Fin (N + 1) → Finset (Fin l × Fin l)) → Option (Fin (N + 1) × Fin l × Fin l) := fun d =>
      if h : (Finset.univ.filter fun j => (d j).Nonempty).Nonempty then
        (pick (d ((Finset.univ.filter fun j => (d j).Nonempty).min' h))).map fun a =>
          ((Finset.univ.filter fun j => (d j).Nonempty).min' h, a)
      else none with hF
    have eF (z : Fin l → Fin N → ℝ) : code z = F (D z) := rfl
    have mD (d : Fin (N + 1) → Finset (Fin l × Fin l)) : MeasurableSet {z | D z = d} := by
      have e : {z | D z = d} = ⋂ j : Fin (N + 1), ⋂ a : Fin l × Fin l,
          {z | (a.1 < a.2 ∧ meshPos y z a.2 j ≤ meshPos y z a.1 j) ↔ a ∈ d j} := by
        ext z
        simp only [mem_ofPred_eq, mem_iInter, hD, funext_iff, Finset.ext_iff, badPairs, Finset.mem_filter,
          Finset.mem_univ, true_and]
      rw [e]
      refine .iInter fun j => .iInter fun a => ?_
      have m : MeasurableSet {z : Fin l → Fin N → ℝ | a.1 < a.2 ∧ meshPos y z a.2 j ≤ meshPos y z a.1 j} :=
        (MeasurableSet.const _).inter (measurableSet_le (mpos _ _) (mpos _ _))
      by_cases h : a ∈ d j
      · simpa only [h, iff_true] using m
      · simp only [h, iff_false]
        exact m.compl
    have e : {z | code z = c} = ⋃ d ∈ {d | F d = c}, {z | D z = d} := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop, eF]
      exact ⟨fun h => ⟨D z, h, rfl⟩, fun ⟨d, hd, e⟩ => e ▸ hd⟩
    rw [e]
    exact .biUnion (Set.to_countable _) fun d _ => mD d
  -- the map preserves the measure
  have mσ (c : Option (Fin (N + 1) × Fin l × Fin l)) : MeasurePreserving (σ c)
      (Measure.pi fun _ : Fin l => Measure.pi ν) (Measure.pi fun _ : Fin l => Measure.pi ν) := by
    rcases c with _ | ⟨J, p, q⟩
    · exact MeasurePreserving.id _
    · exact measurePreserving_exchange ν p q J
  have invσ (c : Option (Fin (N + 1) × Fin l × Fin l)) : Function.Involutive (σ c) := fun z => by
    rcases c with _ | ⟨J, p, q⟩
    · rfl
    · funext i k
      simp only [hσ, Option.elim_some, exchange]
      split_ifs with h
      · rw [Equiv.swap_apply_self]
      · rfl
  have pre (c : Option (Fin (N + 1) × Fin l × Fin l)) : σ c ⁻¹' {z | code z = c} = {z | code z = c} := by
    have one (z : Fin l → Fin N → ℝ) (h : code z = c) : code (σ c z) = c := by
      have := inv z
      simp only [hΦ, h] at this
      exact this
    ext z
    refine ⟨fun h => ?_, one z⟩
    have := one (σ c z) h
    rwa [invσ c z] at this
  have mΦ : Measurable Φ := by
    intro A hA
    have e : Φ ⁻¹' A = ⋃ c, {z | code z = c} ∩ σ c ⁻¹' A := by
      ext z
      simp [hΦ]
    rw [e]
    exact .iUnion fun c => (mset c).inter ((mσ c).measurable hA)
  have mp : MeasurePreserving Φ (Measure.pi fun _ : Fin l => Measure.pi ν) (Measure.pi fun _ : Fin l => Measure.pi ν) := by
    refine ⟨mΦ, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply mΦ hA]
    set μ := Measure.pi fun _ : Fin l => Measure.pi ν with hμ
    have split (B : Set (Fin l → Fin N → ℝ)) (hB : MeasurableSet B) : μ B = ∑ c, μ (B ∩ {z | code z = c}) := by
      have d : Pairwise (Function.onFun Disjoint fun c => B ∩ {z | code z = c}) := fun a b hab =>
        Set.disjoint_left.2 fun z ha hb => hab (ha.2.symm.trans hb.2)
      have u : ⋃ c, B ∩ {z | code z = c} = B := by
        ext z; simp
      conv_lhs => rw [← u]
      rw [measure_iUnion d fun c => hB.inter (mset c), tsum_fintype]
    rw [split _ (mΦ hA), split _ hA]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : Φ ⁻¹' A ∩ {z | code z = c} = σ c ⁻¹' (A ∩ {z | code z = c}) := by
      rw [preimage_inter, pre c]
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hΦ]
      refine and_congr_left fun h => by rw [h]
    rw [e]
    exact (mσ c).measure_preimage (hA.inter (mset c)).nullMeasurableSet
  refine ⟨Φ, mp, fun z hz => ?_, fun z hz => ?_⟩
  · simp only [hΦ, hσ, (none_iff z).2 hz, Option.elim_none, id_eq]
  · rcases h : code z with _ | ⟨J, p, q⟩
    · exact absurd ((none_iff z).1 h) hz
    have s := spec z J p q h
    obtain ⟨-, hpq, hle⟩ := Finset.mem_filter.1 s.1
    have eΦ : Φ z = exchange p q J z := by simp only [hΦ, hσ, h, Option.elim_some]
    have J1 : 1 ≤ (J : ℕ) := by
      rcases Nat.eq_zero_or_pos (J : ℕ) with h0 | h0
      · have z0 (i : Fin l) : meshPos y z i 0 = y i := by simp [meshPos]
        rw [h0, z0, z0] at hle
        exact absurd (hy hpq) (not_lt.2 hle)
      · exact h0
    have JN : (J : ℕ) ≤ N := Nat.lt_succ_iff.1 J.2
    refine ⟨fun H => ?_, p, q, hpq, J, J1, JN, hle, ?_, fun i k => by rw [eΦ]; rfl⟩
    · have := (none_iff (Φ z)).2 H
      rw [inv z, h] at this
      exact Option.some_ne_none _ this
    · have lt : (⟨(J : ℕ) - 1, by omega⟩ : Fin (N + 1)) < J := by
        rw [Fin.lt_def]; change (J : ℕ) - 1 < J; omega
      have := s.2 _ lt
      rw [badPairs_nonempty_iff, not_not] at this
      exact this hpq

end SGF.BridgeText
