module
public import SinkhornGradientFlow.Independent.GridWeight
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-! # The grid: lattice, monotonicity in the endpoints and insertion of a path (N245, manuscript l. 11296–11361) -/

@[expose] public section
open MeasureTheory Set SGF
open scoped unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l k : ℕ}

theorem mem_arrays {G : Finset ℝ} {ξ : Fin l → Fin (k + 1) → ℝ} :
    ξ ∈ arrays G l k ↔ (∀ i j, ξ i j ∈ G) ∧ ∀ j, StrictMono fun i => ξ i j := by
  simp [arrays, Fintype.mem_piFinset]

theorem inf_mem_arrays {G : Finset ℝ} {ξ ζ : Fin l → Fin (k + 1) → ℝ} (h : ξ ∈ arrays G l k) (h' : ζ ∈ arrays G l k) :
    ξ ⊓ ζ ∈ arrays G l k := by
  rw [mem_arrays] at h h' ⊢
  refine ⟨fun i j => ?_, fun j a b hab => min_lt_min (h.2 j hab) (h'.2 j hab)⟩
  rcases min_choice (ξ i j) (ζ i j) with e | e
  · exact (show (ξ ⊓ ζ) i j = ξ i j from e) ▸ h.1 i j
  · exact (show (ξ ⊓ ζ) i j = ζ i j from e) ▸ h'.1 i j

theorem sup_mem_arrays {G : Finset ℝ} {ξ ζ : Fin l → Fin (k + 1) → ℝ} (h : ξ ∈ arrays G l k) (h' : ζ ∈ arrays G l k) :
    ξ ⊔ ζ ∈ arrays G l k := by
  rw [mem_arrays] at h h' ⊢
  refine ⟨fun i j => ?_, fun j a b hab => max_lt_max (h.2 j hab) (h'.2 j hab)⟩
  rcases max_choice (ξ i j) (ζ i j) with e | e
  · exact (show (ξ ⊔ ζ) i j = ξ i j from e) ▸ h.1 i j
  · exact (show (ξ ⊔ ζ) i j = ζ i j from e) ▸ h'.1 i j

theorem arrays_nonempty {G : Finset ℝ} (hG : l ≤ G.card) : (arrays G l k).Nonempty := by
  refine ⟨fun i _ => G.orderEmbOfFin rfl (Fin.castLE hG i), mem_arrays.2 ⟨fun i _ => G.orderEmbOfFin_mem rfl _,
    fun _ a b hab => (G.orderEmbOfFin rfl).strictMono (by exact hab)⟩⟩

/-- the correlation inequality on the grid, for functions increasing on the arrays -/
theorem arrays_cov (G : Finset ℝ) (D : ℝ → ℝ → ℝ) (θ : ℝ) {t : Fin (k + 3) → ℝ} (ht : StrictMono t) (X Y : Fin l → ℝ)
    {f g : (Fin l → Fin (k + 1) → ℝ) → ℝ} (hf : MonotoneOn f (arrays G l k)) (hg : MonotoneOn g (arrays G l k)) :
    (∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ * f ξ) * (∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ * g ξ) ≤
      (∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ) *
        ∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ * (f ξ * g ξ) := by
  classical
  set w := gridWeight D θ t X Y with hw
  set S := arrays G l k with hS
  set L : Sublattice (Fin l → Fin (k + 1) → ℝ) :=
    { carrier := {ξ | ξ ∈ S}
      supClosed' := fun a ha b hb => sup_mem_arrays ha hb
      infClosed' := fun a ha b hb => inf_mem_arrays ha hb } with hL
  have : Fintype L := Fintype.subtype S fun _ => Iff.rfl
  have sum (F : (Fin l → Fin (k + 1) → ℝ) → ℝ) : ∑ a : L, F a.1 = ∑ ξ ∈ S, F ξ :=
    (Finset.sum_subtype S (fun _ => Iff.rfl) F).symm
  set A := ∑ ξ ∈ S, |f ξ| with hA
  set B := ∑ ξ ∈ S, |g ξ| with hB
  have pos (h : (Fin l → Fin (k + 1) → ℝ) → ℝ) (a : L) : 0 ≤ h a.1 + ∑ ξ ∈ S, |h ξ| := by
    have : |h a.1| ≤ ∑ ξ ∈ S, |h ξ| := Finset.single_le_sum (f := fun ξ => |h ξ|) (fun _ _ => abs_nonneg _) a.2
    linarith [neg_abs_le (h a.1)]
  have K := fkg (α := L) (β := ℝ) (μ := fun a => w a.1) (f := fun a => f a.1 + A) (g := fun a => g a.1 + B)
    (fun a => (gridWeight_pos D θ ht _ _ _).le) (fun a => pos f a) (fun a => pos g a)
    (fun a b h => add_le_add (hf a.2 b.2 h) le_rfl) (fun a b h => add_le_add (hg a.2 b.2 h) le_rfl)
    (fun a b => gridWeight_supermodular D θ ht X Y a.1 b.1)
  rw [sum fun ξ => w ξ * (f ξ + A), sum fun ξ => w ξ * (g ξ + B), sum w,
    sum fun ξ => w ξ * ((f ξ + A) * (g ξ + B))] at K
  have e1 : ∑ ξ ∈ S, w ξ * (f ξ + A) = (∑ ξ ∈ S, w ξ * f ξ) + A * ∑ ξ ∈ S, w ξ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ ξ ∈ S, w ξ * (g ξ + B) = (∑ ξ ∈ S, w ξ * g ξ) + B * ∑ ξ ∈ S, w ξ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e3 : ∑ ξ ∈ S, w ξ * ((f ξ + A) * (g ξ + B)) = (∑ ξ ∈ S, w ξ * (f ξ * g ξ)) +
      B * (∑ ξ ∈ S, w ξ * f ξ) + A * (∑ ξ ∈ S, w ξ * g ξ) + A * B * ∑ ξ ∈ S, w ξ := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2, e3] at K
  linear_combination K

theorem sum_weight_pos {G : Finset ℝ} (hG : l ≤ G.card) (D : ℝ → ℝ → ℝ) (θ : ℝ) {t : Fin (k + 3) → ℝ}
    (ht : StrictMono t) (X Y : Fin l → ℝ) : 0 < ∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ :=
  Finset.sum_pos (fun _ _ => gridWeight_pos D θ ht _ _ _) (arrays_nonempty hG)

theorem strictMono_snoc_iff {n : ℕ} (v : Fin n → ℝ) (z : ℝ) :
    StrictMono (Fin.snoc (α := fun _ => ℝ) v z) ↔ StrictMono v ∧ ∀ i, v i < z := by
  constructor
  · intro h
    exact ⟨fun a b hab => by simpa using h (Fin.castSucc_lt_castSucc_iff.2 hab),
      fun i => by simpa using h (Fin.castSucc_lt_last i)⟩
  · rintro ⟨hv, hz⟩ a b hab
    induction a using Fin.lastCases with
    | last => exact absurd hab (not_lt.2 (Fin.le_last b))
    | cast a =>
      induction b using Fin.lastCases with
      | last => simpa using hz a
      | cast b => simpa using hv (Fin.castSucc_lt_castSucc_iff.1 hab)

theorem strictMono_cons_iff {n : ℕ} (v : Fin n → ℝ) (z : ℝ) :
    StrictMono (Fin.cons (α := fun _ => ℝ) z v) ↔ (∀ i, z < v i) ∧ StrictMono v := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.succ_pos i),
      fun a b hab => by simpa using h (Fin.succ_lt_succ_iff.2 hab)⟩
  · rintro ⟨hz, hv⟩ a b hab
    induction b using Fin.cases with
    | zero => exact absurd hab (not_lt.2 (Fin.zero_le a))
    | succ b =>
      induction a using Fin.cases with
      | zero => simpa using hz b
      | succ a => simpa using hv (Fin.succ_lt_succ_iff.1 hab)

/-- summing over the highest path last -/
theorem sum_arrays_snoc (G : Finset ℝ) (F : (Fin (l + 1) → Fin (k + 1) → ℝ) → ℝ) :
    ∑ ξ ∈ arrays G (l + 1) k, F ξ = ∑ ξ ∈ arrays G l k,
      ∑ η ∈ (Fintype.piFinset fun _ : Fin (k + 1) => G).filter (fun η => ∀ i j, ξ i j < η j), F (Fin.snoc ξ η) := by
  have col (ξ : Fin l → Fin (k + 1) → ℝ) (η : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
      (fun i => (Fin.snoc (α := fun _ => Fin (k + 1) → ℝ) ξ η : Fin (l + 1) → Fin (k + 1) → ℝ) i j) =
        Fin.snoc (α := fun _ => ℝ) (fun i => ξ i j) (η j) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun ξ _ => ⟨fun i => ξ i.castSucc, ξ (Fin.last l)⟩)
    (fun p _ => Fin.snoc (α := fun _ => Fin (k + 1) → ℝ) p.1 p.2) (fun ξ hξ => ?_) (fun p hp => ?_)
    (fun ξ _ => ?_) (fun p _ => ?_) fun ξ _ => ?_
  · rw [mem_arrays] at hξ
    have e (j) : (fun i => ξ i j) = Fin.snoc (α := fun _ => ℝ) (fun i => ξ i.castSucc j) (ξ (Fin.last l) j) :=
      (Fin.snoc_init_self (α := fun _ => ℝ) fun i => ξ i j).symm
    have h (j) := (strictMono_snoc_iff _ _).1 (e j ▸ hξ.2 j)
    rw [Finset.mem_sigma, mem_arrays, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨⟨fun i j => hξ.1 _ _, fun j => (h j).1⟩, fun j => hξ.1 _ _, fun i j => (h j).2 i⟩
  · rw [Finset.mem_sigma, mem_arrays, Finset.mem_filter, Fintype.mem_piFinset] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    refine mem_arrays.2 ⟨fun i j => ?_, fun j => ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using h3 j
      | cast i => simpa using h1 i j
    · rw [col]
      exact (strictMono_snoc_iff _ _).2 ⟨h2 j, fun i => h4 i j⟩
  · exact Fin.snoc_init_self (α := fun _ => Fin (k + 1) → ℝ) ξ
  · obtain ⟨a, b⟩ := p
    simp
  · exact congrArg F (Fin.snoc_init_self (α := fun _ => Fin (k + 1) → ℝ) ξ).symm

/-- summing over the lowest path last -/
theorem sum_arrays_cons (G : Finset ℝ) (F : (Fin (l + 1) → Fin (k + 1) → ℝ) → ℝ) :
    ∑ ξ ∈ arrays G (l + 1) k, F ξ = ∑ ξ ∈ arrays G l k,
      ∑ η ∈ (Fintype.piFinset fun _ : Fin (k + 1) => G).filter (fun η => ∀ i j, η j < ξ i j), F (Fin.cons η ξ) := by
  have col (ξ : Fin l → Fin (k + 1) → ℝ) (η : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
      (fun i => (Fin.cons (α := fun _ => Fin (k + 1) → ℝ) η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) i j) =
        Fin.cons (α := fun _ => ℝ) (η j) (fun i => ξ i j) := by
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun ξ _ => ⟨fun i => ξ i.succ, ξ 0⟩)
    (fun p _ => Fin.cons (α := fun _ => Fin (k + 1) → ℝ) p.2 p.1) (fun ξ hξ => ?_) (fun p hp => ?_)
    (fun ξ _ => ?_) (fun p _ => ?_) fun ξ _ => ?_
  · rw [mem_arrays] at hξ
    have e (j) : (fun i => ξ i j) = Fin.cons (α := fun _ => ℝ) (ξ 0 j) (fun i => ξ i.succ j) :=
      (Fin.cons_self_tail (α := fun _ => ℝ) fun i => ξ i j).symm
    have h (j) := (strictMono_cons_iff _ _).1 (e j ▸ hξ.2 j)
    rw [Finset.mem_sigma, mem_arrays, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨⟨fun i j => hξ.1 _ _, fun j => (h j).2⟩, fun j => hξ.1 _ _, fun i j => (h j).1 i⟩
  · rw [Finset.mem_sigma, mem_arrays, Finset.mem_filter, Fintype.mem_piFinset] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    refine mem_arrays.2 ⟨fun i j => ?_, fun j => ?_⟩
    · induction i using Fin.cases with
      | zero => simpa using h3 j
      | succ i => simpa using h1 i j
    · rw [col]
      exact (strictMono_cons_iff _ _).2 ⟨fun i => h4 i j, h2 j⟩
  · exact Fin.cons_self_tail (α := fun _ => Fin (k + 1) → ℝ) ξ
  · obtain ⟨a, b⟩ := p
    simp
  · exact congrArg F (Fin.cons_self_tail (α := fun _ => Fin (k + 1) → ℝ) ξ).symm

/-- the number of paths below `r` decreases with the positions -/
theorem antitone_count (j : Fin (k + 1)) (r : ℝ) :
    Antitone fun ξ : Fin l → Fin (k + 1) → ℝ => ∑ i, if ξ i j ≤ r then (1 : ℝ) else 0 := by
  intro ξ ζ h
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hz : ζ i j ≤ r
  · rw [ite_eq_left hz, ite_eq_left ((h i j).trans hz)]
  · rw [ite_eq_right hz]
    split_ifs <;> norm_num

/-- **l. 11306-11320**: the arrays form a lattice, the identity for the four weights, and the inequality
`E[f g] / E[g] ≥ E[f]` for increasing `f` and nonnegative increasing `g` of positive mean -/
theorem grid_lattice (G : Finset ℝ) (hG : l + 1 ≤ G.card) (D : ℝ → ℝ → ℝ) (θ : ℝ) {t : Fin (k + 3) → ℝ} (ht : StrictMono t)
    (h0 : t 0 = 0) (h1 : t (Fin.last _) = 1) (X Y : Fin l → ℝ) :
    (arrays G l k).Nonempty ∧ (∀ ξ, 0 < gridWeight D θ t X Y ξ) ∧
    (∀ ξ ∈ arrays G l k, ∀ ζ ∈ arrays G l k, ξ ⊓ ζ ∈ arrays G l k ∧ ξ ⊔ ζ ∈ arrays G l k ∧
      Real.log (gridWeight D θ t X Y (ξ ⊓ ζ) * gridWeight D θ t X Y (ξ ⊔ ζ) /
          (gridWeight D θ t X Y ξ * gridWeight D θ t X Y ζ)) =
        ∑ i, ∑ j : Fin (k + 2), (let a := withEnds (Y i) (X i) (ξ i) j.castSucc - withEnds (Y i) (X i) (ζ i) j.castSucc
          let b := withEnds (Y i) (X i) (ξ i) j.succ - withEnds (Y i) (X i) (ζ i) j.succ
          (|a| * |b| - a * b) / (2 * (t j.succ - t j.castSucc))) ∧
      gridWeight D θ t X Y ξ * gridWeight D θ t X Y ζ ≤ gridWeight D θ t X Y (ξ ⊓ ζ) * gridWeight D θ t X Y (ξ ⊔ ζ)) ∧
    ∀ f g : (Fin l → Fin (k + 1) → ℝ) → ℝ, MonotoneOn f (arrays G l k) → MonotoneOn g (arrays G l k) →
      (∀ ξ ∈ arrays G l k, 0 ≤ g ξ) → 0 < gridMean G D θ t X Y g →
      gridMean G D θ t X Y f ≤ gridMean G D θ t X Y (fun ξ => f ξ * g ξ) / gridMean G D θ t X Y g := by
  have pos : ∀ ξ, 0 < gridWeight D θ t X Y ξ := gridWeight_pos D θ ht X Y
  refine ⟨arrays_nonempty (by omega), pos, fun ξ hξ ζ hζ => ⟨inf_mem_arrays hξ hζ, sup_mem_arrays hξ hζ, ?_,
    gridWeight_supermodular D θ ht X Y ξ ζ⟩, fun f g hf hg _ hgm => ?_⟩
  · rw [gridWeight_lattice_eq D θ ht, mul_div_cancel_left₀ _ (mul_pos (pos ξ) (pos ζ)).ne', Real.log_exp]
    rfl
  have S := sum_weight_pos (show l ≤ G.card by omega) D θ ht X Y
  have K := arrays_cov G D θ ht X Y hf hg
  have Sg : 0 < ∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ * g ξ := by
    rw [gridMean] at hgm
    exact (div_pos_iff_of_pos_right S).1 hgm
  simp only [gridMean]
  rw [div_div_div_cancel_right₀ S.ne', div_le_div_iff₀ S Sg]
  exact K.trans_eq (mul_comm _ _)

/-- **N245, l. 11321-11328**: `E_{X,Y} f` is increasing in both lists -/
theorem gridMean_mono (G : Finset ℝ) (hG : l + 1 ≤ G.card) (D : ℝ → ℝ → ℝ) (θ : ℝ) {t : Fin (k + 3) → ℝ} (ht : StrictMono t)
    (h0 : t 0 = 0) (h1 : t (Fin.last _) = 1) {X Y X₂ Y₂ : Fin l → ℝ} (hX : X ≤ X₂) (hY : Y ≤ Y₂)
    {f : (Fin l → Fin (k + 1) → ℝ) → ℝ} (hf : MonotoneOn f (arrays G l k)) :
    gridMean G D θ t X Y f ≤ gridMean G D θ t X₂ Y₂ f := by
  obtain ⟨c, c0, hc⟩ := gridWeight_change D θ ht X Y X₂ Y₂
  set T := endTilt (k := k) t X Y X₂ Y₂ with hT
  have S := sum_weight_pos (show l ≤ G.card by omega) D θ ht X Y
  have ST : 0 < ∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ * T ξ :=
    Finset.sum_pos (fun _ _ => mul_pos (gridWeight_pos D θ ht _ _ _) (Real.exp_pos _)) (arrays_nonempty (by omega))
  have K := arrays_cov G D θ ht X Y hf ((endTilt_mono ht hX hY).monotoneOn (arrays G l k : Set _))
  have e1 : ∑ ξ ∈ arrays G l k, gridWeight D θ t X₂ Y₂ ξ * f ξ =
      c * ∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ * (f ξ * T ξ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by rw [hc]; ring
  have e2 : ∑ ξ ∈ arrays G l k, gridWeight D θ t X₂ Y₂ ξ = c * ∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ * T ξ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by rw [hc]
  rw [gridMean, gridMean, e1, e2, mul_div_mul_left _ _ c0.ne', div_le_div_iff₀ S ST]
  exact K.trans_eq (mul_comm _ _)

/-- **l. 11330-11361**: the comparison of the counts on the grid after an insertion -/
theorem grid_insertion (G : Finset ℝ) (hG : l + 2 ≤ G.card) (D : ℝ → ℝ → ℝ) (θ : ℝ) {t : Fin (k + 3) → ℝ} (ht : StrictMono t)
    (h0 : t 0 = 0) (h1 : t (Fin.last _) = 1) {X Y : Fin l → ℝ} {X' Y' : Fin (l + 1) → ℝ} (h : IsInsertion X Y X' Y')
    (j : Fin (k + 1)) (r : ℝ) :
    let N (ξ : Fin l → Fin (k + 1) → ℝ) : ℝ := ∑ i, if ξ i j ≤ r then 1 else 0
    let N' (ξ : Fin (l + 1) → Fin (k + 1) → ℝ) : ℝ := ∑ i, if ξ i j ≤ r then 1 else 0
    (∀ i, X' i.castSucc ≤ X i ∧ X i ≤ X' i.succ ∧ Y' i.castSucc ≤ Y i ∧ Y i ≤ Y' i.succ) ∧
    gridMean G D θ t X Y N ≤ gridMean G D θ t (X' ∘ Fin.castSucc) (Y' ∘ Fin.castSucc) N ∧
    gridMean G D θ t (X' ∘ Fin.castSucc) (Y' ∘ Fin.castSucc) N ≤ gridMean G D θ t X' Y' N' ∧
    gridMean G D θ t X' Y' N' - 1 ≤ gridMean G D θ t (X' ∘ Fin.succ) (Y' ∘ Fin.succ) N ∧
    gridMean G D θ t (X' ∘ Fin.succ) (Y' ∘ Fin.succ) N ≤ gridMean G D θ t X Y N := by
  intro N N'
  have hXY := h
  obtain ⟨hX', hY', ⟨p, ep⟩, q, eq⟩ := hXY
  have between {Z' : Fin (l + 1) → ℝ} (hZ : StrictMono Z') (p : Fin (l + 1)) (i : Fin l) :
      Z' i.castSucc ≤ Z' (p.succAbove i) ∧ Z' (p.succAbove i) ≤ Z' i.succ := by
    have a : p.succAbove i = i.castSucc ∨ p.succAbove i = i.succ := by
      unfold Fin.succAbove
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have b := hZ.monotone (Fin.castSucc_lt_succ (i := i)).le
    rcases a with a | a <;> rw [a]
    · exact ⟨le_rfl, b⟩
    · exact ⟨b, le_rfl⟩
  have c1 : ∀ i, X' i.castSucc ≤ X i ∧ X i ≤ X' i.succ ∧ Y' i.castSucc ≤ Y i ∧ Y i ≤ Y' i.succ := fun i => by
    have ex : X i = X' (p.succAbove i) := congrFun ep i
    have ey : Y i = Y' (q.succAbove i) := congrFun eq i
    rw [ex, ey]
    exact ⟨(between hX' p i).1, (between hX' p i).2, (between hY' q i).1, (between hY' q i).2⟩
  have hGl : l ≤ G.card := by omega
  have mN : Monotone fun ξ : Fin l → Fin (k + 1) → ℝ => -N ξ := fun a b h => neg_le_neg (antitone_count j r h)
  have neg (U V : Fin l → ℝ) : gridMean G D θ t U V (fun ξ => -N ξ) = -gridMean G D θ t U V N := by
    simp only [gridMean, mul_neg, Finset.sum_neg_distrib, neg_div]
  have mono {U V U₂ V₂ : Fin l → ℝ} (hU : U ≤ U₂) (hV : V ≤ V₂) :
      gridMean G D θ t U₂ V₂ N ≤ gridMean G D θ t U V N := by
    have := gridMean_mono G (by omega) D θ ht h0 h1 hU hV (mN.monotoneOn (arrays G l k : Set _))
    rw [neg, neg] at this
    exact neg_le_neg_iff.1 this
  refine ⟨c1, mono (fun i => (c1 i).1) (fun i => (c1 i).2.2.1), ?_, ?_,
    mono (fun i => (c1 i).2.1) (fun i => (c1 i).2.2.2)⟩
  all_goals
    set P := Fintype.piFinset fun _ : Fin (k + 1) => G with hP
    have big := sum_weight_pos (k := k) (show l + 1 ≤ G.card by omega) D θ ht X' Y'
  -- the highest path is summed over
  · set U := X' ∘ Fin.castSucc with hU
    set V := Y' ∘ Fin.castSucc with hV
    set w := gridWeight D θ t U V with hw
    set w1 := pathWeight D θ t (Y' (Fin.last l)) (X' (Fin.last l)) with hw1
    set Gm : (Fin l → Fin (k + 1) → ℝ) → ℝ := fun ξ => ∑ η ∈ P.filter (fun η => ∀ i j, ξ i j < η j), w1 η with hGm
    have split (ξ : Fin l → Fin (k + 1) → ℝ) (η : Fin (k + 1) → ℝ) :
        gridWeight D θ t X' Y' (Fin.snoc ξ η) = w ξ * w1 η := by
      simp only [gridWeight, hw, hw1, hU, hV, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Function.comp]
    have count (ξ : Fin l → Fin (k + 1) → ℝ) (η : Fin (k + 1) → ℝ) :
        N' (Fin.snoc ξ η) = N ξ + if η j ≤ r then 1 else 0 := by
      simp only [N, N', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have anti : Antitone Gm := fun a b hab => by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun η hη => ?_) fun _ _ _ => (pathWeight_pos D θ ht _ _ _).le
      rw [Finset.mem_filter] at hη ⊢
      exact ⟨hη.1, fun i j => (hab i j).trans_lt (hη.2 i j)⟩
    have B : ∑ ξ ∈ arrays G (l + 1) k, gridWeight D θ t X' Y' ξ = ∑ ξ ∈ arrays G l k, w ξ * Gm ξ := by
      rw [sum_arrays_snoc]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [hGm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun η _ => split ξ η
    have A : ∑ ξ ∈ arrays G l k, w ξ * (N ξ * Gm ξ) ≤
        ∑ ξ ∈ arrays G (l + 1) k, gridWeight D θ t X' Y' ξ * N' ξ := by
      rw [sum_arrays_snoc]
      refine Finset.sum_le_sum fun ξ _ => ?_
      rw [hGm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ => ?_
      rw [split, count]
      have : (0 : ℝ) ≤ if η j ≤ r then 1 else 0 := by split_ifs <;> norm_num
      have ww := mul_pos (gridWeight_pos D θ ht U V ξ) (pathWeight_pos D θ ht (Y' (Fin.last l)) (X' (Fin.last l)) η)
      nlinarith [mul_nonneg ww.le this]
    rw [B] at big
    have S := sum_weight_pos hGl D θ ht U V (k := k)
    have mG : Monotone fun ξ => -Gm ξ := fun a b h => neg_le_neg (anti h)
    have K := arrays_cov G D θ ht U V (mN.monotoneOn (arrays G l k : Set _)) (mG.monotoneOn _)
    simp only [mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib] at K
    rw [gridMean, gridMean, B]
    refine le_trans ?_ (div_le_div_of_nonneg_right A big.le)
    rw [div_le_div_iff₀ S big]
    exact K.trans_eq (mul_comm _ _)
  -- the lowest path is summed over
  · set U := X' ∘ Fin.succ with hU
    set V := Y' ∘ Fin.succ with hV
    set w := gridWeight D θ t U V with hw
    set w1 := pathWeight D θ t (Y' 0) (X' 0) with hw1
    set Gp : (Fin l → Fin (k + 1) → ℝ) → ℝ := fun ξ => ∑ η ∈ P.filter (fun η => ∀ i j, η j < ξ i j), w1 η with hGp
    have split (ξ : Fin l → Fin (k + 1) → ℝ) (η : Fin (k + 1) → ℝ) :
        gridWeight D θ t X' Y' (Fin.cons η ξ) = w ξ * w1 η := by
      simp only [gridWeight, hw, hw1, hU, hV, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp]
      rw [mul_comm]
    have count (ξ : Fin l → Fin (k + 1) → ℝ) (η : Fin (k + 1) → ℝ) :
        N' (Fin.cons η ξ) = (if η j ≤ r then 1 else 0) + N ξ := by
      simp only [N, N', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have mono' : Monotone Gp := fun a b hab => by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun η hη => ?_) fun _ _ _ => (pathWeight_pos D θ ht _ _ _).le
      rw [Finset.mem_filter] at hη ⊢
      exact ⟨hη.1, fun i j => (hη.2 i j).trans_le (hab i j)⟩
    have B : ∑ ξ ∈ arrays G (l + 1) k, gridWeight D θ t X' Y' ξ = ∑ ξ ∈ arrays G l k, w ξ * Gp ξ := by
      rw [sum_arrays_cons]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [hGp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun η _ => split ξ η
    have A : ∑ ξ ∈ arrays G (l + 1) k, gridWeight D θ t X' Y' ξ * N' ξ ≤
        (∑ ξ ∈ arrays G l k, w ξ * (N ξ * Gp ξ)) + ∑ ξ ∈ arrays G l k, w ξ * Gp ξ := by
      rw [sum_arrays_cons, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ξ _ => ?_
      rw [hGp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun η _ => ?_
      rw [split, count]
      have : (if η j ≤ r then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have ww := mul_pos (gridWeight_pos D θ ht U V ξ) (pathWeight_pos D θ ht (Y' 0) (X' 0) η)
      nlinarith [mul_le_mul_of_nonneg_left this ww.le]
    rw [B] at big
    have S := sum_weight_pos hGl D θ ht U V (k := k)
    have K := arrays_cov G D θ ht U V (mN.monotoneOn (arrays G l k : Set _)) (mono'.monotoneOn _)
    simp only [mul_neg, neg_mul, Finset.sum_neg_distrib] at K
    rw [gridMean, gridMean, B, sub_le_iff_le_add]
    refine (div_le_div_of_nonneg_right A big.le).trans ?_
    rw [add_div, div_self big.ne']
    refine add_le_add ?_ le_rfl
    rw [div_le_div_iff₀ big S]
    have K' := neg_le_neg_iff.1 K
    exact (mul_comm _ _).trans_le K'

end SGF.BridgeText
