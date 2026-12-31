module
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import SinkhornGradientFlow.Defs.Basic

/-! # The recursion for the derivatives of a quotient

Manuscript, l. 6644-6647 (row N143): Leibniz for `L - L₀ = L₀ (L/L₀ - 1)`, with the derivatives in given directions and the sum over the sets of
directions. -/

public section
open Filter Topology Set SGF
open scoped ContDiff
noncomputable section
namespace SGF.Arr
variable {d : ℕ}

/-- the derivatives of `f` in the directions of the list, the first direction applied last -/
def dList (f : E d → ℝ) : List (E d) → E d → ℝ
  | [] => f
  | v :: l => fun x => fderiv ℝ (dList f l) x v

theorem contDiff_dList {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) : ∀ l, ContDiff ℝ ∞ (dList f l)
  | [] => hf
  | v :: l => ((contDiff_dList hf l).fderiv_right (by simp)).clm_apply contDiff_const

theorem iteratedFDeriv_eq_dList {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (m : Fin n → E d) (x : E d) :
    iteratedFDeriv ℝ n f x m = dList f (List.ofFn m) x := by
  induction n generalizing x with
  | zero => simp [dList]
  | succ n ih =>
    rw [List.ofFn_succ, dList, iteratedFDeriv_succ_apply_left]
    have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      (hf.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n)).differentiableAt
    have h2 : (fun y => iteratedFDeriv ℝ n f y (Fin.tail m)) = dList f (List.ofFn fun i : Fin n => m i.succ) := by
      funext y; exact ih (Fin.tail m) y
    rw [← h2]
    exact (fderiv_continuousMultilinear_apply_const_apply h1 (Fin.tail m) (m 0)).symm

theorem sort_image_succ {k : ℕ} (S : Finset (Fin k)) : (S.image Fin.succ).sort (· ≤ ·) = (S.sort (· ≤ ·)).map Fin.succ := by
  have h1 : ((S.sort (· ≤ ·)).map Fin.succ).Nodup := (S.sort_nodup _).map (Fin.succ_injective k)
  have h2 : ((S.sort (· ≤ ·)).map Fin.succ).toFinset = S.image Fin.succ := by
    ext x; simp
  rw [← h2]
  exact (List.toFinset_sort _ h1).2 ((S.pairwise_sort _).map _ fun a b h => Fin.succ_le_succ_iff.2 h)

theorem sort_insert_zero {k : ℕ} (S : Finset (Fin k)) :
    (insert 0 (S.image Fin.succ)).sort (· ≤ ·) = 0 :: (S.sort (· ≤ ·)).map Fin.succ := by
  rw [Finset.sort_insert (r := (· ≤ ·)) (fun b _ => Fin.zero_le b) (by simp [Fin.succ_ne_zero]), sort_image_succ]

theorem sum_finset_succ {k : ℕ} (F : Finset (Fin (k + 1)) → ℝ) :
    ∑ T, F T = ∑ S : Finset (Fin k), (F (S.image Fin.succ) + F (insert 0 (S.image Fin.succ))) := by
  have h0 : (Finset.univ : Finset (Fin (k + 1))) = insert 0 (Finset.univ.image Fin.succ) := by
    ext x
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ x⟩
    rcases Fin.eq_zero_or_eq_succ x with h | ⟨j, h⟩
    · simp [h]
    · simp [h]
  have h1 : (0 : Fin (k + 1)) ∉ Finset.univ.image (Fin.succ : Fin k → Fin (k + 1)) := by simp
  have h2 : Set.InjOn (fun S : Finset (Fin k) => S.image Fin.succ) ((Finset.univ : Finset (Fin k)).powerset : Set (Finset (Fin k))) :=
    fun a _ b _ h => Finset.image_injective (Fin.succ_injective k) h
  have h3 : (Finset.univ : Finset (Finset (Fin (k + 1)))) = (Finset.univ : Finset (Fin (k + 1))).powerset := Finset.powerset_univ.symm
  rw [h3, h0, Finset.sum_powerset_insert h1, Finset.powerset_image, Finset.sum_image h2, Finset.sum_image h2, Finset.powerset_univ,
    ← Finset.sum_add_distrib]

theorem compl_image_succ {k : ℕ} (S : Finset (Fin k)) : (S.image Fin.succ)ᶜ = insert 0 (Sᶜ.image Fin.succ) := by
  ext x
  rcases Fin.eq_zero_or_eq_succ x with h | ⟨j, h⟩
  · simp [h, Fin.succ_ne_zero]
  · simp [h, Fin.succ_ne_zero, (Fin.succ_injective k).eq_iff]

theorem compl_insert_zero {k : ℕ} (S : Finset (Fin k)) : (insert 0 (S.image Fin.succ))ᶜ = Sᶜ.image Fin.succ := by
  ext x
  rcases Fin.eq_zero_or_eq_succ x with h | ⟨j, h⟩
  · simp [h, Fin.succ_ne_zero]
  · simp [h, Fin.succ_ne_zero, (Fin.succ_injective k).eq_iff]

/-- Leibniz in given directions -/
theorem dList_mul {f h : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (k : ℕ) (m : Fin k → E d) (x : E d) :
    dList (fun y => f y * h y) (List.ofFn m) x =
      ∑ S : Finset (Fin k), dList f ((S.sort (· ≤ ·)).map m) x * dList h ((Sᶜ.sort (· ≤ ·)).map m) x := by
  induction k generalizing x with
  | zero =>
    have h0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    have h1 : (∅ : Finset (Fin 0))ᶜ = ∅ := by decide
    rw [h0, Finset.sum_singleton, h1]
    simp [dList]
  | succ k ih =>
    have e : dList (fun y => f y * h y) (List.ofFn fun i : Fin k => m i.succ) =
        fun y => ∑ S : Finset (Fin k), dList f ((S.sort (· ≤ ·)).map fun i => m i.succ) y * dList h ((Sᶜ.sort (· ≤ ·)).map fun i => m i.succ) y :=
      funext fun y => ih (fun i => m i.succ) y
    have d1 (l) : DifferentiableAt ℝ (dList f l) x := ((contDiff_dList hf l).differentiable (by simp)).differentiableAt
    have d2 (l) : DifferentiableAt ℝ (dList h l) x := ((contDiff_dList hh l).differentiable (by simp)).differentiableAt
    rw [List.ofFn_succ, dList, e]
    beta_reduce
    rw [fderiv_fun_sum (A := fun (S : Finset (Fin k)) y => dList f ((S.sort (· ≤ ·)).map fun i => m i.succ) y *
      dList h ((Sᶜ.sort (· ≤ ·)).map fun i => m i.succ) y) fun S _ => (d1 _).mul (d2 _), sum_finset_succ, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fderiv_fun_mul (d1 _) (d2 _), compl_image_succ, compl_insert_zero, sort_insert_zero, sort_insert_zero, sort_image_succ, sort_image_succ]
    simp only [List.map_cons, List.map_map, dList, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Function.comp_def]
    ring

theorem iteratedFDeriv_orderEmb {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) {k : ℕ} (m : Fin k → E d) (S : Finset (Fin k)) (x : E d) :
    iteratedFDeriv ℝ S.card f x (m ∘ S.orderEmbOfFin rfl) = dList f ((S.sort (· ≤ ·)).map m) x := by
  rw [iteratedFDeriv_eq_dList hf, List.ofFn_eq_map, ← List.map_map, Finset.listMap_orderEmbOfFin_finRange]

theorem quotient_recursion {L L₀ : E d → ℝ} (hL : ContDiff ℝ ∞ L) (hL₀ : ContDiff ℝ ∞ L₀) (hpos : ∀ w, 0 < L₀ w) (k : ℕ) (w : E d) (m : Fin k → E d) :
    L₀ w * iteratedFDeriv ℝ k (fun w => L w / L₀ w - 1) w m = iteratedFDeriv ℝ k (fun w => L w - L₀ w) w m -
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty, iteratedFDeriv ℝ S.card L₀ w (m ∘ S.orderEmbOfFin rfl) *
        iteratedFDeriv ℝ Sᶜ.card (fun w => L w / L₀ w - 1) w (m ∘ Sᶜ.orderEmbOfFin rfl) := by
  set q : E d → ℝ := fun w => L w / L₀ w - 1 with hq
  have hqc : ContDiff ℝ ∞ q := (hL.div hL₀ fun x => (hpos x).ne').sub contDiff_const
  have e : (fun w => L w - L₀ w) = fun y => L₀ y * q y := by
    funext y
    have := (hpos y).ne'
    simp only [hq]; field_simp
  have h0 : (Finset.univ : Finset (Finset (Fin k))).filter (fun S => ¬ S.Nonempty) = {∅} := by
    ext S; simp [Finset.not_nonempty_iff_eq_empty]
  rw [e, iteratedFDeriv_eq_dList (hL₀.mul hqc), dList_mul hL₀ hqc, ← Finset.sum_filter_add_sum_filter_not Finset.univ Finset.Nonempty, h0,
    Finset.sum_singleton]
  simp only [iteratedFDeriv_orderEmb hL₀, iteratedFDeriv_orderEmb hqc, Finset.sort_empty, List.map_nil, Finset.compl_empty, dList]
  rw [Fin.sort_univ, ← List.ofFn_eq_map, iteratedFDeriv_eq_dList hqc]
  ring
end SGF.Arr
