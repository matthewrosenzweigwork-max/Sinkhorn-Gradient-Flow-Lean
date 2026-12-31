module
public import SinkhornGradientFlow.Independent.Endpoint
public import SinkhornGradientFlow.Independent.GridLattice

/-! # One more path changes the expected number of paths below a level by at most one

N244, (sc:CDF) for the bridges (manuscript l. 11276–11290; the grid argument is l. 11334–11378) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l k : ℕ}

/-- the number of paths that are at most `r` at the interior time `j0` -/
def cnt (r : ℝ) (j0 : Fin (k + 1)) (ξ : Fin l → Fin (k + 1) → ℝ) : ℝ := ∑ i, if ξ i j0 ≤ r then 1 else 0

theorem cnt_nonneg (r : ℝ) (j0 : Fin (k + 1)) (ξ : Fin l → Fin (k + 1) → ℝ) : 0 ≤ cnt r j0 ξ :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem cnt_le (r : ℝ) (j0 : Fin (k + 1)) (ξ : Fin l → Fin (k + 1) → ℝ) : cnt r j0 ξ ≤ l := by
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num).trans ?_
  simp

theorem measurable_cnt (r : ℝ) (j0 : Fin (k + 1)) : Measurable (cnt (l := l) r j0) := by
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (((measurable_pi_apply j0).comp (measurable_pi_apply i))) measurable_const

theorem antitone_cnt (r : ℝ) (j0 : Fin (k + 1)) : Antitone (cnt (l := l) r j0) := by
  intro ξ ζ h
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with a b <;> norm_num
  exact b ((h i j0).trans a)

theorem cnt_insertNth (r : ℝ) (j0 : Fin (k + 1)) (p : Fin (l + 1)) (η : Fin (k + 1) → ℝ)
    (ξ : Fin l → Fin (k + 1) → ℝ) :
    cnt r j0 (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) = (if η j0 ≤ r then 1 else 0) + cnt r j0 ξ := by
  rw [cnt, Fin.sum_univ_succAbove _ p]
  simp [cnt]

theorem gridWeight_insertNth (D : ℝ → ℝ → ℝ) (θ : ℝ) (t : Fin (k + 3) → ℝ) (X Y : Fin (l + 1) → ℝ) (p : Fin (l + 1))
    (η : Fin (k + 1) → ℝ) (ξ : Fin l → Fin (k + 1) → ℝ) :
    gridWeight D θ t X Y (p.insertNth η ξ) =
      pathWeight D θ t (Y p) (X p) η * gridWeight D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) ξ := by
  rw [gridWeight, Fin.prod_univ_succAbove _ p]
  simp [gridWeight]

/-- two decreasing functions are positively correlated -/
theorem lintegral_antitone_antitone {n m : ℕ} {φ T F : (Fin n → Fin m → ℝ) → ℝ≥0∞} (mφ : Measurable φ)
    (mT : Measurable T) (mF : Measurable F) (hφ : ∀ x y, φ x * φ y ≤ φ (x ⊓ y) * φ (x ⊔ y)) (hT : Antitone T)
    (hF : Antitone F) : (∫⁻ x, φ x * F x) * (∫⁻ x, φ x * T x) ≤ (∫⁻ x, φ x * (F x * T x)) * ∫⁻ x, φ x := by
  refine fourFunctions_array m n _ _ _ _ (mφ.mul mF) (mφ.mul mT) (mφ.mul (mF.mul mT)) mφ fun x y => ?_
  calc φ x * F x * (φ y * T y) = (φ x * φ y) * (F x * T y) := by ring
    _ ≤ (φ (x ⊓ y) * φ (x ⊔ y)) * (F (x ⊓ y) * T (x ⊓ y)) :=
        mul_le_mul' (hφ x y) (mul_le_mul' (hF inf_le_left) (hT inf_le_right))
    _ = φ (x ⊓ y) * (F (x ⊓ y) * T (x ⊓ y)) * φ (x ⊔ y) := by ring

section mesh
variable {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {t : Fin (k + 3) → I}
  (ht : StrictMono t) (h0 : t 0 = 0) (h1 : t (Fin.last _) = 1) {X Y : Fin (l + 1) → ℝ} (hX : StrictMono X)
  (hY : StrictMono Y)

include hD ht in
/-- the total weight of one more path, with the inserted path integrated first -/
theorem meshZ_insertNth (p : Fin (l + 1)) (B : (Fin l → Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → Prop)
    [∀ ξ η, Decidable (B ξ η)]
    (mB : MeasurableSet {z : (Fin l → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) | B z.1 z.2})
    (hB : ∀ ξ η, (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) ∈ orderedArrays (l + 1) k ↔
      ξ ∈ orderedArrays l k ∧ B ξ η)
    {H : (Fin (l + 1) → Fin (k + 1) → ℝ) → ℝ≥0∞} (mH : Measurable H) :
    meshZ D θ t X Y H = ∫⁻ ξ, meshDens D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) ξ *
      ∫⁻ η, (if B ξ η then ENNReal.ofReal (pathWeight D θ (realMesh t) (Y p) (X p) η) else 0) *
        H (p.insertNth η ξ) := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (l + 1) => (volume : Measure (Fin (k + 1) → ℝ))) p).symm
  have m : Measurable fun z => meshDens D θ t X Y z * H z := (measurable_meshDens hD.continuousOn X Y).mul mH
  have me : Measurable fun a => meshDens D θ t X Y ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (l + 1) => Fin (k + 1) → ℝ) p).symm a) * H ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (l + 1) => Fin (k + 1) → ℝ) p).symm a) := m.comp e.measurable
  rw [meshZ, volume_pi, ← e.lintegral_comp m, lintegral_prod_symm _ me.aemeasurable, ← volume_pi]
  refine lintegral_congr fun ξ => ?_
  have mI : Measurable fun η : Fin (k + 1) → ℝ => (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) :=
    e.measurable.comp (measurable_id.prodMk measurable_const)
  have mw : Measurable fun η => (if B ξ η then ENNReal.ofReal (pathWeight D θ (realMesh t) (Y p) (X p) η) else 0) *
      H (p.insertNth η ξ) := by
    refine Measurable.mul (Measurable.ite ?_ (continuous_pathWeight hD.continuousOn _ _).measurable.ennreal_ofReal
      measurable_const) (mH.comp mI)
    exact measurable_prodMk_left (x := ξ) mB
  rw [← lintegral_const_mul _ mw]
  refine lintegral_congr fun η => ?_
  change meshDens D θ t X Y (p.insertNth η ξ) * H (p.insertNth η ξ) = _
  have mt := strictMono_realMesh ht
  have w0 : 0 ≤ pathWeight D θ (realMesh t) (Y p) (X p) η := by
    have := gridWeight_pos D θ mt (fun _ : Fin 1 => X p) (fun _ => Y p) fun _ => η
    simpa [gridWeight] using this.le
  rw [← mul_assoc]
  congr 1
  unfold meshDens
  by_cases h : ξ ∈ orderedArrays l k
  · by_cases h' : B ξ η
    · rw [ite_eq_left ((hB ξ η).2 ⟨h, h'⟩), ite_eq_left h, ite_eq_left h', gridWeight_insertNth,
        ENNReal.ofReal_mul w0, mul_comm]
    · rw [ite_eq_right fun c => h' ((hB ξ η).1 c).2, ite_eq_right h', mul_zero]
  · rw [ite_eq_right fun c => h ((hB ξ η).1 c).1, ite_eq_right h, zero_mul]

include hD hθ ht h0 h1 hX hY

/-- the expected number with one more path, from below and from above -/
theorem meshE_insert (r : ℝ) (j0 : Fin (k + 1)) :
    meshE D θ t (X ∘ (Fin.last l).succAbove) (Y ∘ (Fin.last l).succAbove) (cnt r j0) ≤ meshE D θ t X Y (cnt r j0) ∧
      meshE D θ t X Y (cnt r j0) ≤ meshE D θ t (X ∘ (0 : Fin (l + 1)).succAbove) (Y ∘ (0 : Fin (l + 1)).succAbove)
        (cnt r j0) + 1 := by
  classical
  have mt := strictMono_realMesh ht
  set N : ∀ n : ℕ, (Fin n → Fin (k + 1) → ℝ) → ℝ≥0∞ := fun n ξ => ENNReal.ofReal (cnt r j0 ξ) with hN
  have mN (n : ℕ) : Measurable (N n) := (measurable_cnt r j0).ennreal_ofReal
  have aN (n : ℕ) : Antitone (N n) := fun a b h => ENNReal.ofReal_le_ofReal (antitone_cnt r j0 h)
  have sub (p : Fin (l + 1)) : StrictMono (X ∘ p.succAbove) ∧ StrictMono (Y ∘ p.succAbove) :=
    ⟨hX.comp (Fin.strictMono_succAbove p), hY.comp (Fin.strictMono_succAbove p)⟩
  -- the number with one more path
  have split (p : Fin (l + 1)) (η : Fin (k + 1) → ℝ) (ξ : Fin l → Fin (k + 1) → ℝ) :
      N (l + 1) (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) = ENNReal.ofReal (if η j0 ≤ r then 1 else 0) + N l ξ := by
    simp only [hN, cnt_insertNth]
    exact ENNReal.ofReal_add (by split_ifs <;> norm_num) (cnt_nonneg _ _ _)
  have split_ge (p : Fin (l + 1)) (η ξ) : N l ξ ≤ N (l + 1) (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) := by
    rw [split]
    exact le_add_self
  have split_le (p : Fin (l + 1)) (η ξ) :
      N (l + 1) (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) ≤ 1 + N l ξ := by
    rw [split]
    refine add_le_add (ENNReal.ofReal_le_one.2 ?_) le_rfl
    split_ifs <;> norm_num
  -- the general facts on one side
  have side (p : Fin (l + 1)) (B : (Fin l → Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → Prop)
      (mB : MeasurableSet {z : (Fin l → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) | B z.1 z.2})
      (hB : ∀ ξ η, (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) ∈ orderedArrays (l + 1) k ↔
        ξ ∈ orderedArrays l k ∧ B ξ η) :
      ∃ G : (Fin l → Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable G ∧
        (∀ ξ, G ξ = ∫⁻ η, if B ξ η then ENNReal.ofReal (pathWeight D θ (realMesh t) (Y p) (X p) η) else 0) ∧
        meshZ D θ t X Y 1 = ∫⁻ ξ, meshDens D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) ξ * G ξ ∧
        (∫⁻ ξ, meshDens D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) ξ * (N l ξ * G ξ)) ≤ meshZ D θ t X Y (N (l + 1)) ∧
        meshZ D θ t X Y (N (l + 1)) ≤ meshZ D θ t X Y 1 +
          ∫⁻ ξ, meshDens D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) ξ * (N l ξ * G ξ) := by
    have mW : Measurable fun z : (Fin l → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) =>
        if B z.1 z.2 then ENNReal.ofReal (pathWeight D θ (realMesh t) (Y p) (X p) z.2) else 0 :=
      Measurable.ite mB ((continuous_pathWeight hD.continuousOn _ _).measurable.comp measurable_snd).ennreal_ofReal
        measurable_const
    set G : (Fin l → Fin (k + 1) → ℝ) → ℝ≥0∞ := fun ξ =>
      ∫⁻ η, if B ξ η then ENNReal.ofReal (pathWeight D θ (realMesh t) (Y p) (X p) η) else 0 with hG
    have mG : Measurable G := mW.lintegral_prod_right'
    have mφ := measurable_meshDens (θ := θ) (t := t) hD.continuousOn (X ∘ p.succAbove) (Y ∘ p.succAbove)
    have Z : meshZ D θ t X Y 1 = ∫⁻ ξ, meshDens D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) ξ * G ξ := by
      rw [meshZ_insertNth hD ht p B mB hB (H := 1) measurable_const]
      simp only [Pi.one_apply, mul_one, hG]
    have inner (ξ : Fin l → Fin (k + 1) → ℝ) (c : ℝ≥0∞) :
        (∫⁻ η, (if B ξ η then ENNReal.ofReal (pathWeight D θ (realMesh t) (Y p) (X p) η) else 0) * c) = G ξ * c := by
      have m : Measurable fun η => if B ξ η then ENNReal.ofReal (pathWeight D θ (realMesh t) (Y p) (X p) η) else 0 :=
        mW.comp measurable_prodMk_left
      exact lintegral_mul_const c m
    refine ⟨G, mG, fun ξ => rfl, Z, ?_, ?_⟩
    · rw [meshZ_insertNth hD ht p B mB hB (mN _)]
      refine lintegral_mono fun ξ => mul_le_mul_right ?_ _
      rw [mul_comm, ← inner]
      exact lintegral_mono fun η => mul_le_mul_right (split_ge p η ξ) _
    · have m1 : Measurable fun ξ => meshDens D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) ξ * G ξ := mφ.mul mG
      rw [meshZ_insertNth hD ht p B mB hB (mN _), Z, ← lintegral_add_left m1]
      refine lintegral_mono fun ξ => ?_
      have h : (∫⁻ η, (if B ξ η then ENNReal.ofReal (pathWeight D θ (realMesh t) (Y p) (X p) η) else 0) *
          N (l + 1) (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ)) ≤ G ξ * (1 + N l ξ) := by
        rw [← inner]
        exact lintegral_mono fun η => mul_le_mul_right (split_le p η ξ) _
      refine (mul_le_mul_right h _).trans_eq ?_
      ring
  -- finiteness
  have top := meshZ_one_ne_top (θ := θ) hD ht h0 h1 hX hY hθ
  have d := meshZ_one_toReal_pos (θ := θ) hD ht h0 h1 hX hY hθ
  have ntop : meshZ D θ t X Y (N (l + 1)) ≠ ⊤ := by
    have m := measurable_meshDens (θ := θ) (t := t) hD.continuousOn X Y
    have le : meshZ D θ t X Y (N (l + 1)) ≤ meshZ D θ t X Y 1 * ENNReal.ofReal (l + 1 : ℕ) := by
      simp only [meshZ, Pi.one_apply, mul_one]
      rw [← lintegral_mul_const _ m]
      exact lintegral_mono fun ξ => mul_le_mul_right (ENNReal.ofReal_le_ofReal (cnt_le r j0 ξ)) _
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top top ENNReal.ofReal_ne_top) le
  have small (p : Fin (l + 1)) : meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) (N l) ≠ ⊤ ∧
      meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) 1 ≠ ⊤ ∧
      0 < (meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) 1).toReal := by
    have t1 := meshZ_one_ne_top (θ := θ) hD ht h0 h1 (sub p).1 (sub p).2 hθ
    have m := measurable_meshDens (θ := θ) (t := t) hD.continuousOn (X ∘ p.succAbove) (Y ∘ p.succAbove)
    refine ⟨?_, t1, meshZ_one_toReal_pos (θ := θ) hD ht h0 h1 (sub p).1 (sub p).2 hθ⟩
    have le : meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) (N l) ≤
        meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) 1 * ENNReal.ofReal l := by
      simp only [meshZ, Pi.one_apply, mul_one]
      rw [← lintegral_mul_const _ m]
      exact lintegral_mono fun ξ => mul_le_mul_right (ENNReal.ofReal_le_ofReal (cnt_le r j0 ξ)) _
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top t1 ENNReal.ofReal_ne_top) le
  constructor
  · -- the new path above all others
    set p := Fin.last l with hp
    set B : (Fin l → Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → Prop := fun ξ η => ∀ j i, ξ i j < η j with hBd
    have mB : MeasurableSet {z : (Fin l → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) | B z.1 z.2} := by
      simp only [hBd, ofPred_forall]
      refine .iInter fun j => .iInter fun i => measurableSet_lt ?_ ((measurable_pi_apply j).comp measurable_snd)
      exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
    have hB (ξ : Fin l → Fin (k + 1) → ℝ) (η) : (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) ∈
        orderedArrays (l + 1) k ↔ ξ ∈ orderedArrays l k ∧ B ξ η := by
      have e (j) : (fun i => (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) i j) =
          Fin.snoc (α := fun _ => ℝ) (fun i => ξ i j) (η j) := by
        rw [hp, Fin.insertNth_last']
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      change (∀ j, StrictMono fun i => (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) i j) ↔ _
      simp only [e, strictMono_snoc_iff, forall_and]
      rfl
    obtain ⟨G, mG, Ge, Z, low, -⟩ := side p B mB hB
    have aG : Antitone G := fun a b h => by
      rw [Ge, Ge]
      refine lintegral_mono fun η => ?_
      by_cases c : B b η
      · rw [ite_eq_left c, ite_eq_left (show B a η from fun j i => (h i j).trans_lt (c j i))]
      · rw [ite_eq_right c]
        exact zero_le
    have mφ := measurable_meshDens (θ := θ) (t := t) hD.continuousOn (X ∘ p.succAbove) (Y ∘ p.succAbove)
    have cor := lintegral_antitone_antitone mφ mG (mN l) (fun x y => meshDens_supermodular ht _ _ x y) aG (aN l)
    have Z0 : meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) 1 =
        ∫⁻ ξ, meshDens D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) ξ := by simp only [meshZ, Pi.one_apply, mul_one]
    rw [← Z, ← Z0] at cor
    have key : meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) (N l) * meshZ D θ t X Y 1 ≤
        meshZ D θ t X Y (N (l + 1)) * meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) 1 :=
      cor.trans (mul_le_mul_left low _)
    change (meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) (N l)).toReal /
        (meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) 1).toReal ≤
      (meshZ D θ t X Y (N (l + 1))).toReal / (meshZ D θ t X Y 1).toReal
    rw [div_le_div_iff₀ (small p).2.2 d, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ntop (small p).2.1) key
  · -- the new path below all others
    set p : Fin (l + 1) := 0 with hp
    set B : (Fin l → Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → Prop := fun ξ η => ∀ j i, η j < ξ i j with hBd
    have mB : MeasurableSet {z : (Fin l → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) | B z.1 z.2} := by
      simp only [hBd, ofPred_forall]
      refine .iInter fun j => .iInter fun i => measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) ?_
      exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
    have hB (ξ : Fin l → Fin (k + 1) → ℝ) (η) : (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) ∈
        orderedArrays (l + 1) k ↔ ξ ∈ orderedArrays l k ∧ B ξ η := by
      have e (j) : (fun i => (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) i j) =
          Fin.cons (α := fun _ => ℝ) (η j) (fun i => ξ i j) := by
        rw [hp, Fin.insertNth_zero']
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      change (∀ j, StrictMono fun i => (p.insertNth η ξ : Fin (l + 1) → Fin (k + 1) → ℝ) i j) ↔ _
      simp only [e, strictMono_cons_iff, forall_and]
      exact and_comm
    obtain ⟨G, mG, Ge, Z, -, up⟩ := side p B mB hB
    have aG : Monotone G := fun a b h => by
      rw [Ge, Ge]
      refine lintegral_mono fun η => ?_
      by_cases c : B a η
      · rw [ite_eq_left c, ite_eq_left (show B b η from fun j i => (c j i).trans_le (h i j))]
      · rw [ite_eq_right c]
        exact zero_le
    have mφ := measurable_meshDens (θ := θ) (t := t) hD.continuousOn (X ∘ p.succAbove) (Y ∘ p.succAbove)
    have cor := tilt_antitone mφ mG (mN l) (fun x y => meshDens_supermodular ht _ _ x y) aG (aN l)
    have Z0 : meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) 1 =
        ∫⁻ ξ, meshDens D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) ξ := by simp only [meshZ, Pi.one_apply, mul_one]
    rw [← Z, ← Z0] at cor
    simp only [mul_comm (G _)] at cor
    set A := ∫⁻ ξ, meshDens D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) ξ * (N l ξ * G ξ) with hA
    have At : A ≠ ⊤ := by
      have m : A * meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) 1 ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top (small p).1 top) cor
      intro h
      refine m (by rw [h, ENNReal.top_mul]; exact (ENNReal.toReal_pos_iff.1 (small p).2.2).1.ne')
    have a1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top, At⟩) up
    have a2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (small p).1 top) cor
    rw [ENNReal.toReal_add top At] at a1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at a2
    change (meshZ D θ t X Y (N (l + 1))).toReal / (meshZ D θ t X Y 1).toReal ≤
      (meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) (N l)).toReal /
        (meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) 1).toReal + 1
    rw [div_le_iff₀ d, add_mul, one_mul, div_mul_eq_mul_div]
    have : A.toReal ≤ (meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) (N l)).toReal *
        (meshZ D θ t X Y 1).toReal / (meshZ D θ t (X ∘ p.succAbove) (Y ∘ p.succAbove) 1).toReal :=
      (le_div_iff₀ (small p).2.2).2 a2
    linarith

end mesh

/-- the distribution function of `countLaw` -/
theorem countLaw_real_Iic {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y : Fin l → ℝ} (hX : StrictMono X)
    (hY : StrictMono Y) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (τ : I) (r : ℝ) :
    (countLaw D θ X Y τ).real (Iic r) = ∑ i, (tiltedLaw D θ X Y).real {w | pathAt X Y w τ i ≤ r} := by
  have := isProbabilityMeasure_tiltedLaw hD hX hY hθ
  have m (i : Fin l) : Measurable fun w : Fin l → C(I, ℝ) => pathAt X Y w τ i :=
    (continuous_pathAt_paths X Y τ i).measurable
  simp only [countLaw, measureReal_def, FunLike.coe_sum, Finset.sum_apply, Measure.map_apply (m _) measurableSet_Iic]
  exact ENNReal.toReal_sum fun i _ => measure_ne_top _ _

/-- **N244, (sc:CDF), l. 11276-11290**: `0 ≤ F_τ(r) ≤ 1` -/
theorem count_difference {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y : Fin l → ℝ}
    {X' Y' : Fin (l + 1) → ℝ} (h : IsInsertion X Y X' Y') {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (τ : I) (r : ℝ) :
    0 ≤ (countLaw D θ X' Y' τ).real (Iic r) - (countLaw D θ X Y τ).real (Iic r) ∧
      (countLaw D θ X' Y' τ).real (Iic r) - (countLaw D θ X Y τ).real (Iic r) ≤ 1 := by
  classical
  obtain ⟨hX, hY⟩ := h.strictMono
  obtain ⟨hX', hY', ⟨a, ea⟩, b, eb⟩ := h
  rw [countLaw_real_Iic hD hX' hY' hθ, countLaw_real_Iic hD hX hY hθ]
  have := isProbabilityMeasure_tiltedLaw hD hX hY hθ
  have := isProbabilityMeasure_tiltedLaw hD hX' hY' hθ
  -- the times where the positions are not random
  have fixed (τ : I) (U : Fin l → ℝ) (U' : Fin (l + 1) → ℝ) (c : Fin (l + 1)) (eU : U = U' ∘ c.succAbove)
      (e : ∀ᵐ w ∂freeLaw l, ∀ i, pathAt X Y w τ i = U i)
      (e' : ∀ᵐ w ∂freeLaw (l + 1), ∀ i, pathAt X' Y' w τ i = U' i) :
      0 ≤ (∑ i, (tiltedLaw D θ X' Y').real {w | pathAt X' Y' w τ i ≤ r}) -
          ∑ i, (tiltedLaw D θ X Y).real {w | pathAt X Y w τ i ≤ r} ∧
        (∑ i, (tiltedLaw D θ X' Y').real {w | pathAt X' Y' w τ i ≤ r}) -
          ∑ i, (tiltedLaw D θ X Y).real {w | pathAt X Y w τ i ≤ r} ≤ 1 := by
    have val : ∀ {n : ℕ} (Z Z' : Fin n → ℝ) [IsProbabilityMeasure (tiltedLaw D θ Z Z')] (V : Fin n → ℝ),
        (∀ᵐ w ∂freeLaw n, ∀ i, pathAt Z Z' w τ i = V i) → ∀ i,
          (tiltedLaw D θ Z Z').real {w | pathAt Z Z' w τ i ≤ r} = if V i ≤ r then 1 else 0 := by
      intro n Z Z' _ V hV i
      have ae : ∀ᵐ w ∂tiltedLaw D θ Z Z', ∀ i, pathAt Z Z' w τ i = V i :=
        (tiltedLaw_absolutelyContinuous D θ Z Z').ae_le hV
      split_ifs with c
      · have : ∀ᵐ w ∂tiltedLaw D θ Z Z', pathAt Z Z' w τ i ≤ r := ae.mono fun w hw => (hw i).le.trans c
        rw [measureReal_def, measure_congr (t := univ) (eventuallyEqSet_univ.2 this), measure_univ, ENNReal.toReal_one]
      · have : ∀ᵐ w ∂tiltedLaw D θ Z Z', ¬ pathAt Z Z' w τ i ≤ r := ae.mono fun w hw h => c ((hw i).ge.trans h)
        have z : tiltedLaw D θ Z Z' {w | pathAt Z Z' w τ i ≤ r} = 0 := measure_eq_zero_iff_ae_notMem.2 this
        rw [measureReal_def, z, ENNReal.toReal_zero]
    simp only [val X' Y' U' e', val X Y U e]
    rw [Fin.sum_univ_succAbove _ c]
    simp only [eU, Function.comp]
    rw [add_sub_cancel_right]
    split_ifs <;> norm_num
  by_cases z : τ = 0
  · subst z
    exact fixed 0 Y Y' b eb (ae_pathAt_zero X Y) (ae_pathAt_zero X' Y')
  by_cases o : τ = 1
  · subst o
    exact fixed 1 X X' a ea (ae_pathAt_one X Y) (ae_pathAt_one X' Y')
  have hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne τ.2.1 fun h => z (Subtype.ext h.symm), lt_of_le_of_ne τ.2.2 fun h => o (Subtype.ext h)⟩
  obtain ⟨t, ht, h0, h1, hmesh, hmid⟩ := exists_split_mesh hτ
  set j0 : ∀ n : ℕ, Fin (2 * n + 1) := fun n => ⟨n, by lia⟩ with hj0
  have lim {n' : ℕ} (Z Z' : Fin n' → ℝ) (hZ : StrictMono Z) (hZ' : StrictMono Z') :
      Tendsto (fun n => meshE D θ (t n) Z Z' (cnt r (j0 n))) atTop
        (𝓝 (∑ i, (tiltedLaw D θ Z Z').real {w | pathAt Z Z' w τ i ≤ r})) := by
    have := isProbabilityMeasure_tiltedLaw hD hZ hZ' hθ
    have mS (i : Fin n') : MeasurableSet {w : Fin n' → C(I, ℝ) | pathAt Z Z' w τ i ≤ r} :=
      measurableSet_le (continuous_pathAt_paths Z Z' τ i).measurable measurable_const
    set f : (Fin n' → C(I, ℝ)) → ℝ := fun w =>
      ∑ i, {w : Fin n' → C(I, ℝ) | pathAt Z Z' w τ i ≤ r}.indicator 1 w with hf
    have mf : Measurable f := Finset.measurable_sum _ fun i _ => measurable_const.indicator (mS i)
    have bf (w) : |f w| ≤ n' := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _)]
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
      exact indicator_le_self' (fun _ _ => zero_le_one) w
    have h := mesh_limit hD hZ hZ' hθ (m := fun n => 2 * n + 2) ht h0 h1 hmesh mf bf
    have v : ∫ w, f w ∂tiltedLaw D θ Z Z' = ∑ i, (tiltedLaw D θ Z Z').real {w | pathAt Z Z' w τ i ≤ r} := by
      refine (integral_finsetSum _ fun i _ => ?_).trans
        (Finset.sum_congr rfl fun i _ => integral_indicator_one (mS i))
      exact (integrable_const (1 : ℝ)).indicator (mS i)
    rw [v] at h
    refine h.congr fun n => ?_
    have e (w : Fin n' → C(I, ℝ)) : f w = cnt r (j0 n) (posAt (t n) Z Z' w) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply, posAt, hj0, hmid]
    simp only [e]
    exact mesh_ratio (k := 2 * n) (θ := θ) hD (ht n) (h0 n) (h1 n) hZ hZ' (measurable_cnt r (j0 n)) (cnt_nonneg r (j0 n))
  -- the removed entries lie between the first and the last one
  have below (V : Fin (l + 1) → ℝ) (hV : StrictMono V) (c : Fin (l + 1)) : V ∘ (Fin.last l).succAbove ≤ V ∘ c.succAbove := by
    intro m
    refine hV.monotone ?_
    rw [Fin.succAbove_last]
    unfold Fin.succAbove
    split_ifs
    · exact le_rfl
    · exact Fin.castSucc_lt_succ.le
  have above (V : Fin (l + 1) → ℝ) (hV : StrictMono V) (c : Fin (l + 1)) :
      V ∘ c.succAbove ≤ V ∘ (0 : Fin (l + 1)).succAbove := by
    intro m
    refine hV.monotone ?_
    rw [Fin.succAbove_zero]
    unfold Fin.succAbove
    split_ifs
    · exact Fin.castSucc_lt_succ.le
    · exact le_rfl
  have sub (V : Fin (l + 1) → ℝ) (hV : StrictMono V) (c : Fin (l + 1)) : StrictMono (V ∘ c.succAbove) :=
    hV.comp (Fin.strictMono_succAbove c)
  have cmp (n : ℕ) (U V U₂ V₂ : Fin l → ℝ) (hU : StrictMono U) (hV : StrictMono V) (hU₂ : StrictMono U₂)
      (hV₂ : StrictMono V₂) (l1 : U ≤ U₂) (l2 : V ≤ V₂) :
      meshE D θ (t n) U₂ V₂ (cnt r (j0 n)) ≤ meshE D θ (t n) U V (cnt r (j0 n)) := by
    have pos : (0 : ℝ) < l + 1 := by positivity
    have scale (Z Z' : Fin l → ℝ) : meshE D θ (t n) Z Z' (fun ξ => cnt r (j0 n) ξ / (l + 1)) =
        meshE D θ (t n) Z Z' (cnt r (j0 n)) / (l + 1) := by
      have e : (meshZ D θ (t n) Z Z' fun ξ => ENNReal.ofReal (cnt r (j0 n) ξ / (l + 1))) =
          (meshZ D θ (t n) Z Z' fun ξ => ENNReal.ofReal (cnt r (j0 n) ξ)) * ENNReal.ofReal (l + 1 : ℝ)⁻¹ := by
        have m : Measurable fun ξ => meshDens D θ (t n) Z Z' ξ * ENNReal.ofReal (cnt r (j0 n) ξ) :=
          (measurable_meshDens hD.continuousOn Z Z').mul (measurable_cnt r (j0 n)).ennreal_ofReal
        rw [meshZ, meshZ, ← lintegral_mul_const _ m]
        refine lintegral_congr fun ξ => ?_
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (cnt_nonneg _ _ _), mul_assoc]
      rw [meshE, meshE, e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 pos.le)]
      ring
    have le1 (ξ : Fin l → Fin (2 * n + 1) → ℝ) : cnt r (j0 n) ξ / (l + 1) ≤ 1 :=
      (div_le_one pos).2 ((cnt_le _ _ _).trans (le_add_of_nonneg_right zero_le_one))
    have h := (meshE_endpoint (k := 2 * n) hD hθ (ht n) (h0 n) (h1 n) hU hV hU₂ hV₂ l1 l2
      ((measurable_cnt r (j0 n)).div_const _) le1).2 fun a b h =>
        div_le_div_of_nonneg_right (antitone_cnt r (j0 n) h) pos.le
    rw [scale, scale] at h
    exact (div_le_div_iff_of_pos_right pos).1 h
  have both (n : ℕ) : meshE D θ (t n) X Y (cnt r (j0 n)) ≤ meshE D θ (t n) X' Y' (cnt r (j0 n)) ∧
      meshE D θ (t n) X' Y' (cnt r (j0 n)) ≤ meshE D θ (t n) X Y (cnt r (j0 n)) + 1 := by
    have ins := meshE_insert (k := 2 * n) hD hθ (ht n) (h0 n) (h1 n) hX' hY' r (j0 n)
    constructor
    · refine le_trans ?_ ins.1
      exact cmp n _ _ X Y (sub X' hX' _) (sub Y' hY' _) hX hY (ea ▸ below X' hX' a) (eb ▸ below Y' hY' b)
    · refine ins.2.trans (add_le_add ?_ le_rfl)
      exact cmp n X Y _ _ hX hY (sub X' hX' _) (sub Y' hY' _) (ea ▸ above X' hX' a) (eb ▸ above Y' hY' b)
  have L := lim X Y hX hY
  have L' := lim X' Y' hX' hY'
  have low := le_of_tendsto_of_tendsto' L L' fun n => (both n).1
  have up := le_of_tendsto_of_tendsto' L' (L.add_const 1) fun n => (both n).2
  exact ⟨sub_nonneg.2 low, by linarith⟩

end SGF.BridgeText
