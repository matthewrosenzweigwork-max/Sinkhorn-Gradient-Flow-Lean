module
public import SinkhornGradientFlow.Independent.ChangeClass
public import SinkhornGradientFlow.Independent.ChangeTaylor
public import SinkhornGradientFlow.Independent.ExpansionPartial

/-!
# Lemma C.3: vanishing of the derivative in the block coordinates
-/

@[expose] public section
open MeasureTheory Filter Topology Set Metric Asymptotics
open scoped ContDiff Nat RealInnerProductSpace ENNReal
open Finset (range)
noncomputable section
namespace SGF.Change

open SGF.Bnd SGF.Partial

/-- a line composed with a function smooth on an open set -/
lemma norm_iteratedDeriv_line_on {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {f : B → C} {s : Set B} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (c g : B) (n : ℕ) {a : ℝ} (ha : c + a • g ∈ s) :
    ‖iteratedDeriv n (fun a => f (c + a • g)) a‖ ≤ ‖iteratedFDeriv ℝ n f (c + a • g)‖ * ‖g‖ ^ n := by
  set L : ℝ →L[ℝ] B := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g with hL
  have eL : ∀ b : ℝ, L b = b • g := fun b => by simp [hL]
  set F : B → C := fun b => f (c + b) with hF
  have os : IsOpen ((fun b => c + b) ⁻¹' s) := hs.preimage (by fun_prop)
  have cF : ContDiffOn ℝ ∞ F ((fun b => c + b) ⁻¹' s) :=
    hf.comp (contDiffOn_const.add contDiffOn_id) fun b hb => hb
  have pre : IsOpen (L ⁻¹' ((fun b => c + b) ⁻¹' s)) := os.preimage L.continuous
  have m : L a ∈ (fun b => c + b) ⁻¹' s := by rw [mem_preimage, eL]; exact ha
  have cr := L.iteratedFDerivWithin_comp_right cF os.uniqueDiffOn pre.uniqueDiffOn m (i := n)
    (WithTop.coe_le_coe.2 le_top)
  rw [iteratedFDerivWithin_of_isOpen n pre m, iteratedFDerivWithin_of_isOpen n os m] at cr
  have e : (fun a : ℝ => f (c + a • g)) = F ∘ L := by
    funext b; simp [hF, eL]
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, e, cr, iteratedFDeriv_comp_add_left, eL]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hL,
    ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul]

variable {κ : Type} [Fintype κ]

/-- the projection on the block coordinates -/
def Pb : Hk κ →L[ℝ] Hk κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (Sum.elim (fun i => z (.inl i)) fun _ => 0)
      map_add' := fun x y => by
        ext (i | i) <;> simp
      map_smul' := fun c x => by
        ext (i | i) <;> simp }

@[simp] lemma Pb_inl (z : Hk κ) (i : κ) : Pb z (.inl i) = z (.inl i) := rfl
@[simp] lemma Pb_inr (z : Hk κ) (u : Unit) : Pb z (.inr u) = 0 := rfl

lemma Pb_Pb (z : Hk κ) : Pb (Pb z) = Pb z := by
  ext (i | i) <;> simp

lemma bk_Pb (z : Hk κ) : bk (Pb z) = bk z := rfl
lemma lc_Pb (z : Hk κ) : lc (Pb z) = 0 := rfl

lemma bk_sub_Pb (z : Hk κ) : bk (z - Pb z) = 0 := by
  ext i; simp [bk]

lemma norm_Pb (z : Hk κ) : ‖Pb z‖ = ‖bk z‖ := by
  have h := inner_split (Pb z) (Pb z)
  rw [bk_Pb, lc_Pb, mul_zero, add_zero, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma norm_Pb_le (z : Hk κ) : ‖Pb z‖ ≤ ‖z‖ := (norm_Pb z).trans_le (norm_bk_le z)

lemma norm_sub_Pb_le (z : Hk κ) : ‖z - Pb z‖ ≤ ‖z‖ := by
  have h := inner_split (z - Pb z) (z - Pb z)
  have h' := inner_split z z
  have l : lc (z - Pb z) = lc z := by simp [lc]
  rw [bk_sub_Pb, l, inner_zero_left, zero_add, real_inner_self_eq_norm_sq] at h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h'
  nlinarith [norm_nonneg (z - Pb z), norm_nonneg z, sq_nonneg ‖bk z‖]

/-- the observation along the path: the block coordinates are multiplied by `a` -/
def Mx (a : ℝ) : Hk κ →L[ℝ] Hk κ := a • Pb + (ContinuousLinearMap.id ℝ (Hk κ) - Pb)

lemma Mx_apply (a : ℝ) (z : Hk κ) : Mx a z = a • Pb z + (z - Pb z) := rfl

lemma Mx_Pb (a : ℝ) (z : Hk κ) : Mx a (Pb z) = a • Pb z := by
  rw [Mx_apply, Pb_Pb, sub_self, add_zero]

lemma Mx_sub_Pb (a : ℝ) (z : Hk κ) : Mx a (z - Pb z) = z - Pb z := by
  rw [Mx_apply, map_sub, Pb_Pb, sub_self, smul_zero, sub_zero, zero_add]

/-- iterated derivatives of the identity on `[0, 1]` -/
lemma abs_iteratedDeriv_id_le (i : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    |iteratedDeriv i (fun a : ℝ => a) a| ≤ 1 := by
  cases i with
  | zero => rw [iteratedDeriv_zero, abs_of_nonneg ha]; exact ha1
  | succ i =>
    rw [iteratedDeriv_succ', deriv_id'', iteratedDeriv_const]
    split <;> simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The derivative along the path is `O(δ^48)`.** -/
lemma path_bound {D : Set (E × Hk κ)} (hD : IsOpen D) {Δ : E × Hk κ → ℝ}
    (hΔ : ContDiffOn ℝ ∞ Δ D) (X0 Z : E) (hZ : ‖Z‖ ≤ 2) (ξ0 : Hk κ) (hξ : ‖Pb ξ0‖ ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : ∀ a ∈ Icc 0 δ, (X0 + a • Z, Mx a ξ0) ∈ D)
    {Eb : ℕ → ℝ} (hE : ∀ m, ∀ z ∈ D, ‖iteratedFDeriv ℝ m Δ z‖ ≤ Eb m)
    (hO : ∃ r > (0 : ℝ), ∀ ξ ∈ ball ξ0 r,
      (fun a : ℝ => Δ (X0 + a • Z, Mx a ξ)) =O[𝓝[>] 0] fun a => a ^ 48)
    (η : Hk κ) (h1 : ‖Pb η‖ ≤ 1) (h2 : ‖η - Pb η‖ ≤ 1) :
    |fderiv ℝ Δ (X0 + δ • Z, Mx δ ξ0) (0, Mx δ η)|
      ≤ (1 + 2 ^ 48) * 2 ^ 48 * (∑ k ∈ range 49, Eb (k + 1)) * δ ^ 48 := by
  set F : ℝ → ℝ := fun a => fderiv ℝ Δ (X0 + a • Z, Mx a ξ0) (0, Mx a η) with hF
  -- the path is smooth near `0`
  obtain ⟨π, hπ⟩ : ∃ π : ℝ × Hk κ → E × Hk κ, ∀ y, π y = (X0 + y.1 • Z, Mx y.1 y.2) :=
    ⟨_, fun _ => rfl⟩
  have cπ : ContDiff ℝ ∞ π := by
    have c1 : ContDiff ℝ ∞ fun y : ℝ × Hk κ => y.1 • Z :=
      contDiff_fst.smul (contDiff_const (c := Z))
    have c2 : ContDiff ℝ ∞ fun y : ℝ × Hk κ => (Mx y.1 : Hk κ →L[ℝ] Hk κ) := by
      have h : ContDiff ℝ ∞ fun y : ℝ × Hk κ => y.1 • (Pb : Hk κ →L[ℝ] Hk κ) :=
        contDiff_fst.smul (contDiff_const (c := (Pb : Hk κ →L[ℝ] Hk κ)))
      exact h.add contDiff_const
    have e : π = fun y => (X0 + y.1 • Z, Mx y.1 y.2) := funext hπ
    rw [e]
    exact ((contDiff_const (c := X0)).add c1).prodMk (c2.clm_apply contDiff_snd)
  obtain ⟨r0, r00, hO⟩ := hO
  have m0 : π (0, ξ0) ∈ D := by rw [hπ]; exact hγ 0 ⟨le_rfl, hδ.le⟩
  have op : IsOpen (π ⁻¹' D) := hD.preimage cπ.continuous
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 op (0, ξ0) m0
  set β := min ρ r0 with hβ
  have β0 : 0 < β := lt_min ρ0 r00
  set s : Set (Hk κ) := ball ξ0 β with hs
  have os : IsOpen s := isOpen_ball
  obtain ⟨G, hG⟩ : ∃ G : ℝ × Hk κ → ℝ, ∀ y, G y = Δ (π y) := ⟨_, fun _ => rfl⟩
  have sub : ∀ y ∈ Ioo (-β) β ×ˢ s, π y ∈ D := by
    intro y hy
    refine hρ ?_
    rw [← ball_prod_same]
    refine ⟨?_, ball_subset_ball (min_le_left _ _) hy.2⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_lt.2 hy.1).trans_le (min_le_left _ _)
  have cG : ContDiffOn ℝ ∞ G (Ioo (-β) β ×ˢ s) := by
    rw [show G = fun y => Δ (π y) from funext hG]
    exact hΔ.comp cπ.contDiffOn sub
  have O : IsOpen (Ioo (-β) β ×ˢ s) := isOpen_Ioo.prod os
  have z0 : (0 : ℝ) ∈ Ioo (-β) β := ⟨by linarith, β0⟩
  have ξs : ξ0 ∈ s := mem_ball_self β0
  have vanish : ∀ j < 48, iteratedDeriv j F 0 = 0 := by
    intro j hj
    have zero : ∀ ξ ∈ s, db j G (0, ξ) = 0 := by
      intro ξ hξs
      have cf : ContDiffOn ℝ ∞ (fun a => G (a, ξ)) (Ioo (-β) β) :=
        cG.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun a ha => ⟨ha, hξs⟩
      have o : (fun a => G (a, ξ)) =O[𝓝[>] (0 : ℝ)] fun a => a ^ 48 := by
        have e : (fun a => G (a, ξ)) = fun a => Δ (X0 + a • Z, Mx a ξ) := by
          funext a; rw [hG, hπ]
        rw [e]
        exact hO ξ (ball_subset_ball (min_le_right _ _) hξs)
      have h := iteratedDeriv_eq_zero_of_isBigO β0 cf o j hj
      rwa [iteratedDeriv_db os cG hξs j 0 z0] at h
    have d0 : fderiv ℝ (db j G) (0, ξ0) (0, η) = 0 := by
      have cdj : ContDiffOn ℝ ∞ (db j G) (Ioo (-β) β ×ˢ s) := db_contDiffOn os cG j
      have mm : ((0 : ℝ), ξ0) ∈ Ioo (-β) β ×ˢ s := mk_mem_prod z0 ξs
      have ca : ContDiffAt ℝ ∞ (db j G) ((0 : ℝ), ξ0) := cdj.contDiffAt (O.mem_nhds mm)
      have df : DifferentiableAt ℝ (db j G) ((0 : ℝ), ξ0) := ca.differentiableAt (by simp)
      have dA : HasFDerivAt (db j G) (fderiv ℝ (db j G) (0, ξ0)) ((0 : ℝ), ξ0) := df.hasFDerivAt
      have h1 := dA.comp ξ0 (hasFDerivAt_prodMk_right (0 : ℝ) ξ0)
      have h2 : HasFDerivAt (db j G ∘ Prod.mk (0 : ℝ)) (0 : Hk κ →L[ℝ] ℝ) ξ0 := by
        refine (hasFDerivAt_const (0 : ℝ) ξ0).congr_of_eventuallyEq ?_
        filter_upwards [os.mem_nhds ξs] with ξ hξs using zero ξ hξs
      have h3 := DFunLike.congr_fun (h1.unique h2) η
      simpa using h3
    have cdir : ContDiffOn ℝ ∞ (fun y => fderiv ℝ G y (0, η)) (Ioo (-β) β ×ˢ s) :=
      dir_smooth O cG _
    have h1 := iteratedDeriv_db os cdir ξs j 0 z0
    have h2 := db_dir os cG (0, η) j (x := (0, ξ0)) ⟨z0, ξs⟩
    have h3 := h1.trans (h2.trans d0)
    have ev : F =ᶠ[𝓝 0] fun a => fderiv ℝ G (a, ξ0) (0, η) := by
      filter_upwards [isOpen_Ioo.mem_nhds z0] with a ha
      have m : π (a, ξ0) ∈ D := sub _ ⟨ha, ξs⟩
      have dΔ : HasFDerivAt Δ (fderiv ℝ Δ (π (a, ξ0))) (π (a, ξ0)) :=
        ((hΔ.contDiffAt (hD.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
      have dπ : HasFDerivAt (fun ξ => π (a, ξ))
          ((0 : Hk κ →L[ℝ] E).prod (Mx a)) ξ0 := by
        have e : (fun ξ => π (a, ξ)) = fun ξ => (X0 + a • Z, Mx a ξ) := funext fun ξ => hπ _
        rw [e]
        exact (hasFDerivAt_const (X0 + a • Z) ξ0).prodMk (Mx a).hasFDerivAt
      have c1 := dΔ.comp ξ0 dπ
      have mm : (a, ξ0) ∈ Ioo (-β) β ×ˢ s := mk_mem_prod ha ξs
      have ca : ContDiffAt ℝ ∞ G (a, ξ0) := cG.contDiffAt (O.mem_nhds mm)
      have df : DifferentiableAt ℝ G (a, ξ0) := ca.differentiableAt (by simp)
      have dG : HasFDerivAt G (fderiv ℝ G (a, ξ0)) (a, ξ0) := df.hasFDerivAt
      have c2 := dG.comp ξ0 (hasFDerivAt_prodMk_right a ξ0)
      have c1' : HasFDerivAt (G ∘ Prod.mk a)
          (fderiv ℝ Δ (π (a, ξ0)) ∘SL ContinuousLinearMap.prod 0 (Mx a)) ξ0 :=
        c1.congr_of_eventuallyEq (Eventually.of_forall fun ξ => hG _)
      have h3 := DFunLike.congr_fun (c2.unique c1') η
      have eπ : π (a, ξ0) = (X0 + a • Z, Mx a ξ0) := hπ _
      rw [eπ] at h3
      simpa [hF] using h3.symm
    rw [ev.iteratedDeriv_eq j]
    exact h3
  -- the bound on the derivative of order `48`
  set c : E × Hk κ := (X0, ξ0 - Pb ξ0) with hc
  set g : E × Hk κ := (Z, Pb ξ0) with hg
  have line : ∀ a : ℝ, (X0 + a • Z, Mx a ξ0) = c + a • g := by
    intro a
    simp only [hc, hg, Mx_apply, Prod.smul_mk, Prod.mk_add_mk]
    rw [add_comm (a • Pb ξ0)]
  have ng : ‖g‖ ≤ 2 := by
    simp only [hg, Prod.norm_def]
    exact max_le hZ hξ
  set h : Hk κ → ℝ → ℝ := fun v a => fderiv ℝ Δ (c + a • g) (0, v) with hh
  have cfd : ContDiffOn ℝ ∞ (fderiv ℝ Δ) D := hΔ.fderiv_of_isOpen hD (by simp)
  have mem : ∀ a ∈ Icc 0 δ, c + a • g ∈ D := fun a ha => line a ▸ hγ a ha
  have ch : ∀ v, ∀ a ∈ Icc 0 δ, ContDiffAt ℝ ∞ (h v) a := by
    intro v a ha
    have c1 : ContDiffAt ℝ ∞ (fun a : ℝ => fderiv ℝ Δ (c + a • g)) a :=
      (cfd.contDiffAt (hD.mem_nhds (mem a ha))).comp a
        (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    exact c1.clm_apply contDiffAt_const
  have E0 : ∀ m, 0 ≤ Eb m := fun m =>
    (norm_nonneg _).trans (hE m _ (hγ 0 ⟨le_rfl, hδ.le⟩))
  set S := ∑ k ∈ range 49, Eb (k + 1) with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => E0 _
  have bh : ∀ v : Hk κ, ‖v‖ ≤ 1 → ∀ k ≤ 48, ∀ a ∈ Icc 0 δ,
      |iteratedDeriv k (h v) a| ≤ 2 ^ 48 * S := by
    intro v hv k hk a ha
    set R := ContinuousLinearMap.apply ℝ ℝ ((0 : E), v) with hR
    have nR : ‖R‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
      rw [one_mul]
      refine (f.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
      simpa [Prod.norm_def] using hv
    have cR : ContDiffOn ℝ ∞ (fun z => R (fderiv ℝ Δ z)) D := R.contDiff.comp_contDiffOn cfd
    have e : h v = fun a => (fun z => R (fderiv ℝ Δ z)) (c + a • g) := rfl
    rw [e, ← Real.norm_eq_abs]
    refine (norm_iteratedDeriv_line_on hD cR c g k (mem a ha)).trans ?_
    have h1 : ‖iteratedFDeriv ℝ k (fun z => R (fderiv ℝ Δ z)) (c + a • g)‖ ≤ Eb (k + 1) := by
      have l := R.norm_iteratedFDeriv_comp_left (f := fderiv ℝ Δ) (x := c + a • g)
        (N := (k : ℕ∞ω)) (n := k)
        ((cfd.contDiffAt (hD.mem_nhds (mem a ha))).of_le (WithTop.coe_le_coe.2 le_top)) le_rfl
      refine l.trans ((mul_le_of_le_one_left (norm_nonneg _) nR).trans ?_)
      rw [norm_iteratedFDeriv_fderiv]
      exact hE _ _ (mem a ha)
    have h2 : Eb (k + 1) ≤ S :=
      Finset.single_le_sum (f := fun k => Eb (k + 1)) (fun _ _ => E0 _)
        (Finset.mem_range.2 (by omega))
    have h3 : ‖g‖ ^ k ≤ 2 ^ 48 :=
      (pow_le_pow_left₀ (norm_nonneg _) ng _).trans (pow_le_pow_right₀ (by norm_num) hk)
    rw [mul_comm (2 ^ 48 : ℝ)]
    exact mul_le_mul (h1.trans h2) h3 (pow_nonneg (norm_nonneg _) _) S0
  have eF : F = h (η - Pb η) + (fun a : ℝ => a) * h (Pb η) := by
    funext a
    simp only [hF, hh, Pi.add_apply, Pi.mul_apply]
    rw [line, Mx_apply]
    have e : ((0 : E), a • Pb η + (η - Pb η)) = (0, η - Pb η) + a • ((0 : E), Pb η) := by
      rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, add_comm]
    rw [e, map_add, map_smul, smul_eq_mul]
  have le48 : ((48 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have bF : ∀ a ∈ Icc 0 δ, |iteratedDeriv 48 F a| ≤ (1 + 2 ^ 48) * (2 ^ 48 * S) := by
    intro a ha
    have c1 : ContDiffAt ℝ (48 : ℕ) (h (η - Pb η)) a := (ch _ a ha).of_le le48
    have c2 : ContDiffAt ℝ (48 : ℕ) (h (Pb η)) a := (ch _ a ha).of_le le48
    have ci : ContDiffAt ℝ (48 : ℕ) (fun a : ℝ => a) a := contDiffAt_id
    have ci2 : ContDiffAt ℝ (48 : ℕ) ((fun a : ℝ => a) * h (Pb η)) a := ci.mul c2
    rw [eF, iteratedDeriv_add c1 ci2, iteratedDeriv_mul ci c2, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add (bh _ h2 48 le_rfl a ha) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have t : ∀ i ∈ range (48 + 1), |((48 : ℕ).choose i : ℝ) * iteratedDeriv i (fun a : ℝ => a) a
        * iteratedDeriv (48 - i) (h (Pb η)) a| ≤ ((48 : ℕ).choose i : ℝ) * (2 ^ 48 * S) := by
      intro i _
      rw [abs_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (abs_iteratedDeriv_id_le i ha.1 (ha.2.trans hδ1)))
        (bh _ h1 _ (Nat.sub_le _ _) a ha) (abs_nonneg _) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum t).trans_eq ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    ring
  have cF : ∀ a ∈ Icc 0 δ, ContDiffAt ℝ ∞ F a := by
    intro a ha
    rw [eF]
    exact (ch _ a ha).add (contDiffAt_id.mul (ch _ a ha))
  have ty := taylor_bound (f := F) (a := δ) (n := 48) (by norm_num) hδ cF bF
  rw [Finset.sum_eq_zero fun k hk => by rw [vanish k (Finset.mem_range.1 hk), zero_div, zero_mul],
    sub_zero] at ty
  refine ty.trans_eq ?_
  ring

end SGF.Change
