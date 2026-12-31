module

public import SinkhornGradientFlow.Independent.FastTextDefs
public import SinkhornGradientFlow.Independent.FastSmooth
public import SinkhornGradientFlow.Independent.FastComp
public import SinkhornGradientFlow.Independent.PotentialOps

/-! # (ng:eq:fast-exp), lines 16783 to 16788: the expansion of the field with a remainder small in `C²` -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF Metric
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat ContDiff

noncomputable section

namespace SGF.Fast

open SGF.Ident SGF.Pot SGF.Bnd SGF.Fml SGF.Mom

variable {J e : ℕ} [NeZero J] {S : SiteArray J e} {v : ZMod J → E (J - 1)} {η : ℝ}

/-! ### the positions as bounded labels -/

lemma aeZ (hS : S.IsCode v η) (Z : Fin S.n → Blk J e) : MemLp (fun i => Z i) ⊤ (lab S) :=
  have := prob_lab hS
  MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable ‖Z‖ (.of_forall fun i => norm_le_pi_norm Z i)

/-- `Z` as an element of `L^∞` of the labels -/
def Yl (hS : S.IsCode v η) : (Fin S.n → Blk J e) →L[ℝ] Lp (Blk J e) ⊤ (lab S) :=
  have := prob_lab hS
  LinearMap.mkContinuous
    ({ toFun := fun Z => (aeZ hS Z).toLp _
       map_add' := fun a b => MemLp.toLp_add (aeZ hS a) (aeZ hS b)
       map_smul' := fun c a => MemLp.toLp_const_smul c (aeZ hS a) } :
      (Fin S.n → Blk J e) →ₗ[ℝ] Lp (Blk J e) ⊤ (lab S))
    1 fun Z => by
      change ‖(aeZ hS Z).toLp _‖ ≤ 1 * ‖Z‖
      rw [one_mul]
      refine norm_top_le (norm_nonneg _) ?_
      filter_upwards [(aeZ hS Z).coeFn_toLp] with i hi
      rw [hi]
      exact norm_le_pi_norm Z i

lemma coe_Yl (hS : S.IsCode v η) (Z : Fin S.n → Blk J e) :
    (Yl hS Z : Fin S.n → Blk J e) =ᵐ[lab S] fun i => Z i := (aeZ hS Z).coeFn_toLp

lemma law_Yl (hS : S.IsCode v η) [IsProbabilityMeasure (lab S)] (Z : Fin S.n → Blk J e) :
    lawOfBdd (Yl hS Z) = qU (Uz Z) := by
  refine PTwo.ext_meas ?_
  rw [Ident.lawOfBdd_meas, qU_meas hS, Measure.map_congr (coe_Yl hS Z), map_lab hS]
  refine congrArg (fun z => CodeArr.atomic z S.a) (funext fun i => ?_)
  rw [Zp_Uz hS]

lemma norm_Yl (hS : S.IsCode v η) (Z : Fin S.n → Blk J e) :
    have := prob_lab hS
    ‖Yl hS Z‖ ≤ ‖Z‖ := by
  have := prob_lab hS
  refine norm_top_le (norm_nonneg _) ?_
  filter_upwards [coe_Yl hS Z] with i hi
  rw [hi]
  exact norm_le_pi_norm Z i

/-- `∂_k` of the remainder of the expansion at `q_Z`, at the point `Z_i` -/
def Qz (ε : Coeff) (p : PTwo (Blk J e)) (i : Fin S.n) (k : Fin (J - 1) ⊕ Fin e) (Z : Fin S.n → Blk J e) : ℝ :=
  fderiv ℝ (remainderJ (Mom.EnU (Fin (J - 1) ⊕ Fin e)) ε (qU (Uz Z)) p) (Z i) (bv k)

/-- the exponent of the logarithm that covers three derivatives of the remainder -/
def Nx (a C₁ : ℝ) : ℕ := max (Ident.N0 a C₁)
  (∑ m ∈ Finset.range 4, (Kw Ks0 5 (m + 50) + Kw (Kc0 a C₁) (mc0 a C₁) (m + 50)))

/-- **two derivatives of `∇R_t` in the positions are `O(t⁴⁸)`** -/
theorem Qz_smooth (hS : S.IsCode v η) {a C₁ t L : ℝ} (ε : Coeff) (T : Ident.Target (Fin (J - 1) ⊕ Fin e) a C₁)
    (t0 : 0 < t) (hε : ε.1 = t⁻¹) (L1 : 1 ≤ L) (sm : t * (3 * (L + 3)) ^ Nx a C₁ < 1) (i : Fin S.n)
    (k : Fin (J - 1) ⊕ Fin e) (Z0 : Fin S.n → Blk J e) (hZ : ‖Z0‖ < L) :
    ContDiffAt ℝ ∞ (Qz ε T.p i k) Z0 ∧ ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (Qz ε T.p i k) Z0‖ ≤ 2 * t ^ 48 := by
  have := prob_lab hS
  have X0 : ‖Yl hS Z0‖ ≤ L := (norm_Yl hS Z0).trans hZ.le
  set d : Data (lab S) (Blk J e) := ⟨L, L1, Yl hS Z0, X0⟩ with hd
  have base1 : 1 ≤ 3 * (L + 3) := by linarith
  have small : Small a C₁ d.L t :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base1 (le_max_left _ _)) t0.le) sm
  set A : (Fin S.n → Blk J e) →L[ℝ] Lp (Blk J e) ⊤ (lab S) × Blk J e :=
    (Yl hS).prod (ContinuousLinearMap.proj i : (Fin S.n → Blk J e) →L[ℝ] Blk J e) with hA
  have nA : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Z => ?_
    rw [one_mul]
    exact max_le (norm_Yl hS Z) (norm_le_pi_norm Z i)
  have mem : ∀ Z : Fin S.n → Blk J e, dist Z Z0 < 1 → A Z ∈ dom2 d := by
    intro Z hd1
    constructor
    · change Yl hS Z ∈ ball (Yl hS Z0) 1
      rw [mem_ball, dist_eq_norm, ← map_sub]
      exact (norm_Yl hS _).trans_lt (by rwa [dist_eq_norm] at hd1)
    · change Z i ∈ ball (0 : Blk J e) (L + 1)
      rw [mem_ball_zero_iff]
      refine (norm_le_pi_norm Z i).trans_lt ?_
      have h := norm_le_norm_add_norm_sub' Z Z0
      rw [dist_eq_norm] at hd1
      linarith
  set g : Lp (Blk J e) ⊤ (lab S) × Blk J e → ℝ := fun z => fderiv ℝ (Rem T d t) z (0, bv k) with hg
  have cR := Rem_smooth (T := T) (d := d) t0 small
  have cg : ContDiffOn ℝ ∞ g (dom2 d) :=
    (cR.fderiv_of_isOpen isOpen_dom2 (le_of_eq rfl)).clm_apply contDiffOn_const
  have ev : Qz ε T.p i k =ᶠ[𝓝 Z0] fun Z => g (A Z + 0) := by
    filter_upwards [Metric.ball_mem_nhds Z0 one_pos] with Z hZ1
    have z := mem Z hZ1
    have law := law_Yl hS Z
    have ev2 : remainderJ (Mom.EnU (Fin (J - 1) ⊕ Fin e)) ε (qU (Uz Z)) T.p
        =ᶠ[𝓝 (Z i)] fun x => Rem T d t (Yl hS Z, x) := by
      filter_upwards [isOpen_ball.mem_nhds z.2] with x hx
      rw [← law]
      exact remainder_eq (T := T) (d := d) (t := t) ε t0 hε small z.1 (mem_ball_zero_iff.1 hx)
    have dR : DifferentiableAt ℝ (Rem T d t) (Yl hS Z, Z i) :=
      (cR.contDiffAt (isOpen_dom2.mem_nhds z)).differentiableAt (by simp)
    have h := dR.hasFDerivAt.comp (Z i) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (Yl hS Z) (Z i))
    unfold Qz
    rw [ev2.fderiv_eq, add_zero]
    exact congrArg (fun F : Blk J e →L[ℝ] ℝ => F (bv k)) h.fderiv
  have z0 : A Z0 + 0 ∈ dom2 d := by
    rw [add_zero]
    exact mem Z0 (by rw [dist_self]; exact one_pos)
  constructor
  · refine ContDiffAt.congr_of_eventuallyEq ?_ ev
    exact (cg.contDiffAt (isOpen_dom2.mem_nhds z0)).comp Z0 ((A.contDiff.add contDiff_const).contDiffAt)
  · intro m m2
    rw [(ev.iteratedFDeriv ℝ m).eq_of_nhds]
    refine (norm_iFD_affine A nA 0 isOpen_dom2 cg z0 m).trans ?_
    have k1 : ‖ContinuousLinearMap.apply ℝ ℝ ((0 : Lp (Blk J e) ⊤ (lab S)), bv k)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F => ?_
      rw [one_mul]
      refine (F.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
      rw [Prod.norm_def, norm_zero]
      simp [bv]
    have c2 : ContDiffAt ℝ ∞ (fderiv ℝ (Rem T d t)) (A Z0 + 0) :=
      (cR.fderiv_of_isOpen isOpen_dom2 (le_of_eq rfl)).contDiffAt (isOpen_dom2.mem_nhds z0)
    have m2' : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have h1 := (ContinuousLinearMap.apply ℝ ℝ
      ((0 : Lp (Blk J e) ⊤ (lab S)), bv k)).norm_iteratedFDeriv_comp_left c2 m2'
    have h2 : ‖iteratedFDeriv ℝ m g (A Z0 + 0)‖ ≤ ‖iteratedFDeriv ℝ (m + 1) (Rem T d t) (A Z0 + 0)‖ := by
      refine h1.trans ?_
      rw [← norm_iteratedFDeriv_fderiv]
      exact mul_le_of_le_one_left (norm_nonneg _) k1
    refine h2.trans ((Rem_bound t0 small (m + 1) z0).trans ?_)
    have Md : d.M = 3 * (L + 3) := rfl
    rw [Md]
    have le : ∀ n ≤ Nx a C₁, (3 * (L + 3)) ^ n ≤ (3 * (L + 3)) ^ Nx a C₁ := fun n hn => pow_le_pow_right₀ base1 hn
    have sum : Kw Ks0 5 (m + 1 + 50) + Kw (Kc0 a C₁) (mc0 a C₁) (m + 1 + 50) ≤ Nx a C₁ :=
      le_trans (single_le_sum (f := fun m => Kw Ks0 5 (m + 50) + Kw (Kc0 a C₁) (mc0 a C₁) (m + 50))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : m + 1 < 4))) (le_max_right _ _)
    have a1 := le (Kw Ks0 5 (m + 1 + 50)) (by omega)
    have a2 := le (Kw (Kc0 a C₁) (mc0 a C₁) (m + 1 + 50)) (by omega)
    refine (mul_le_mul_of_nonneg_left (add_le_add a1 a2) (pow_nonneg t0.le _)).trans ?_
    have e : t ^ 49 * ((3 * (L + 3)) ^ Nx a C₁ + (3 * (L + 3)) ^ Nx a C₁)
        = 2 * t ^ 48 * (t * (3 * (L + 3)) ^ Nx a C₁) := by ring
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg zero_le_two (pow_nonneg t0.le _)) sm.le

end SGF.Fast
