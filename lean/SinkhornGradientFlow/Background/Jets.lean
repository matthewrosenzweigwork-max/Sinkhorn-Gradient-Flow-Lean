module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Bounds for all derivatives up to a given order

Support for Proposition 5.5 (manuscript, Section 5.4). `JetLe n f y C` says that the derivatives of `f` of order at most
`n` are bounded by `C` at `y`. `SmallJets` and `BddJets` are the uniform versions along a filter: every derivative tends
to zero uniformly in space, or is eventually bounded. -/

@[expose] public section
open Filter Topology Set
open scoped ContDiff Nat
noncomputable section
namespace SGF
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f g : V → ℝ} {y : V} {n : ℕ} {C C' : ℝ}

/-- the derivatives of `f` of order at most `n` are bounded by `C` at `y` -/
def JetLe (n : ℕ) (f : V → W) (y : V) (C : ℝ) : Prop := ∀ j ≤ n, ‖iteratedFDeriv ℝ j f y‖ ≤ C

theorem JetLe.nonneg {f : V → W} (h : JetLe n f y C) : 0 ≤ C := (norm_nonneg _).trans (h 0 (Nat.zero_le _))
theorem JetLe.mono {f : V → W} (h : JetLe n f y C) (hC : C ≤ C') : JetLe n f y C' := fun j hj => (h j hj).trans hC
theorem JetLe.of_le {f : V → W} {m : ℕ} (h : JetLe n f y C) (hm : m ≤ n) : JetLe m f y C := fun j hj => h j (hj.trans hm)
theorem JetLe.abs_le (h : JetLe n f y C) : |f y| ≤ C := by
  simpa [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le _)

theorem le_infty (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem JetLe.add {f g : V → W} (hf : JetLe n f y C) (hg : JetLe n g y C') (hf' : ContDiff ℝ ∞ f)
    (hg' : ContDiff ℝ ∞ g) : JetLe n (fun x => f x + g x) y (C + C') := fun j hj => by
  have h := iteratedFDeriv_add_apply (i := j) (x := y) (hf'.of_le (le_infty j)).contDiffAt
    (hg'.of_le (le_infty j)).contDiffAt
  exact (congrArg norm h).le.trans ((norm_add_le _ _).trans (add_le_add (hf j hj) (hg j hj)))

theorem JetLe.sub {f g : V → W} (hf : JetLe n f y C) (hg : JetLe n g y C') (hf' : ContDiff ℝ ∞ f)
    (hg' : ContDiff ℝ ∞ g) : JetLe n (fun x => f x - g x) y (C + C') := fun j hj => by
  have h := iteratedFDeriv_sub_apply (i := j) (x := y) (hf'.of_le (le_infty j)).contDiffAt
    (hg'.of_le (le_infty j)).contDiffAt
  exact (congrArg norm h).le.trans ((norm_sub_le _ _).trans (add_le_add (hf j hj) (hg j hj)))

theorem JetLe.smul {g : V → W} (hf : JetLe n f y C) (hg : JetLe n g y C') (hf' : ContDiff ℝ ∞ f)
    (hg' : ContDiff ℝ ∞ g) : JetLe n (fun x => f x • g x) y (2 ^ n * C * C') := fun j hj => by
  refine (norm_iteratedFDeriv_smul_le hf' hg' y (le_infty j)).trans ?_
  have hC := hf.nonneg
  have hC' := hg.nonneg
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C * C' := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := by have := Finset.mem_range.1 hi; omega
        gcongr
        exacts [hf i hi', hg (j - i) (by omega)]
    _ = 2 ^ j * C * C' := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2; exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := by gcongr; norm_num

theorem JetLe.mul (hf : JetLe n f y C) (hg : JetLe n g y C') (hf' : ContDiff ℝ ∞ f) (hg' : ContDiff ℝ ∞ g) :
    JetLe n (fun x => f x * g x) y (2 ^ n * C * C') := hf.smul hg hf' hg'

theorem JetLe.const_mul (s : ℝ) (hf : JetLe n f y C) (hf' : ContDiff ℝ ∞ f) :
    JetLe n (fun x => s * f x) y (|s| * C) := fun j hj => by
  have h := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := j) (x := y) (a := s)
    (hf'.of_le (le_infty j)).contDiffAt
  have h' : iteratedFDeriv ℝ j (fun x => s * f x) y = s • iteratedFDeriv ℝ j f y := h
  rw [h', norm_smul, Real.norm_eq_abs]
  have := hf j hj
  gcongr

theorem JetLe.comp_clm {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {f : V → W} (A : V' →L[ℝ] V) {y : V'}
    {D : ℝ} (hD : 1 ≤ D) (hA : ‖A‖ ≤ D) (hf : JetLe n f (A y) C) (hf' : ContDiff ℝ ∞ f) :
    JetLe n (fun x => f (A x)) y (C * D ^ n) := fun j hj => by
  have h : iteratedFDeriv ℝ j (fun x => f (A x)) y = _ := A.iteratedFDeriv_comp_right hf' y (le_infty j)
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have := hf.nonneg
  gcongr
  · exact hf j hj
  · exact (pow_le_pow_left₀ (norm_nonneg _) hA j).trans (pow_le_pow_right₀ hD hj)

theorem contDiff_inv_of_pos (hf' : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) : ContDiff ℝ ∞ fun x => (f x)⁻¹ :=
  hf'.inv fun x => (hpos x).ne'

/-- the derivatives of `1/f` where `f` is bounded below -/
theorem JetLe.inv {D m : ℝ} (hf : JetLe n f y D) (hf' : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) (hm : 0 < m)
    (hm1 : m ≤ 1) (hmf : m ≤ f y) (hD : 1 ≤ D) :
    JetLe n (fun x => (f x)⁻¹) y (n ! * (n ! * m⁻¹ ^ (n + 1)) * D ^ n) := fun j hj => by
  have hmi : 1 ≤ m⁻¹ := (one_le_inv₀ hm).2 hm1
  have hC : ∀ i ≤ j, ‖iteratedFDerivWithin ℝ i (Inv.inv : ℝ → ℝ) (Ioi 0) (f y)‖ ≤ n ! * m⁻¹ ^ (n + 1) := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hpos y), norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_eq_iterate, iter_deriv_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Nat.cast_nonneg _), norm_zpow, Real.norm_of_nonneg (hpos y).le]
    have h1 : f y ^ (-1 - i : ℤ) = (f y)⁻¹ ^ (i + 1) := by
      rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
    rw [h1]
    have h2 : (f y)⁻¹ ≤ m⁻¹ := inv_anti₀ hm hmf
    have h3 : (0 : ℝ) ≤ (f y)⁻¹ := (inv_pos.2 (hpos y)).le
    gcongr ?_ * ?_
    · exact_mod_cast Nat.factorial_le (hi.trans hj)
    · exact (pow_le_pow_left₀ h3 h2 _).trans (pow_le_pow_right₀ hmi (by omega))
  have hinv : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) (Ioi 0) := fun x hx =>
    (contDiffAt_inv ℝ (ne_of_gt hx)).contDiffWithinAt
  have h := norm_iteratedFDerivWithin_comp_le (g := (Inv.inv : ℝ → ℝ)) (f := f) (n := j) (s := univ) (t := Ioi 0)
    (x := y) (N := ∞) hinv hf'.contDiffOn (le_infty j) (uniqueDiffOn_Ioi 0) uniqueDiffOn_univ (fun x _ => hpos x)
    (mem_univ y) hC (D := D) (fun i hi hij => by
      rw [iteratedFDerivWithin_univ]
      exact (hf i (hij.trans hj)).trans (le_self_pow₀ hD (by omega)))
  rw [iteratedFDerivWithin_univ] at h
  refine h.trans ?_
  gcongr

/-- derivatives of a quotient -/
theorem JetLe.div {D m e : ℝ} (hg : JetLe n g y e) (hf : JetLe n f y D) (hg' : ContDiff ℝ ∞ g) (hf' : ContDiff ℝ ∞ f)
    (hpos : ∀ x, 0 < f x) (hm : 0 < m) (hm1 : m ≤ 1) (hmf : m ≤ f y) (hD : 1 ≤ D) :
    JetLe n (fun x => g x / f x) y (2 ^ n * e * (n ! * (n ! * m⁻¹ ^ (n + 1)) * D ^ n)) := by
  simp_rw [div_eq_mul_inv]
  exact hg.mul (hf.inv hf' hpos hm hm1 hmf hD) hg' (contDiff_inv_of_pos hf' hpos)

/-! ### uniform versions along a filter -/

variable {ι : Type*} {L : Filter ι} {F G : ι → V → ℝ}

/-- every derivative tends to zero, uniformly in space -/
def SmallJets (L : Filter ι) (F : ι → V → W) : Prop := ∀ n : ℕ, ∀ δ > 0, ∀ᶠ i in L, ∀ x, JetLe n (F i) x δ

/-- every derivative is eventually bounded, uniformly in space -/
def BddJets (L : Filter ι) (F : ι → V → W) : Prop := ∀ n : ℕ, ∃ C ≥ 1, ∀ᶠ i in L, ∀ x, JetLe n (F i) x C

theorem SmallJets.of_forall {F : ι → V → W}
    (h : ∀ j : ℕ, ∀ δ > 0, ∀ᶠ i in L, ∀ x, ‖iteratedFDeriv ℝ j (F i) x‖ ≤ δ) : SmallJets L F := fun n δ hδ => by
  have h1 : ∀ᶠ i in L, ∀ j ∈ Finset.range (n + 1), ∀ x, ‖iteratedFDeriv ℝ j (F i) x‖ ≤ δ :=
    (Finset.eventually_all _).2 fun j _ => h j δ hδ
  filter_upwards [h1] with i hi x j hj
  exact hi j (Finset.mem_range.2 (by omega)) x

theorem SmallJets.bdd {F : ι → V → W} (h : SmallJets L F) : BddJets L F := fun n => ⟨1, le_rfl, h n 1 one_pos⟩

theorem SmallJets.congr {F G : ι → V → W} (h : SmallJets L F) (hFG : ∀ᶠ i in L, F i = G i) : SmallJets L G :=
  fun n δ hδ => by filter_upwards [h n δ hδ, hFG] with i hi he; rwa [← he]

theorem SmallJets.add {F G : ι → V → W} (hF : SmallJets L F) (hG : SmallJets L G)
    (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) (hG' : ∀ᶠ i in L, ContDiff ℝ ∞ (G i)) :
    SmallJets L fun i x => F i x + G i x := fun n δ hδ => by
  filter_upwards [hF n (δ / 2) (half_pos hδ), hG n (δ / 2) (half_pos hδ), hF', hG'] with i h1 h2 h3 h4 x
  exact ((h1 x).add (h2 x) h3 h4).mono (add_halves δ).le

theorem BddJets.add {F G : ι → V → W} (hF : BddJets L F) (hG : BddJets L G) (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i))
    (hG' : ∀ᶠ i in L, ContDiff ℝ ∞ (G i)) : BddJets L fun i x => F i x + G i x := fun n => by
  obtain ⟨C, hC, h1⟩ := hF n
  obtain ⟨C', hC', h2⟩ := hG n
  refine ⟨C + C', by linarith, ?_⟩
  filter_upwards [h1, h2, hF', hG'] with i h1 h2 h3 h4 x using (h1 x).add (h2 x) h3 h4

theorem SmallJets.smul {G : ι → V → W} (hF : SmallJets L F) (hG : BddJets L G)
    (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) (hG' : ∀ᶠ i in L, ContDiff ℝ ∞ (G i)) :
    SmallJets L fun i x => F i x • G i x := fun n δ hδ => by
  obtain ⟨C, hC, h1⟩ := hG n
  have hC0 : 0 < C := by linarith
  filter_upwards [h1, hF n (δ / (2 ^ n * C)) (by positivity), hF', hG'] with i h1 h2 h3 h4 x
  refine ((h2 x).smul (h1 x) h3 h4).mono (le_of_eq ?_)
  field_simp

theorem BddJets.smul_small {G : ι → V → W} (hF : BddJets L F) (hG : SmallJets L G)
    (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) (hG' : ∀ᶠ i in L, ContDiff ℝ ∞ (G i)) :
    SmallJets L fun i x => F i x • G i x := fun n δ hδ => by
  obtain ⟨C, hC, h1⟩ := hF n
  have hC0 : 0 < C := by linarith
  filter_upwards [h1, hG n (δ / (2 ^ n * C)) (by positivity), hF', hG'] with i h1 h2 h3 h4 x
  refine ((h1 x).smul (h2 x) h3 h4).mono (le_of_eq ?_)
  field_simp

theorem BddJets.inv {m : ℝ} (hm : 0 < m) (hF : BddJets L F) (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i))
    (hmF : ∀ᶠ i in L, ∀ x, m ≤ F i x) : BddJets L fun i x => (F i x)⁻¹ := fun n => by
  obtain ⟨C, hC, h1⟩ := hF n
  set m' := min m 1
  have hm' : 0 < m' := lt_min hm one_pos
  refine ⟨max 1 (n ! * (n ! * m'⁻¹ ^ (n + 1)) * C ^ n), le_max_left _ _, ?_⟩
  filter_upwards [h1, hF', hmF] with i h1 h2 h3 x
  exact ((h1 x).inv h2 (fun x => hm.trans_le (h3 x)) hm' (min_le_right _ _) ((min_le_left _ _).trans (h3 x))
    hC).mono (le_max_right _ _)

theorem SmallJets.comp_clm {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {F : ι → V → W} (hF : SmallJets L F)
    (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) (A : V' →L[ℝ] V) : SmallJets L fun i x => F i (A x) := fun n δ hδ => by
  have hD : 0 < max 1 ‖A‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  filter_upwards [hF n (δ / max 1 ‖A‖ ^ n) (by positivity), hF'] with i h1 h2 x
  refine ((h1 (A x)).comp_clm A (le_max_left _ _) (le_max_right _ _) h2).mono (le_of_eq ?_)
  field_simp

/-- the logarithm of a positive function is small if the function is close to one -/
theorem SmallJets.log (hF : SmallJets L fun i x => F i x - 1) (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) :
    SmallJets L fun i x => Real.log (F i x) := by
  have h1 : ∀ᶠ i in L, ∀ x, 1 / 2 ≤ F i x := by
    filter_upwards [hF 0 (1 / 2) (by norm_num)] with i hi x
    have := (abs_le.1 (hi x).abs_le).1
    linarith
  have hF1 : ∀ᶠ i in L, ContDiff ℝ ∞ fun x => F i x - 1 := hF'.mono fun i h => h.sub contDiff_const
  have hB : BddJets L F := by
    have hc : BddJets L fun (_ : ι) (_ : V) => (1 : ℝ) := fun n => ⟨1, le_rfl, .of_forall fun i x j _ => by
      rcases j with _ | j
      · rw [norm_iteratedFDeriv_zero]; simp
      · rw [iteratedFDeriv_const_of_ne (by omega)]; simp⟩
    have h2 := hF.bdd.add hc hF1 (.of_forall fun _ => contDiff_const)
    simpa using h2
  have hI := hB.inv (by norm_num : (0 : ℝ) < 1 / 2) hF' h1
  have hId : ∀ᶠ i in L, ContDiff ℝ ∞ fun x => (F i x)⁻¹ := by
    filter_upwards [hF', h1] with i h2 h3 using contDiff_inv_of_pos h2 fun x => by linarith [h3 x]
  have hd : SmallJets L fun i x => fderiv ℝ (F i) x := .of_forall fun j δ hδ => by
    filter_upwards [hF (j + 1) δ hδ] with i hi x
    have h3 : fderiv ℝ (F i) = fderiv ℝ fun x => F i x - 1 := by funext x; rw [fderiv_sub_const]
    rw [show (fun x => fderiv ℝ (F i) x) = fderiv ℝ (F i) from rfl, h3, norm_iteratedFDeriv_fderiv]
    exact hi x _ le_rfl
  have hdd : ∀ᶠ i in L, ContDiff ℝ ∞ fun x => fderiv ℝ (F i) x := hF'.mono fun i h => h.fderiv_right (by simp)
  have hp := hI.smul_small hd hId hdd
  refine .of_forall fun j δ hδ => ?_
  rcases j with _ | j
  · filter_upwards [hF 0 (δ / 2) (by positivity), h1] with i hi h3 x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h4 := (hi x).abs_le
    have h5 := h3 x
    have hp : 0 < F i x := by linarith
    have h6 := Real.log_le_sub_one_of_pos hp
    have h7 := Real.one_sub_inv_le_log_of_pos hp
    have h8 : (F i x)⁻¹ - 1 = -(F i x - 1) * (F i x)⁻¹ := by field_simp; ring
    have h9 : (F i x)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp two_pos]; linarith
    have h10 : |-(F i x - 1) * (F i x)⁻¹| ≤ δ / 2 * 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hp)]; gcongr
    rw [← h8] at h10
    have := abs_le.1 h10
    have := abs_le.1 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · filter_upwards [hp j δ hδ, hF', h1] with i hi h2 h3 x
    have h4 : fderiv ℝ (fun x => Real.log (F i x)) = fun x => (F i x)⁻¹ • fderiv ℝ (F i) x := by
      funext x
      exact fderiv.log (h2.differentiable (by simp)).differentiableAt (by linarith [h3 x])
    rw [← norm_iteratedFDeriv_fderiv, h4]
    exact hi x j le_rfl
end SGF
