module
public import SinkhornGradientFlow.Strict.CenterMean

/-! # The velocity of the centres is smooth, l. 5564–5568 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ}

/-- products of `softmax` coordinates -/
def softProd (S : List (Fin n)) (x : Fin n → ℝ) : ℝ := (S.map (softmax x)).prod

theorem softProd_mem (S : List (Fin n)) (x : Fin n → ℝ) : 0 ≤ softProd S x ∧ softProd S x ≤ 1 := by
  induction S with
  | nil => simp [softProd]
  | cons i S ih =>
    simp only [softProd, List.map_cons, List.prod_cons] at *
    exact ⟨mul_nonneg (softmax_pos x i).le ih.1, mul_le_one₀ (softmax_le_one x i) ih.1 ih.2⟩

theorem continuous_softProd (S : List (Fin n)) : Continuous (softProd S) := by
  induction S with
  | nil =>
    have e : softProd ([] : List (Fin n)) = fun _ => 1 := by funext x; simp [softProd]
    rw [e]; exact continuous_const
  | cons i S ih =>
    have e : softProd (i :: S) = fun x => softmax x i * softProd S x := by funext x; simp [softProd]
    rw [e]; exact (continuous_softmax i).mul ih

theorem hasFDerivAt_softProd (S : List (Fin n)) (x : Fin n → ℝ) : HasFDerivAt (softProd S)
    (softProd S x • ((S.map fun i => (.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).sum) -
      ∑ j, softProd (j :: S) x • ((S.length : ℝ) • (.proj j : (Fin n → ℝ) →L[ℝ] ℝ))) x := by
  induction S with
  | nil =>
    have e : softProd ([] : List (Fin n)) = fun _ => 1 := by funext x; simp [softProd]
    rw [e]; simpa using hasFDerivAt_const (1 : ℝ) x
  | cons i S ih =>
    have e : softProd (i :: S) = fun x => softmax x i * softProd S x := by funext x; simp [softProd]
    have h := (hasFDerivAt_softmax x i).mul ih
    rw [e]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    have e2 : ∀ j, softProd (j :: S) x = softmax x j * softProd S x := fun j => by simp [softProd]
    have e3 : ∀ j, softProd (j :: i :: S) x = softmax x j * (softmax x i * softProd S x) := fun j => by simp [softProd]
    simp only [add_apply, smul_apply, sub_apply, sum_apply, softmaxDeriv_apply, smul_eq_mul, List.map_cons, List.sum_cons,
      ContinuousLinearMap.proj_apply, e2, e3, List.length_cons, Nat.cast_add, Nat.cast_one]
    have e4 : ∀ c : ℝ, ∑ j, softmax x j * softProd S x * (c * h j) = softProd S x * c * ∑ j, softmax x j * h j := fun c => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have e5 : ∀ c : ℝ, ∑ j, softmax x j * (softmax x i * softProd S x) * (c * h j) =
        softmax x i * softProd S x * c * ∑ j, softmax x j * h j := fun c => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e4, e5]; ring

set_option maxHeartbeats 1600000 in
attribute [local irreducible] softProd in
/-- differentiation under the integral, to every order -/
theorem contDiff_integral_softProd {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ν : PTwo V) (hν : HasGaussianMoment ν.meas)
    {l : V → Z →L[ℝ] (Fin n → ℝ)} (hl : Continuous l) {L : ℝ} (hL : ∀ y, ‖l y‖ ≤ L * (1 + ‖y‖)) (N : ℕ) :
    ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (k : V → G), Continuous k →
      (∃ (C : ℝ) (j : ℕ), ∀ y, ‖k y‖ ≤ C * (1 + ‖y‖) ^ j) → ∀ S : List (Fin n),
      ContDiff ℝ N (fun θ : Z => ∫ y, softProd S (l y θ) • k y ∂ν.meas) := by
  have hpow : ∀ j : ℕ, Integrable (fun y : V => (1 + ‖y‖) ^ j) ν.meas := fun j => by
    obtain ⟨c, hc, hi⟩ := hν
    refine (hi.const_mul (j.factorial * Real.exp (1 + 1 / (4 * c)))).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    have h0 := norm_nonneg y
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := Real.pow_div_factorial_le_exp (1 + ‖y‖) (by positivity) j
    rw [div_le_iff₀ (by positivity)] at h1
    refine h1.trans ?_
    rw [mul_comm, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h2 : ‖y‖ ≤ c * ‖y‖ ^ 2 + 1 / (4 * c) := by
      have : c * ‖y‖ ^ 2 + 1 / (4 * c) - ‖y‖ = (2 * c * ‖y‖ - 1) ^ 2 / (4 * c) := by field_simp; ring
      have := div_nonneg (sq_nonneg (2 * c * ‖y‖ - 1)) (by positivity : 0 ≤ 4 * c)
      linarith
    linarith
  have hL0 : 0 ≤ L := by simpa using (norm_nonneg _).trans (hL 0)
  have hla : Continuous fun z : Z × V => l z.2 z.1 := (hl.comp continuous_snd).clm_apply continuous_fst
  have c0 : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (k : V → G), Continuous k → ∀ S : List (Fin n),
      Continuous fun z : Z × V => softProd S (l z.2 z.1) • k z.2 := fun G _ _ k hk S =>
    ((continuous_softProd S).comp hla).smul (hk.comp continuous_snd)
  have hb : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (k : V → G) (S : List (Fin n)) (θ : Z) (y : V),
      ‖softProd S (l y θ) • k y‖ ≤ ‖k y‖ := fun G _ _ k S θ y => by
    rw [norm_smul, Real.norm_of_nonneg (softProd_mem S _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (softProd_mem S _).2
  have cont : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (k : V → G), Continuous k →
      (∃ (C : ℝ) (j : ℕ), ∀ y, ‖k y‖ ≤ C * (1 + ‖y‖) ^ j) → ∀ S : List (Fin n),
      Continuous (fun θ : Z => ∫ y, softProd S (l y θ) • k y ∂ν.meas) := fun G _ _ k hk ⟨C, j, hC⟩ S =>
    continuous_of_dominated (fun θ => ((c0 G k hk S).comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable)
      (fun θ => ae_of_all _ fun y => (hb G k S θ y).trans (hC y)) ((hpow j).const_mul C)
      (ae_of_all _ fun y => (c0 G k hk S).comp (Continuous.prodMk continuous_id continuous_const))
  induction N with
  | zero => exact fun G _ _ k hk hkC S => contDiff_zero.2 (cont G k hk hkC S)
  | succ N ih =>
    intro G _ _ k hk hkC S
    obtain ⟨C, j, hC⟩ := hkC
    set k0 : V → Z →L[ℝ] G := fun y => (((S.map fun i => (.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).sum).comp (l y)).smulRight (k y) with hk0
    set k1 : Fin n → V → Z →L[ℝ] G := fun i y => (((S.length : ℝ) • (.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).comp (l y)).smulRight (k y) with hk1
    have hA : ∀ A : (Fin n → ℝ) →L[ℝ] ℝ, Continuous (fun y => (A.comp (l y)).smulRight (k y)) ∧
        ∃ (C : ℝ) (j : ℕ), ∀ y, ‖(A.comp (l y)).smulRight (k y)‖ ≤ C * (1 + ‖y‖) ^ j := fun A => by
      refine ⟨(ContinuousLinearMap.smulRightL ℝ ℝ ℝ Z G).continuous₂.comp ((continuous_const.clm_comp hl).prodMk hk),
        ‖A‖ * L * C, j + 1, fun y => ?_⟩
      rw [ContinuousLinearMap.norm_smulRight_apply]
      calc _ ≤ (‖A‖ * (L * (1 + ‖y‖))) * (C * (1 + ‖y‖) ^ j) :=
            mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (hL y) (norm_nonneg A))) (hC y)
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hk0c := hA ((S.map fun i => (.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).sum)
    have hk1c := fun i => hA ((S.length : ℝ) • (.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
    set F' : Z → V → Z →L[ℝ] G := fun θ y => softProd S (l y θ) • k0 y - ∑ i, softProd (i :: S) (l y θ) • k1 i y with hF'
    have intg : ∀ (k : V → Z →L[ℝ] G), Continuous k → (∃ (C : ℝ) (j : ℕ), ∀ y, ‖k y‖ ≤ C * (1 + ‖y‖) ^ j) →
        ∀ (S : List (Fin n)) (θ : Z), Integrable (fun y => softProd S (l y θ) • k y) ν.meas := fun k hk ⟨C, j, hC⟩ S θ =>
      ((hpow j).const_mul C).mono' ((c0 _ k hk S).comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y => (hb _ k S θ y).trans (hC y))
    rw [show ((N + 1 : ℕ) : WithTop ℕ∞) = (N : WithTop ℕ∞) + 1 by push_cast; rfl, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun θ => ∫ y, F' θ y ∂ν.meas, ?_, fun θ => ?_⟩
    · have e : (fun θ => ∫ y, F' θ y ∂ν.meas) = fun θ => ∫ y, softProd S (l y θ) • k0 y ∂ν.meas -
          ∑ i, ∫ y, softProd (i :: S) (l y θ) • k1 i y ∂ν.meas := by
        funext θ
        rw [hF', integral_sub (intg k0 hk0c.1 hk0c.2 S θ) (integrable_finsetSum _ fun i _ => intg (k1 i) (hk1c i).1 (hk1c i).2 _ θ),
          integral_finsetSum _ fun i _ => intg (k1 i) (hk1c i).1 (hk1c i).2 _ θ]
      rw [e]
      exact (ih _ k0 hk0c.1 hk0c.2 S).sub (ContDiff.sum fun i _ => ih _ (k1 i) (hk1c i).1 (hk1c i).2 _)
    · obtain ⟨C0, j0, h0⟩ := hk0c.2
      choose C1 j1 h1 using fun i => (hk1c i).2
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ) (F' := F')
        (bound := fun y => C0 * (1 + ‖y‖) ^ j0 + ∑ i, C1 i * (1 + ‖y‖) ^ j1 i) univ_mem
        (Eventually.of_forall fun θ => ((c0 G k hk S).comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable) ?_ ?_
        (ae_of_all _ fun y θ _ => ?_) ?_ (ae_of_all _ fun y θ _ => ?_)
      · exact ((hpow j).const_mul C).mono' ((c0 _ k hk S).comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun y => (hb _ k S θ y).trans (hC y))
      · exact ((intg k0 hk0c.1 hk0c.2 S θ).sub (integrable_finsetSum _ fun i _ => intg (k1 i) (hk1c i).1 (hk1c i).2 _ θ)).aestronglyMeasurable
      · refine (norm_sub_le _ _).trans (add_le_add ((hb _ k0 S θ y).trans (h0 y)) ((norm_sum_le _ _).trans ?_))
        exact Finset.sum_le_sum fun i _ => (hb _ (k1 i) _ θ y).trans (h1 i y)
      · exact ((hpow j0).const_mul C0).add (integrable_finsetSum _ fun i _ => (hpow (j1 i)).const_mul (C1 i))
      · have h2 := ((hasFDerivAt_softProd S (l y θ)).comp θ (l y).hasFDerivAt).smul_const (k y)
        refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
        simp only [hF', hk0, hk1, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, sub_apply, smul_apply, sum_apply,
          smul_eq_mul, sub_smul, Finset.sum_smul, mul_smul]

theorem contDiff_centerVelocity_infty (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) {a : Weights n} (ha : ∀ i, 0 < a.1 i) :
    ContDiff ℝ ∞ (centerVelocity ε p a) := by
  have hm : ∀ i, ContDiff ℝ ∞ fun z : (Fin n → V) × (Fin n → ℝ) => ∫ y, labelProb ε z y i • y ∂p.meas := fun i =>
    contDiff_infty.2 fun N => by
      simpa [softProd, labelProb] using contDiff_integral_softProd p hp (continuous_exponentMap n ε) (norm_exponentMap_le n ε) N V (fun y => y)
        continuous_id ⟨1, 1, fun y => by simp⟩ [i]
  have hs : ContDiff ℝ ∞ (labelSystem ε p a) := contDiff_pi.2 fun i => by
    have h1 : ContDiff ℝ ∞ fun z : (Fin n → V) × (Fin n → ℝ) => ∫ y, labelProb ε z y i • (1 : ℝ) ∂p.meas := contDiff_infty.2 fun N => by
      simpa [softProd, labelProb] using contDiff_integral_softProd p hp (continuous_exponentMap n ε) (norm_exponentMap_le n ε) N ℝ (fun _ => 1)
        continuous_const ⟨1, 0, fun y => by simp⟩ [i]
    have h2 : ContDiff ℝ ∞ fun z : (Fin n → V) × (Fin n → ℝ) => ∑ j, z.2 j := ContDiff.sum fun j _ => contDiff_pi.1 contDiff_snd j
    exact (h1.sub contDiff_const).add (contDiff_const.mul h2)
  refine contDiff_pi.2 fun i => ContDiff.sub ?_ ?_
  · have : NeZero n := ⟨fun h => (h ▸ i).elim0⟩
    refine contDiff_iff_contDiffAt.2 fun u => ?_
    obtain ⟨b, hb⟩ := exists_labelSystem_eq_zero ε p ha u
    have h1 : ContDiffAt ℝ ∞ (labelSystem ε p a) (u, b) := hs.contDiffAt
    have h2 := isInvertible_fderiv_labelSystem ε p a (u, b)
    have h3 := h1.contDiffAt_implicitFunction (by simp) h2
    have h4 : ContDiffAt ℝ ∞ (fun u' => (a.1 i)⁻¹ • ∫ y, labelProb ε (u', h1.implicitFunction (by simp) h2 u') y i • y ∂p.meas) u :=
      ((hm i).contDiffAt.comp u (contDiffAt_id.prodMk h3)).const_smul _
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [h1.eventually_apply_implicitFunction (by simp) h2] with u' hu'
    exact condMean_eq_of_labelSystem ha (hu'.trans hb) i
  · have hT : ∀ j, ContDiff ℝ ∞ fun u : Fin n → V => optimalTable ε a.1 a.1 (fun i j => ⟪u i, u j⟫) i j := fun j =>
      (((contDiff_optimalTable_inner (V := V) ε ha ha a.2.2 a.2.2).1 i j).comp (contDiff_id.prodMk contDiff_id)).of_le le_top
    have e : (fun u : Fin n → V => condMean ε (discrete a u) (discrete a u) (u i)) = fun u : Fin n → V =>
        (a.1 i)⁻¹ • ∑ j, optimalTable ε a.1 a.1 (fun i j => ⟪u i, u j⟫) i j • u j := by
      funext u
      obtain ⟨f, g, h, hf, hg⟩ := exists_isDualPair_weightedPoints (ε := ε) ha ha a.2.2 a.2.2 (discrete_meas a u) (discrete_meas a u)
      rw [h.condMean_eq, forall_of_ae_discrete ha h.ae_rowLaw_eq i, integral_withDensity_eq_integral_toReal_smul
        (by have := h.measurable_right; fun_prop) (ae_of_all _ fun z => ENNReal.ofReal_lt_top), discrete_meas, weightedPoints,
        integral_finsetSum_measure fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (a.2.1 j), ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_smul,
        smul_smul, hf, hg, optimalTable, gibbsTable]
      congr 1
      field_simp [(ha i).ne']
    change ContDiff ℝ ∞ fun u : Fin n → V => condMean ε (discrete a u) (discrete a u) (u i)
    rw [e]
    exact (ContDiff.sum fun j _ => (hT j).smul (contDiff_pi.1 contDiff_id j)).const_smul _

end SGF
