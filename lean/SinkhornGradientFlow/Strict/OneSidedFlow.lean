module
public import SinkhornGradientFlow.Strict.SubgaussianRows
public import SinkhornGradientFlow.Flow.Tracking
public import SinkhornGradientFlow.Flow.Laws
public import SinkhornGradientFlow.Flow.Wellposed

/-! # Flows under a one-sided estimate (Corollary 5.4, l. 6133–6172)

Existence, uniqueness and convergence of the Euler iterates for a target for which the velocity is one-sided Lipschitz on every space of
labels. The convergence of the Euler scheme replaces the extraction of a limit by the theorem of Arzelà and Ascoli. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {K : ℝ}

/-- the one-sided estimate on every space of labels -/
@[expose] def IsOneSided (ε : Coeff) (p : PTwo V) (K : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Z : Lp V 2 P),
    ⟪X - Z, drift ε p X - drift ε p Z⟫ ≤ K * ‖X - Z‖ ^ 2

theorem HasSubgaussianRows.isOneSided {m : ℝ} (hm : 0 < m) (hp : HasSubgaussianRows ε p m) : IsOneSided ε p (m * ε.1)⁻¹ :=
  fun _ _ _ _ X Z => inner_sub_drift_sub_le_of_rows hm hp X Z

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem IsOneSided.exists_curve (h : IsOneSided ε p K) (hK : 0 ≤ K) (X₀ : Lp V 2 P) :
    ∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsCharacteristicCurve (fun _ => ε) p X := by
  obtain ⟨X, h1, h2, h3⟩ := exists_solution_of_oneSided (F := fun _ X => drift ε p X)
    (Real.sqrt_nonneg (∫ y, ‖y‖ ^ 2 ∂p.meas)) (continuous_uncurry_drift (ε := fun _ : ℝ => ε) continuous_const p)
    (fun t X _ => norm_drift_le ε p X) (fun T => ⟨K, hK, fun _ _ => h Ω P⟩) X₀
  exact ⟨X, h2, .of_eq_add_integral continuous_const h1.continuousOn fun t ht => by rw [h2]; exact h3 t ht⟩

theorem IsOneSided.curve_eqOn (h : IsOneSided ε p K) {X Y : ℝ → Lp V 2 P} (hX : IsCharacteristicCurve (fun _ => ε) p X)
    (hY : IsCharacteristicCurve (fun _ => ε) p Y) (h0 : X 0 = Y 0) : EqOn X Y (Ici 0) := fun t ht => by
  have := IsCharacteristicCurve.norm_sub_le_of_bound (T := t) (K := K) continuous_const (fun _ _ => h Ω P) hX hY t ⟨ht, le_rfl⟩
  rw [h0, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- existence of a flow -/
theorem IsOneSided.exists_isFlow (h : IsOneSided ε p K) (hK : 0 ≤ K) (q₀ : PTwo V) : ∃ q, IsFlow (fun _ => ε) p q ∧ q 0 = q₀ := by
  obtain ⟨X, h0, hX⟩ := h.exists_curve hK (idLp q₀)
  exact ⟨fun t => lawOf (X t), ⟨V, inferInstance, q₀.meas, inferInstance, X, hX, fun _ _ => rfl⟩,
    by simp only [h0, lawOf_idLp]⟩

/-- every flow is the law of the characteristic curve that starts at the identity of its initial law -/
theorem IsOneSided.flow_eq (h : IsOneSided ε p K) {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) {q₀ : PTwo V} (h0 : q 0 = q₀)
    {Z : ℝ → Lp V 2 q₀.meas} (hZ0 : Z 0 = idLp q₀) (hZ : IsCharacteristicCurve (fun _ => ε) p Z) {t : ℝ} (ht : 0 ≤ t) :
    q t = lawOf (Z t) := by
  obtain ⟨Ω, _, P, _, W, hW, hWq⟩ := hq
  have hφ : MeasurePreserving (W 0) P q₀.meas := by
    rw [← h0, hWq 0 le_rfl]; exact measurePreserving_lawOf (W 0)
  have e0 : W 0 = Lp.compMeasurePreserving (W 0) hφ (Z 0) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (Z 0) hφ, hφ.quasiMeasurePreserving.ae (hZ0 ▸ coeFn_idLp q₀)] with w h1 h2
    rw [h1, Function.comp_apply, h2]
  rw [hWq t ht, h.curve_eqOn hW (hZ.comp continuous_const hφ) e0 ht, lawOf_compMeasurePreserving]

/-- uniqueness of flows -/
theorem IsOneSided.flow_eqOn (h : IsOneSided ε p K) (hK : 0 ≤ K) {q q' : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q)
    (hq' : IsFlow (fun _ => ε) p q') (h0 : q 0 = q' 0) : EqOn q q' (Ici 0) := fun t ht => by
  obtain ⟨Z, hZ0, hZ⟩ := h.exists_curve hK (idLp (q' 0))
  rw [h.flow_eq hq h0 hZ0 hZ ht, h.flow_eq hq' rfl hZ0 hZ ht]

/-- **the Euler iterates with equal steps converge to the flow** -/
theorem IsOneSided.tendsto_iterate (h : IsOneSided ε p K) (hK : 0 ≤ K) {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) {t : ℝ}
    (ht : 0 < t) : Tendsto (fun j : ℕ => iterate ε p (fun _ => t / (j + 1)) (q 0) (j + 1)) atTop (𝓝 (q t)) := by
  obtain ⟨Z, hZ0, hZ⟩ := h.exists_curve hK (idLp (q 0))
  set c := √(∫ y, ‖y‖ ^ 2 ∂p.meas) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (hZ.continuousOn.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
  set B := max (A + c) (Real.exp t * (‖Z 0‖ + c)) with hB
  have hB0 : 0 ≤ B := le_max_of_le_right (by positivity)
  set E : ℝ → ℝ := fun τ => (4 * K * τ ^ 2 * B ^ 2 + 4 * τ * B ^ 2 + 0 ^ 2) / (4 * K + 1) with hE
  -- the error of the scheme
  have key : ∀ j : ℕ, dist (iterate ε p (fun _ => t / (j + 1)) (q 0) (j + 1)) (q t) ^ 2 ≤
      Real.exp ((4 * K + 1) * t) * E (t / (j + 1)) := fun j => by
    set τ := t / ((j : ℝ) + 1) with hτ
    have hτ0 : 0 < τ := by positivity
    have hjτ : ((j : ℝ) + 1) * τ = t := by rw [hτ]; field_simp
    have htime : ∀ k : ℕ, time (fun _ => τ) k = k * τ := fun k => by simp [time]
    have hle : ∀ k ≤ j + 1, (k : ℝ) * τ ≤ t := fun k hk => by
      rw [← hjτ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ0.le
    have hE0 : 0 ≤ E τ := by rw [hE]; positivity
    have hstep : ∀ k ≤ j + 1, ‖labelIterate ε p (fun _ => τ) (Z 0) k - Z (k * τ)‖ ^ 2 + E τ ≤
        Real.exp ((4 * K + 1) * (k * τ)) * E τ := fun k => by
      induction k with
      | zero => intro _; simp [labelIterate_zero]
      | succ k ih =>
        intro hk
        have hk' : k ≤ j + 1 := by omega
        have hkt : 0 ≤ (k : ℝ) * τ := by positivity
        have hkt1 : (k : ℝ) * τ + τ ≤ t := by have := hle (k + 1) hk; push_cast at this; linarith
        set X := labelIterate ε p (fun _ => τ) (Z 0) k with hX
        have hXB : ‖drift ε p X‖ ≤ B := by
          have h1 := norm_labelIterate_le ε p (h := fun _ => τ) (fun _ => hτ0.le) (Z 0) k
          rw [htime] at h1
          refine (norm_drift_le ε p X).trans (h1.trans (le_max_of_le_right ?_))
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hle k hk')) (by positivity)
        have h2 := norm_step_sub_sq_le (F := fun X : Lp V 2 (q 0).meas => drift ε p X) hK (h V (q 0).meas)
          (Z := fun s => Z (k * τ + s)) (X := X) (G := drift ε p X) (h := τ) (τ := τ) (B := B) (θ := 0) hτ0.le le_rfl
          (hZ.continuousOn.comp (by fun_prop) fun s hs => add_nonneg hkt hs.1)
          (fun s hs => by
            have h2 : HasDerivWithinAt (fun s => (k : ℝ) * τ + s) 1 (Ici s) s := ((hasDerivAt_id s).const_add _).hasDerivWithinAt
            have h3 := (hZ.hasDerivWithinAt continuous_const (add_nonneg hkt hs.1)).scomp s h2
              fun u hu => add_nonneg hkt (hs.1.trans hu)
            rw [one_smul] at h3
            exact h3)
          (fun s hs => (norm_drift_le ε p _).trans (le_max_of_le_left
            (add_le_add (hA _ ⟨add_nonneg hkt hs.1, by linarith [hs.2]⟩) le_rfl))) hXB hXB (by simp)
        simp only [add_zero] at h2
        rw [labelIterate_succ, show ((k + 1 : ℕ) : ℝ) * τ = k * τ + τ by push_cast; ring]
        refine h2.trans ((mul_le_mul_of_nonneg_left (ih hk') (Real.exp_pos _).le).trans (le_of_eq ?_))
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have h4 := hstep (j + 1) le_rfl
    rw [show ((j + 1 : ℕ) : ℝ) * τ = t by push_cast; exact hjτ] at h4
    have h5 := dist_lawOf_le (labelIterate ε p (fun _ => τ) (Z 0) (j + 1)) (Z t)
    rw [lawOf_labelIterate, hZ0, lawOf_idLp, ← h.flow_eq hq rfl hZ0 hZ ht.le] at h5
    refine (pow_le_pow_left₀ dist_nonneg h5 2).trans ?_
    rw [← hZ0]
    linarith
  have h0 : Tendsto (fun j : ℕ => t / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
  have hEc : Continuous E := by rw [hE]; fun_prop
  have h6 : Tendsto (fun j : ℕ => √(Real.exp ((4 * K + 1) * t) * E (t / (j + 1)))) atTop (𝓝 0) := by
    have h7 := (Real.continuous_sqrt.tendsto _).comp (((hEc.tendsto 0).comp h0).const_mul (Real.exp ((4 * K + 1) * t)))
    have e : E 0 = 0 := by simp [hE]
    rw [e, mul_zero, Real.sqrt_zero] at h7
    exact h7
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun j => Real.le_sqrt_of_sq_le (key j)) h6

end SGF
