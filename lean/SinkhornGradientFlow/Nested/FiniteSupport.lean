module
public import SinkhornGradientFlow.Nested.TransferSteps
public import SinkhornGradientFlow.Flow.Laws
public import SinkhornGradientFlow.Flow.CharacteristicFlow
public import SinkhornGradientFlow.Flow.Support

/-! # N117, l. 5068–5074: finitely supported initial laws do not converge to the target -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m : ℝ} {p : PTwo V}

/-- N117, l. 5070–5071: if `q_0` is supported on at most `N` points, then so is `q_t` for every `t ≥ 0` -/
theorem IsFlow.exists_finset_support {ε : ℝ → Coeff} (hε : Continuous ε) (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo V}
    (hq : IsFlow ε p q) {N : ℕ} (h0 : ∃ F : Finset V, F.card ≤ N ∧ (q 0).meas (F : Set V)ᶜ = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∃ F : Finset V, F.card ≤ N ∧ (q t).meas (F : Set V)ᶜ = 0 := by
  classical
  obtain ⟨F, hF, h⟩ := h0
  obtain ⟨-, Φ, -, -, -, -, h1, -, -, -, h2, -⟩ := characteristic_flow.{0} hε hp hq
  have hΦ : Measurable (Φ t) := (h1 t ht).1.continuous.measurable
  refine ⟨F.image (Φ t), Finset.card_image_le.trans hF, ?_⟩
  rw [h2 t ht, Measure.map_apply hΦ (Finset.measurableSet _).compl]
  have hsub : Φ t ⁻¹' ((F.image (Φ t) : Finset V) : Set V)ᶜ ⊆ (F : Set V)ᶜ := fun x hx hxF =>
    hx (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hxF)))
  exact measure_mono_null hsub h

omit [FiniteDimensional ℝ V] in
/-- N117, l. 5071–5074: laws supported on at most `N` points do not converge weakly to a law which charges every nonempty
open set. The argument is that of the text, with `N + 1` disjoint open balls -/
theorem not_tendsto_of_finset_support [Nontrivial V] (hp : ∀ G : Set V, IsOpen G → G.Nonempty → 0 < p.meas G) {N : ℕ}
    {ι : Type*} {l : Filter ι} [l.NeBot] {ν : ι → PTwo V} (hν : ∀ᶠ i in l, ∃ F : Finset V, F.card ≤ N ∧ (ν i).meas (F : Set V)ᶜ = 0) :
    ¬ Tendsto (fun i => (ν i : ProbabilityMeasure V)) l (𝓝 (p : ProbabilityMeasure V)) := by
  classical
  intro h
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  set G : Fin (N + 1) → Set V := fun k => Metric.ball ((k : ℝ) • e) (‖e‖ / 2) with hG
  have he0 : 0 < ‖e‖ := norm_pos_iff.2 he
  have hdis : ∀ i j : Fin (N + 1), i ≠ j → Disjoint (G i) (G j) := fun i j hij => by
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, add_halves]
    have : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      have h1 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := fun h2 => hij (Fin.ext (by omega))
      exact_mod_cast Int.one_le_abs h1
    calc ‖e‖ = 1 * ‖e‖ := (one_mul _).symm
      _ ≤ _ := by rw [Real.norm_eq_abs]; gcongr
  have hch : ∀ k : Fin (N + 1), ∀ᶠ i in l, 0 < (ν i).meas (G k) := fun k => by
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (G := G k) Metric.isOpen_ball
    exact eventually_lt_of_lt_liminf ((hp _ Metric.isOpen_ball ⟨_, Metric.mem_ball_self (by positivity)⟩).trans_le h1)
  obtain ⟨i, hi, F, hF, hF0⟩ := ((eventually_all.2 hch).and hν).exists
  have hpt : ∀ k, ∃ x ∈ F, x ∈ G k := fun k => by
    by_contra hcon
    push Not at hcon
    have hsub : G k ⊆ (F : Set V)ᶜ := fun x hx hxF => hcon x (Finset.mem_coe.1 hxF) hx
    exact (hi k).ne' (measure_mono_null hsub hF0)
  choose x hx hxG using hpt
  have hinj : Function.Injective x := fun a b hab => by
    by_contra hne
    exact (hdis a b hne).le_bot ⟨hxG a, hab ▸ hxG b⟩
  have h2 := Finset.card_le_card (s := Finset.univ.image x) (t := F) (by intro y hy; simp at hy; obtain ⟨a, rfl⟩ := hy; exact hx a)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- a strongly log-concave target charges every nonempty open set, l. 5072 -/
theorem IsStronglyLogConcave.measure_pos (hm : 0 < m) (hp : IsStronglyLogConcave m p) (G : Set V) (hG : IsOpen G) (hne : G.Nonempty) :
    0 < p.meas G := by
  obtain ⟨U, hU, h1, h2⟩ := hp
  have hac : (volume : Measure V) ≪ p.meas := by
    rw [h2]; exact absolutelyContinuous_tilted (target_moments hm hU h1).1
  exact pos_iff_ne_zero.2 fun h => (hG.measure_pos volume hne).ne' (hac h)

/-- **N117, l. 5068–5074**: the flow from a finitely supported law does not converge to `p`, and such initial laws exist in every
ball about `p`. So local convergence to `p` fails if the initial laws are not required to have a density -/
theorem finite_support_obstruction [Nontrivial V] (ε : Coeff) (hm : 0 < m) (hp : IsStronglyLogConcave m p) :
    (∀ (N : ℕ) (q : ℝ → PTwo V), IsFlow (fun _ => ε) p q → (∃ F : Finset V, F.card ≤ N ∧ (q 0).meas (F : Set V)ᶜ = 0) →
      (∀ t : ℝ, 0 ≤ t → ∃ F : Finset V, F.card ≤ N ∧ (q t).meas (F : Set V)ᶜ = 0) ∧ ¬ Tendsto q atTop (𝓝 p)) ∧
    ∀ r : ℝ, 0 < r → ∃ q : ℝ → PTwo V, IsFlow (fun _ => ε) p q ∧ (∃ F : Finset V, (q 0).meas (F : Set V)ᶜ = 0) ∧
      dist (q 0) p < r ∧ ¬ Tendsto q atTop (𝓝 p) := by
  have hp' := hp.hasGaussianMoment hm
  have key : ∀ (N : ℕ) (q : ℝ → PTwo V), IsFlow (fun _ => ε) p q → (∃ F : Finset V, F.card ≤ N ∧ (q 0).meas (F : Set V)ᶜ = 0) →
      (∀ t : ℝ, 0 ≤ t → ∃ F : Finset V, F.card ≤ N ∧ (q t).meas (F : Set V)ᶜ = 0) ∧ ¬ Tendsto q atTop (𝓝 p) := by
    intro N q hq h0
    have h1 : ∀ t : ℝ, 0 ≤ t → ∃ F : Finset V, F.card ≤ N ∧ (q t).meas (F : Set V)ᶜ = 0 :=
      fun t ht => hq.exists_finset_support continuous_const hp' h0 ht
    refine ⟨h1, fun h => ?_⟩
    have hw : Continuous fun q : PTwo V => (q : ProbabilityMeasure V) := WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)
    exact not_tendsto_of_finset_support (hp.measure_pos hm) ((eventually_ge_atTop (0 : ℝ)).mono h1) ((hw.tendsto p).comp h)
  refine ⟨key, fun r hr => ?_⟩
  have hp2 := hp'
  obtain ⟨b, hb, hI⟩ := hp2
  set K : ℝ≥0 := (∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂p.meas).toNNReal with hK
  have hKt : ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂p.meas ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun y => (Real.exp_pos _).le)]; exact ENNReal.ofReal_ne_top
  obtain ⟨T, hT, hTf, -, hTp⟩ := exists_rounding (V := V) hb K hr
  obtain ⟨t1, t2⟩ := hTp p (show ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂p.meas ≤ (K : ℝ≥0∞) by rw [hK, ENNReal.coe_toNNReal hKt])
  have hT2 : MemLp T 2 p.meas := by
    obtain ⟨C, hC⟩ := hTf.isBounded.exists_norm_le
    exact (memLp_top_of_bound hT.aestronglyMeasurable C (ae_of_all _ fun y => hC _ (mem_range_self y))).mono_exponent le_top
  have hc2 : p.meas.map (hT2.toLp T) = p.meas.map T := Measure.map_congr hT2.coeFn_toLp
  obtain ⟨q, hq, hq0⟩ := exists_isFlow (ε := fun _ => ε) continuous_const hm hp (lawOf (hT2.toLp T))
  have hF : (q 0).meas (hTf.toFinset : Set V)ᶜ = 0 := by
    rw [hq0, lawOf_meas, hc2, Measure.map_apply hT (Finset.measurableSet _).compl]
    have e : T ⁻¹' (hTf.toFinset : Set V)ᶜ = ∅ := by ext x; simp
    rw [e, measure_empty]
  refine ⟨q, hq, ⟨_, hF⟩, ?_, (key _ q hq ⟨_, le_rfl, hF⟩).2⟩
  have h1 := dist_lawOf_le (hT2.toLp T) (idLp p)
  rw [lawOf_idLp, ← hq0] at h1
  refine h1.trans_lt (lt_of_pow_lt_pow_left₀ 2 hr.le ?_)
  rw [norm_sq_eq_integral]
  refine lt_of_eq_of_lt (integral_congr_ae ?_) t2
  filter_upwards [Lp.coeFn_sub (hT2.toLp T) (idLp p), hT2.coeFn_toLp, coeFn_idLp p] with y a1 a2 a3
  rw [a1, Pi.sub_apply, a2, a3, norm_sub_rev]

end SGF
