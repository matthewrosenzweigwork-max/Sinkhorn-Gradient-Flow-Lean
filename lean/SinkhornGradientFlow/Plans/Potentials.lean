module
public import SinkhornGradientFlow.Plans.DensityCoupling
import TauCeti.MeasureTheory.OptimalTransport.Entropic.SchroedingerSystem

/-! # Existence of dual potentials for an integrable cost

For probability measures `μ`, `ν` on arbitrary measurable spaces and a measurable cost `0 ≤ c ∈ L¹(μ ⊗ ν)` there are
measurable `φ`, `ψ` such that `e^{φ(x) + ψ(y) - c(x,y)} (μ ⊗ ν)` is a coupling of `μ` and `ν`
(`exists_potentials`). This is the representation (gibbs) of the manuscript (line 2430), quoted there from the
literature. TauCeti has the case of a bounded cost; here the costs `min c n` are used, the square roots of the
densities are Cauchy in `L²(μ ⊗ ν)`, and one-sided bounds on the potentials keep the limit density positive. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

/-- a sequence in `L²` whose squared increments are dominated by those of a bounded real sequence converges -/
theorem exists_tendsto_eLpNorm_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ → Ω → ℝ} {s : ℕ → ℝ}
    (hr : ∀ n, MemLp (r n) 2 P) (hs : BddAbove (range s))
    (h : ∀ m n, m ≤ n → ∫ z, (r n z - r m z) ^ 2 ∂P ≤ s n - s m) :
    ∃ r', MemLp r' 2 P ∧ Tendsto (fun n => eLpNorm (r n - r') 2 P) atTop (𝓝 0) := by
  have hmono : Monotone s := fun m n hmn => by
    have := (integral_nonneg fun z => sq_nonneg (r n z - r m z)).trans (h m n hmn)
    linarith
  have hsc := (tendsto_atTop_ciSup hmono hs).cauchySeq
  have hd : ∀ m n, m ≤ n → dist ((hr n).toLp) ((hr m).toLp) ^ 2 ≤ s n - s m := fun m n hmn => by
    rw [dist_eq_norm, ← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (h m n hmn)
    filter_upwards [((hr n).sub (hr m)).coeFn_toLp] with z hz
    simp [hz, sq]
  have hC : CauchySeq fun n => (hr n).toLp := by
    refine Metric.cauchySeq_iff'.2 fun e he => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hsc (e ^ 2) (by positivity)
    refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 he.le ((hd N n hn).trans_lt ?_)⟩
    exact (le_abs_self _).trans_lt (hN n hn)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨g, Lp.memLp g, ?_⟩
  have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hg
  refine this.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [(hr n).coeFn_toLp] with z hz
  simp [hz]

/-- set integrals of squares are continuous for convergence in `L²` -/
theorem tendsto_setLIntegral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ → Ω → ℝ} {r' : Ω → ℝ}
    (hr : ∀ n, MemLp (r n) 2 P) (hr' : MemLp r' 2 P) (hlim : Tendsto (fun n => eLpNorm (r n - r') 2 P) atTop (𝓝 0))
    (S : Set Ω) : Tendsto (fun n => ∫⁻ z in S, ENNReal.ofReal (r n z ^ 2) ∂P) atTop
      (𝓝 (∫⁻ z in S, ENNReal.ofReal (r' z ^ 2) ∂P)) := by
  have key : ∀ {f : Ω → ℝ}, MemLp f 2 P → ∫⁻ z in S, ENNReal.ofReal (f z ^ 2) ∂P = eLpNorm f 2 (P.restrict S) ^ 2 := by
    intro f hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable.restrict,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, Nat.cast_ofNat, one_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, inv_mul_cancel₀, ENNReal.rpow_one]
    refine lintegral_congr fun z => ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
  rw [key hr']
  simp_rw [fun n => key (hr n)]
  refine (ENNReal.continuous_pow 2).continuousAt.tendsto.comp ?_
  have hd : Tendsto (fun n => eLpNorm (r n - r') 2 (P.restrict S)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
  have ha := (hr'.restrict S).eLpNorm_ne_top
  have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm r' 2 (P.restrict S))) hd (.inl ha)
  have h2 := (tendsto_const_nhds (x := eLpNorm r' 2 (P.restrict S))).add hd
  rw [tsub_zero] at h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n => ?_) fun n => ?_
  · have := eLpNorm_sub_le (μ := P.restrict S) (p := 2) (f := r n) (g := r n - r') (by norm_num)
    rw [sub_sub_cancel] at this
    exact tsub_le_iff_right.2 this
  · have := eLpNorm_add_le (μ := P.restrict S) (p := 2) (f := r') (g := r n - r') (by norm_num)
    rwa [add_sub_cancel] at this

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : X × Y → ℝ}

/-- bounded potentials for a bounded cost, normalised by `∫ ψ dν = 0` -/
theorem exists_potentials_of_bounded {M : ℝ} (hc : Measurable c) (hM : ∀ z, |c z| ≤ M) :
    ∃ (φ : X → ℝ) (ψ : Y → ℝ) (C : ℝ), Measurable φ ∧ Measurable ψ ∧ (∀ x, |φ x| ≤ C) ∧ (∀ y, |ψ y| ≤ C) ∧
      ∫ y, ψ y ∂ν = 0 ∧
      IsCoupling ((μ.prod ν).withDensity fun z => ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 - c z))) μ ν := by
  obtain ⟨φ, ψ, C, hφ, hψ, hφC, hψC, h⟩ := exists_isCoupling_withDensity_exp_add (μ := μ) (ν := ν)
    (by simp) hc.neg (g := fun z => -c z) (M := M) (by simpa using hM)
  have hi : Integrable ψ ν := .of_bound hψ.aestronglyMeasurable C (ae_of_all _ hψC)
  set a := ∫ y, ψ y ∂ν
  refine ⟨fun x => φ x + a, fun y => ψ y - a, C + |a|, hφ.add_const _, hψ.sub_const _,
    fun x => (abs_add_le _ _).trans (by gcongr; exact hφC x), fun y => (abs_sub _ _).trans (by gcongr; exact hψC y),
    by rw [integral_sub hi (integrable_const _)]; simp [a], ?_⟩
  convert h using 6 with z
  ring

theorem sq_exp_half_sub_le (u v : ℝ) :
    (Real.exp (u / 2) - Real.exp (v / 2)) ^ 2 ≤ Real.exp v - Real.exp u - Real.exp u * (v - u) := by
  have h1 : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp v = Real.exp (v / 2) * Real.exp (v / 2) := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (v / 2) = Real.exp (u / 2) * Real.exp ((v - u) / 2) := by rw [← Real.exp_add]; ring_nf
  have h4 := mul_nonneg (mul_self_nonneg (Real.exp (u / 2)))
    (sub_nonneg.2 (Real.add_one_le_exp ((v - u) / 2)))
  rw [h1, h2, h3]
  nlinarith

/-- comparison of the bounded potentials of two ordered costs -/
theorem integral_sq_sub_le_of_le {c₁ c₂ : X × Y → ℝ} {φ₁ φ₂ : X → ℝ} {ψ₁ ψ₂ : Y → ℝ}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) (hle : ∀ z, c₁ z ≤ c₂ z)
    (hφ₁ : Measurable φ₁) (hψ₁ : Measurable ψ₁) (hφ₂ : Measurable φ₂) (hψ₂ : Measurable ψ₂)
    (iφ₁ : Integrable φ₁ μ) (iψ₁ : Integrable ψ₁ ν) (iφ₂ : Integrable φ₂ μ) (iψ₂ : Integrable ψ₂ ν)
    (h₁ : IsCoupling ((μ.prod ν).withDensity fun z => ENNReal.ofReal (Real.exp (φ₁ z.1 + ψ₁ z.2 - c₁ z))) μ ν)
    (h₂ : IsCoupling ((μ.prod ν).withDensity fun z => ENNReal.ofReal (Real.exp (φ₂ z.1 + ψ₂ z.2 - c₂ z))) μ ν) :
    ∫ z, (Real.exp ((φ₂ z.1 + ψ₂ z.2 - c₂ z) / 2) - Real.exp ((φ₁ z.1 + ψ₁ z.2 - c₁ z) / 2)) ^ 2 ∂μ.prod ν ≤
      (∫ x, φ₂ x ∂μ + ∫ y, ψ₂ y ∂ν) - (∫ x, φ₁ x ∂μ + ∫ y, ψ₁ y ∂ν) := by
  have p₁ := h₁.isProbabilityMeasure
  have p₂ := h₂.isProbabilityMeasure
  have one : ∀ {φ : X → ℝ} {ψ : Y → ℝ} {c : X × Y → ℝ}, Measurable φ → Measurable ψ → Measurable c →
      IsProbabilityMeasure ((μ.prod ν).withDensity fun z => ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 - c z))) →
      Integrable (fun z => Real.exp (φ z.1 + ψ z.2 - c z)) (μ.prod ν) ∧
        ∫ z, Real.exp (φ z.1 + ψ z.2 - c z) ∂μ.prod ν = 1 := by
    intro φ ψ c hφ hψ hc hp
    have hD : Measurable fun z : X × Y => Real.exp (φ z.1 + ψ z.2 - c z) := by fun_prop
    have h0 : ∀ z : X × Y, 0 ≤ Real.exp (φ z.1 + ψ z.2 - c z) := fun z => (Real.exp_pos _).le
    constructor
    · simpa using (integrable_withDensity_ofReal_iff hD h0 (f := fun _ => 1)).1 (integrable_const _)
    · have := integral_withDensity_ofReal (P := μ.prod ν) hD h0 (f := fun _ => 1)
      simpa using this.symm
  obtain ⟨i₁, e₁⟩ := one hφ₁ hψ₁ hc₁ p₁
  obtain ⟨i₂, e₂⟩ := one hφ₂ hψ₂ hc₂ p₂
  have hD : Measurable fun z : X × Y => Real.exp (φ₂ z.1 + ψ₂ z.2 - c₂ z) := by fun_prop
  have h0 : ∀ z : X × Y, 0 ≤ Real.exp (φ₂ z.1 + ψ₂ z.2 - c₂ z) := fun z => (Real.exp_pos _).le
  have iφ := h₂.integrable_comp_fst (iφ₁.sub iφ₂)
  have iψ := h₂.integrable_comp_snd (iψ₁.sub iψ₂)
  have i₃ := (integrable_withDensity_ofReal_iff hD h0).1 (iφ.add iψ)
  have e₃ := integral_withDensity_ofReal (P := μ.prod ν) hD h0
    (f := fun z => (φ₁ - φ₂) z.1 + (ψ₁ - ψ₂) z.2)
  rw [integral_add iφ iψ, h₂.integral_comp_fst (iφ₁.sub iφ₂).1, h₂.integral_comp_snd (iψ₁.sub iψ₂).1,
    integral_sub' iφ₁ iφ₂, integral_sub' iψ₁ iψ₂] at e₃
  calc _ ≤ ∫ z, (Real.exp (φ₁ z.1 + ψ₁ z.2 - c₁ z) - Real.exp (φ₂ z.1 + ψ₂ z.2 - c₂ z) -
        Real.exp (φ₂ z.1 + ψ₂ z.2 - c₂ z) * ((φ₁ - φ₂) z.1 + (ψ₁ - ψ₂) z.2)) ∂μ.prod ν := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) ((i₁.sub i₂).sub i₃)
          (ae_of_all _ fun z => (sq_exp_half_sub_le _ _).trans ?_)
        simp only [Pi.sub_apply]
        gcongr
        linarith [hle z]
    _ = _ := by
        refine (integral_sub (i₁.sub i₂) i₃).trans ?_
        rw [integral_sub' i₁ i₂, e₁, e₂]
        simp only [Pi.add_apply]
        rw [← e₃]
        ring

/-- one-sided bounds on normalised potentials -/
theorem ae_potential_le {φ : X → ℝ} {ψ : Y → ℝ} {c' : X × Y → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hc' : Measurable c') (hle : ∀ z, c' z ≤ c z) (hci : Integrable c (μ.prod ν)) (iψ : Integrable ψ ν)
    (h : IsCoupling ((μ.prod ν).withDensity fun z => ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 - c' z))) μ ν) :
    ∀ᵐ x ∂μ, φ x + ∫ y, ψ y ∂ν ≤ ∫ y, c (x, y) ∂ν := by
  filter_upwards [ae_lintegral_row_eq_one (by fun_prop) h, hci.prod_right_ae] with x hx hcx
  have hint : Integrable (fun y => Real.exp (φ x + ψ y - c' (x, y))) ν := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le)]
    exact hx ▸ ENNReal.one_lt_top
  have h1 : ∫ y, Real.exp (φ x + ψ y - c' (x, y)) ∂ν = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (by fun_prop), hx]; rfl
  have hs : Integrable (fun y => (1 + φ x) + ψ y) ν := (integrable_const _).add iψ
  have h2 : ∫ y, (((1 + φ x) + ψ y) - c (x, y)) ∂ν ≤ ∫ y, Real.exp (φ x + ψ y - c' (x, y)) ∂ν := by
    refine integral_mono (hs.sub hcx) hint fun y => ?_
    have := Real.add_one_le_exp (φ x + ψ y - c' (x, y))
    simp only
    linarith [hle (x, y)]
  rw [integral_sub hs hcx, integral_add (integrable_const _) iψ, h1] at h2
  simp at h2
  linarith

/-- **Existence of potentials.** For a measurable cost `0 ≤ c ∈ L¹(μ ⊗ ν)` some measure
`e^{φ(x) + ψ(y) - c(x,y)} (μ ⊗ ν)` is a coupling of `μ` and `ν`. -/
theorem exists_potentials (hc : Measurable c) (hc0 : ∀ z, 0 ≤ c z) (hci : Integrable c (μ.prod ν)) :
    ∃ (φ : X → ℝ) (ψ : Y → ℝ), Measurable φ ∧ Measurable ψ ∧
      IsCoupling ((μ.prod ν).withDensity fun z => ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 - c z))) μ ν := by
  have hcn : ∀ n : ℕ, Measurable fun z => min (c z) n := fun n => hc.min measurable_const
  choose φ ψ C hφ hψ hφC hψC hψ0 hπ using fun n : ℕ => exists_potentials_of_bounded (μ := μ) (ν := ν) (hcn n)
    (M := n) fun z => by rw [abs_of_nonneg (le_min (hc0 z) n.cast_nonneg)]; exact min_le_right _ _
  have iφ : ∀ n, Integrable (φ n) μ := fun n => .of_bound (hφ n).aestronglyMeasurable _ (ae_of_all _ (hφC n))
  have iψ : ∀ n, Integrable (ψ n) ν := fun n => .of_bound (hψ n).aestronglyMeasurable _ (ae_of_all _ (hψC n))
  set r : ℕ → X × Y → ℝ := fun n z => Real.exp ((φ n z.1 + ψ n z.2 - min (c z) n) / 2) with hrdef
  set s : ℕ → ℝ := fun n => ∫ x, φ n x ∂μ
  have hrm : ∀ n, Measurable (r n) := fun n => by have := hcn n; fun_prop
  -- the one-sided bounds
  have bφ : ∀ n, ∀ᵐ x ∂μ, φ n x ≤ ∫ y, c (x, y) ∂ν := fun n => by
    simpa [hψ0 n] using ae_potential_le (hφ n) (hψ n) (hcn n) (fun z => min_le_left _ _) hci (iψ n) (hπ n)
  have bψ : ∀ n, ∀ᵐ y ∂ν, ψ n y + s n ≤ ∫ x, c (x, y) ∂μ := fun n => by
    refine ae_potential_le (c := fun z => c z.swap) (c' := fun z => min (c z.swap) n) (hψ n) (hφ n)
      ((hcn n).comp measurable_swap) (fun z => min_le_left _ _) hci.swap (iφ n) ?_
    convert isCoupling_withDensity_swap (by have := hcn n; fun_prop) (hπ n) using 6 with z
    simp [add_comm]
  have hsle : ∀ n, s n ≤ ∫ x, ∫ y, c (x, y) ∂ν ∂μ := fun n =>
    integral_mono_ae (iφ n) hci.integral_prod_left (bφ n)
  -- convergence of the square roots of the densities
  have hr2 : ∀ n, MemLp (r n) 2 (μ.prod ν) := fun n => by
    refine .of_bound (hrm n).aestronglyMeasurable (Real.exp ((C n + C n) / 2)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.2 ?_
    have h1 := (abs_le.1 (hφC n z.1)).2
    have h2 := (abs_le.1 (hψC n z.2)).2
    have h3 := le_min (hc0 z) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hcmp : ∀ m n, m ≤ n → ∫ z, (r n z - r m z) ^ 2 ∂μ.prod ν ≤ s n - s m := fun m n hmn => by
    have := integral_sq_sub_le_of_le (hcn m) (hcn n) (fun z => min_le_min_left _ (Nat.cast_le.2 hmn)) (hφ m)
      (hψ m) (hφ n) (hψ n) (iφ m) (iψ m) (iφ n) (iψ n) (hπ m) (hπ n)
    simpa [hψ0] using this
  obtain ⟨r', hr', hlim⟩ := exists_tendsto_eLpNorm_of_sq_le hr2 ⟨_, by rintro _ ⟨n, rfl⟩; exact hsle n⟩ hcmp
  -- a subsequence converges almost everywhere, and the limit is positive by Fatou's lemma
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim).exists_seq_tendsto_ae
  set A : X × Y → ℝ := fun z => ∫ y, c (z.1, y) ∂ν + ∫ x, c (x, z.2) ∂μ
  have hA : Integrable A (μ.prod ν) :=
    (hci.integral_prod_left.comp_fst ν).add (hci.integral_prod_right.comp_snd μ)
  have hsum : ∀ n, Integrable (fun z : X × Y => φ n z.1 + ψ n z.2) (μ.prod ν) := fun n =>
    ((iφ n).comp_fst ν).add ((iψ n).comp_snd μ)
  have hFatou : ∀ᵐ z ∂μ.prod ν,
      liminf (fun i => ENNReal.ofReal (A z - s 0 - (φ (ns i) z.1 + ψ (ns i) z.2))) atTop < ⊤ := by
    have hs0 : ∀ n, s 0 ≤ s n := fun n => by
      have := (integral_nonneg fun z => sq_nonneg (r n z - r 0 z)).trans (hcmp 0 n n.zero_le)
      linarith
    refine ae_lt_top' (by fun_prop) (ne_top_of_le_ne_top (b := ENNReal.ofReal (∫ z, (A z - s 0) ∂μ.prod ν - s 0))
      ENNReal.ofReal_ne_top ((lintegral_liminf_le' fun i => by fun_prop).trans
        (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)))
    obtain ⟨i, hi⟩ := hb.exists
    refine hi.trans ?_
    have hint : Integrable (fun z => A z - s 0 - (φ (ns i) z.1 + ψ (ns i) z.2)) (μ.prod ν) :=
      (hA.sub (integrable_const (s 0))).sub (hsum (ns i))
    rw [← ofReal_integral_eq_lintegral_ofReal hint ?_]
    · refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ∫ z, (φ (ns i) z.1 + ψ (ns i) z.2) ∂μ.prod ν = s (ns i) := by
        rw [integral_add ((iφ _).comp_fst ν) ((iψ _).comp_snd μ), integral_fun_fst, integral_fun_snd]
        simp [hψ0, s]
      refine (integral_sub (hA.sub (integrable_const (s 0))) (hsum (ns i))).trans_le ?_
      rw [h1]
      exact sub_le_sub_left (hs0 _) _
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (bφ (ns i)),
        Measure.quasiMeasurePreserving_snd.ae (bψ (ns i))] with z h1 h2
      have := hs0 (ns i)
      simp only [Pi.zero_apply, A]
      linarith
  have hpos : ∀ᵐ z ∂μ.prod ν, Tendsto (fun i => φ (ns i) z.1 + ψ (ns i) z.2) atTop
      (𝓝 (2 * Real.log (r' z) + c z)) ∧ 0 < r' z := by
    filter_upwards [hae, hFatou] with z hz hF
    have hmin : Tendsto (fun i => min (c z) (ns i : ℕ)) atTop (𝓝 (c z)) := by
      obtain ⟨N, hN⟩ := exists_nat_ge (c z)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with i hi
      have : (N : ℝ) ≤ ns i := Nat.cast_le.2 (hi.trans (hns.id_le i))
      rw [min_eq_left (hN.trans this)]
    have hlog : ∀ i, Real.log (r (ns i) z) = (φ (ns i) z.1 + ψ (ns i) z.2 - min (c z) (ns i : ℕ)) / 2 :=
      fun i => Real.log_exp _
    have hrpos : 0 < r' z := by
      refine lt_of_le_of_ne (ge_of_tendsto' hz fun i => (Real.exp_pos _).le) fun h0 => hF.ne ?_
      have h1 : Tendsto (fun i => Real.log (r (ns i) z)) atTop atBot :=
        Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
          ⟨h0 ▸ hz, Eventually.of_forall fun i => Real.exp_pos _⟩)
      refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal_atTop.comp ?_)
      have h2 : Tendsto (fun i => -2 * Real.log (r (ns i) z) + (A z - s 0 - c z)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (h1.const_mul_atBot_of_neg (by norm_num))
      refine tendsto_atTop_mono (fun i => ?_) h2
      rw [hlog]
      linarith [min_le_left (c z) (ns i : ℕ)]
    refine ⟨?_, hrpos⟩
    have := (((Real.continuousAt_log hrpos.ne').tendsto.comp hz).const_mul 2).add hmin
    refine this.congr fun i => ?_
    simp only [Function.comp_apply, hlog]
    ring
  obtain ⟨φ', ψ', hφ', hψ', hadd⟩ := exists_add_of_tendsto_add (fun i => hφ (ns i)) (fun i => hψ (ns i))
    (hpos.mono fun z hz => hz.1)
  refine ⟨φ', ψ', hφ', hψ', ?_⟩
  have hdens : (μ.prod ν).withDensity (fun z => ENNReal.ofReal (Real.exp (φ' z.1 + ψ' z.2 - c z))) =
      (μ.prod ν).withDensity fun z => ENNReal.ofReal (r' z ^ 2) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hpos, hadd] with z h1 h2
    rw [← h2, add_sub_cancel_right, mul_comm, ← Real.rpow_def_of_pos h1.2, Real.rpow_two]
  have hsq : ∀ n z, r n z ^ 2 = Real.exp (φ n z.1 + ψ n z.2 - min (c z) n) := fun n z => by
    rw [hrdef, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hT : ∀ S : Set (X × Y), MeasurableSet S → Tendsto (fun n : ℕ => ((μ.prod ν).withDensity
      fun z => ENNReal.ofReal (Real.exp (φ n z.1 + ψ n z.2 - min (c z) n))) S) atTop
      (𝓝 (((μ.prod ν).withDensity fun z => ENNReal.ofReal (r' z ^ 2)) S)) := fun S hS => by
    simp only [withDensity_apply _ hS, ← hsq]
    exact tendsto_setLIntegral_sq hr2 hr' hlim S
  rw [hdens]
  refine isCoupling_of_measure_prod_univ_of_measure_univ_prod (fun a ha => ?_) fun b hb => ?_
  · exact tendsto_nhds_unique (hT _ (ha.prod .univ))
      (tendsto_const_nhds.congr fun n => ((hπ n).measure_prod_univ ha).symm)
  · exact tendsto_nhds_unique (hT _ (MeasurableSet.univ.prod hb))
      (tendsto_const_nhds.congr fun n => ((hπ n).measure_univ_prod hb).symm)

end SGF
