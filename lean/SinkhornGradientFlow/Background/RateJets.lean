module
public import SinkhornGradientFlow.Background.Rates
public import SinkhornGradientFlow.Background.FactorJets
public import SinkhornGradientFlow.Background.ExpSumJets

/-! # Jets with an exponential rate

Support for Lemma 8.3 (manuscript, Section 8.2, (sh:factor-bound) and (sh:loss), lines 10100 to 10297). `RateJet n L a s F`
says that the derivatives of `F` of order at most `n` are uniformly of order `exp (-s/a²)`. The logarithm keeps the rate,
a dilation costs its norm to the power `n`, and so does a weighted mean of exponentials. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff Nat RealInnerProductSpace
noncomputable section
namespace SGF
section calculus
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem jetLe_const (n : ℕ) (c : ℝ) (x : V) : JetLe n (fun _ : V => c) x |c| := fun j _ => by
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

/-- the constant of the logarithm -/
def logConst (n : ℕ) : ℝ := 2 + 2 ^ n * (n ! * (n ! * (1 / 2 : ℝ)⁻¹ ^ (n + 1)) * 2 ^ n)

theorem logConst_pos (n : ℕ) : 0 < logConst n := by unfold logConst; positivity

/-- the derivatives of `log F` for `F` close to one -/
theorem JetLe.log {n : ℕ} {F : V → ℝ} (hF : ContDiff ℝ ∞ F) {τ : ℝ} (h : ∀ x, JetLe n (fun x => F x - 1) x τ)
    (hτ : τ ≤ 1 / 2) (x : V) : JetLe n (fun x => Real.log (F x)) x (logConst n * τ) := by
  have h0 : 0 ≤ τ := (h x).nonneg
  have hb : ∀ x, 1 / 2 ≤ F x := fun x => by linarith [(_root_.abs_le.1 (JetLe.abs_le (h x))).1]
  have hpos : ∀ x, 0 < F x := fun x => by linarith [hb x]
  have hF1 : ContDiff ℝ ∞ fun x => F x - 1 := hF.sub contDiff_const
  rintro (_ | j) hj
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h4 := JetLe.abs_le (h x)
    have hp := hpos x
    have h6 := Real.log_le_sub_one_of_pos hp
    have h7 := Real.one_sub_inv_le_log_of_pos hp
    have h8 : (F x)⁻¹ - 1 = -(F x - 1) * (F x)⁻¹ := by field_simp; ring
    have h9 : (F x)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp two_pos]; linarith [hb x]
    have h10 : |-(F x - 1) * (F x)⁻¹| ≤ τ * 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hp)]; gcongr
    rw [← h8] at h10
    have h11 := _root_.abs_le.1 h10
    have h12 := _root_.abs_le.1 h4
    refine (_root_.abs_le.2 ⟨by linarith, by linarith⟩ : |Real.log (F x)| ≤ 2 * τ).trans ?_
    gcongr; rw [logConst]; exact le_add_of_nonneg_right (by positivity)
  · have h4 : fderiv ℝ (fun x => Real.log (F x)) = fun x => (F x)⁻¹ • fderiv ℝ F x := by
      funext x
      exact fderiv.log (hF.differentiable (by simp)).differentiableAt (hpos x).ne'
    have h5 : JetLe n F x 2 := by
      have := (h x).add (jetLe_const n 1 x) hF1 contDiff_const
      simp only [sub_add_cancel, abs_one] at this
      exact this.mono (by linarith)
    have h6 : JetLe j (fun x => (F x)⁻¹) x (n ! * (n ! * (1 / 2 : ℝ)⁻¹ ^ (n + 1)) * 2 ^ n) :=
      (h5.inv hF hpos (by norm_num) (by norm_num) (hb x) one_le_two).of_le (by omega)
    have h7 : JetLe j (fun x => fderiv ℝ F x) x τ := fun i hi => by
      have h8 : fderiv ℝ F = fderiv ℝ fun x => F x - 1 := by funext x; rw [fderiv_sub_const]
      rw [show (fun x => fderiv ℝ F x) = fderiv ℝ F from rfl, h8, norm_iteratedFDeriv_fderiv]
      exact h x _ (by omega)
    rw [← norm_iteratedFDeriv_fderiv, h4]
    refine (h6.smul h7 (contDiff_inv_of_pos hF hpos) (hF.fderiv_right (by simp)) j le_rfl).trans ?_
    gcongr
    rw [logConst]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_two)
    gcongr
    · norm_num
    · omega

variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) {s s' : ℝ} {n : ℕ} {F G : ι → V → ℝ}

/-- the derivatives of order at most `n` are uniformly of order `exp (-s/a²)` -/
def RateJet (n : ℕ) (L : Filter ι) (a : ι → ℝ) (s : ℝ) (F : ι → V → ℝ) : Prop :=
  ∃ r : ι → ℝ, Rate L a s r ∧ ∀ᶠ i in L, ∀ x, JetLe n (F i) x (r i)

theorem RateJet.mono (h : RateJet n L a s F) (hs : s' ≤ s) : RateJet n L a s' F := by
  obtain ⟨r, h1, h2⟩ := h; exact ⟨r, h1.mono hs, h2⟩

theorem RateJet.congr (h : RateJet n L a s F) (hFG : ∀ᶠ i in L, F i = G i) : RateJet n L a s G := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, h1, by filter_upwards [h2, hFG] with i hi he; rwa [← he]⟩

include ha in
theorem RateJet.eventually_small (h : RateJet n L a s F) (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in L, ∀ x, JetLe n (F i) x δ := by
  obtain ⟨r, h1, h2⟩ := h
  filter_upwards [h2, h1.eventually_small ha hs hδ] with i h3 h4 x
  exact (h3 x).mono ((le_abs_self _).trans h4)

include ha in
theorem RateJet.add (hF : RateJet n L a s F) (hG : RateJet n L a s G) (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i))
    (hG' : ∀ᶠ i in L, ContDiff ℝ ∞ (G i)) : RateJet n L a s fun i x => F i x + G i x := by
  obtain ⟨r, h1, h2⟩ := hF
  obtain ⟨r', h1', h2'⟩ := hG
  exact ⟨_, h1.add h1' ha, by filter_upwards [h2, h2', hF', hG'] with i h3 h4 h5 h6 x using (h3 x).add (h4 x) h5 h6⟩

include ha in
/-- the product with a bounded family -/
theorem RateJet.mul_bdd (hF : RateJet n L a s F) (hG : BddJets L G) (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i))
    (hG' : ∀ᶠ i in L, ContDiff ℝ ∞ (G i)) : RateJet n L a s fun i x => F i x * G i x := by
  obtain ⟨r, h1, h2⟩ := hF
  obtain ⟨C, hC, h3⟩ := hG n
  refine ⟨_, h1.const_mul ha (2 ^ n * C), ?_⟩
  filter_upwards [h2, h3, hF', hG'] with i h3 h4 h5 h6 x
  exact ((h3 x).mul (h4 x) h5 h6).mono (le_of_eq (by ring))

include ha in
/-- the quotient of close families is close to one -/
theorem RateJet.div {m : ℝ} (hm : 0 < m) (hb : BddJets L G) (hG : ∀ᶠ i in L, ContDiff ℝ ∞ (G i))
    (hmG : ∀ᶠ i in L, ∀ x, m ≤ G i x) (hF : ∀ᶠ i in L, ContDiff ℝ ∞ (F i))
    (h : RateJet n L a s fun i x => F i x - G i x) : RateJet n L a s fun i x => F i x / G i x - 1 := by
  refine (h.mul_bdd ha (hb.inv hm hG hmG) ?_ ?_).congr ?_
  · filter_upwards [hF, hG] with i h1 h2 using h1.sub h2
  · filter_upwards [hG, hmG] with i h1 h2 using contDiff_inv_of_pos h1 fun x => hm.trans_le (h2 x)
  · filter_upwards [hmG] with i h1
    funext x
    have := (hm.trans_le (h1 x)).ne'
    field_simp

include ha in
/-- the logarithm keeps the rate -/
theorem RateJet.log (hs : 0 < s) (h : RateJet n L a s fun i x => F i x - 1) (hF : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) :
    RateJet n L a s fun i x => Real.log (F i x) := by
  obtain ⟨r, h1, h2⟩ := h
  refine ⟨_, h1.const_mul ha (logConst n), ?_⟩
  filter_upwards [h2, hF, h1.eventually_small ha hs one_half_pos] with i h3 h4 h5 x
  exact JetLe.log h4 h3 ((le_abs_self _).trans h5) x

include ha in
/-- composition with linear maps of norm at most `R`; each derivative costs `R` -/
theorem RateJet.comp_clm {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] (h : RateJet n L a s F)
    (hF : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) {A : ι → V' →L[ℝ] V} {R : ι → ℝ} {q : ℝ} (hR : Rate L a (-q) R)
    (hAR : ∀ᶠ i in L, 1 ≤ R i ∧ ‖A i‖ ≤ R i) : RateJet n L a (s - n * q) fun i x => F i (A i x) := by
  obtain ⟨r, h1, h2⟩ := h
  refine ⟨_, (h1.mul (hR.pow ha n)).mono (le_of_eq (by ring)), ?_⟩
  filter_upwards [h2, hF, hAR] with i h3 h4 h5 x
  exact (h3 _).comp_clm (A i) h5.1 h5.2 h4
end calculus

/-! ### weighted means of exponentials with far sites -/
section mean
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {ι : Type*} {S : Finset ι} {g b e : ι → ℝ} {z : ι → V}

/-- the weighted mean of small numbers, with sites of norm at most `R`; each derivative costs one factor `R` only -/
theorem jetLe_mean_linear {R τ : ℝ} (hS : S.Nonempty) (hR : 1 ≤ R) (hz : ∀ j ∈ S, ‖z j‖ ≤ R) (hb : ∀ j ∈ S, 0 < b j)
    (he : ∀ j ∈ S, |e j| ≤ τ) (n : ℕ) (y : V) :
    JetLe n (fun y => expSum S (fun j => b j * e j) z y / expSum S b z y) y (2 ^ n * τ * (n ! * n !) * R ^ n) := by
  have hR0 : 0 < R := by linarith
  have h1 := jetLe_mean (z := fun j => R⁻¹ • z j) (R := 1) hS le_rfl (fun j hj => by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR0).le, inv_mul_le_iff₀ hR0, mul_one]; exact hz j hj) hb he n (R • y)
  have h2 := h1.comp_clm (R • ContinuousLinearMap.id ℝ V) hR (by
      rw [norm_smul, Real.norm_of_nonneg hR0.le]
      exact mul_le_of_le_one_right hR0.le ContinuousLinearMap.norm_id_le) (y := y)
    (contDiff_expSum.div contDiff_expSum fun y => (expSum_pos hS hb y).ne')
  have h3 : ∀ (g : ι → ℝ) (y : V), expSum S g (fun j => R⁻¹ • z j) (R • y) = expSum S g z y := fun g y => by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hR0.ne']
  have e1 : (fun y => expSum S (fun j => b j * e j) (fun j => R⁻¹ • z j) ((R • ContinuousLinearMap.id ℝ V) y) /
      expSum S b (fun j => R⁻¹ • z j) ((R • ContinuousLinearMap.id ℝ V) y)) =
        fun y => expSum S (fun j => b j * e j) z y / expSum S b z y := by
    funext y
    rw [show (R • ContinuousLinearMap.id ℝ V) y = R • y from rfl, h3, h3]
  rw [e1] at h2
  refine h2.mono (le_of_eq ?_)
  simp only [one_pow, one_mul, inv_one, mul_one]
end mean
end SGF
