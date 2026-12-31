module
public import SinkhornGradientFlow.Background.ArrayLaws
public import SinkhornGradientFlow.Background.ExpSumJets

/-! # The logarithm of the ratio of the densities, without the constant

Support for Proposition 5.5 (manuscript, Section 5.4, line 6640). In the coordinate `w = T⁻¹ y` the density of `p` is the
one of `b` times `(c/u)(w) (κ/Hu)(Aw) (ρ'/ρ)(Aw)` and a constant; the logarithm of this product tends to zero with all
derivatives, uniformly in space. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛]
namespace ArraySpec
variable {D : ArraySpec V 𝓛 κ N}

section one
variable {a : ℝ} {X : Fin N × 𝓛 → V} (hD : D.OK) (hg : D.Good a) (hX : D.IsMotion a X)

/-- the bound of the quotient minus one -/
def ratioErr (D : ArraySpec V 𝓛 κ N) (a : ℝ) : ℝ := D.l a * (D.C₀ * (D.t a)⁻¹ ^ D.J) + D.l a * D.r a ^ 2

include hg hX in
theorem abs_ratio_sub_one_le {z : V} (hz : ‖z‖ ≤ D.B₀ / a + 1) : |D.ratio a X z - 1| ≤ D.ratioErr a := by
  have h1 := ((hg.res X hX).2 z hz).abs_le
  have hl := l_pos (D := D) a
  have h2 : |D.P a (a⁻¹ • z)| ≤ D.C₀ * (D.t a)⁻¹ ^ D.J := by
    have := (hg.node.trig.jetLe hg.node.coeff (D := max 1 D.D₀) (le_max_left _ _)
      (fun k hk => (hg.node.freq k hk).2.2.trans (le_max_right _ _)) 0 (a⁻¹ • z)).abs_le
    simpa using this
  have h3 : D.ratio a X z - 1 = (factorRatio D.A (D.cX a X) (D.κX a X) (D.ρX a X) z - 1 - D.l a * D.P a (a⁻¹ • z)) +
      D.l a * D.P a (a⁻¹ • z) := by rw [ratio]; ring
  rw [h3, ratioErr, add_comm (D.l a * _)]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_of_pos hl]
  gcongr

/-- the site with its weight and the exponential part -/
def bw (D : ArraySpec V 𝓛 κ N) (a : ℝ) (X : Fin N × 𝓛 → V) (j : Fin N × 𝓛) : ℝ :=
  D.mass a j.1 * D.u (D.pos a X j) * gauss (D.pos a X j)

omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem siteSum_eq_expSum (f : V → ℝ) (y : V) :
    siteSum (D.sites a) (D.mass a) (D.pos a X) (fun z => D.u z * f z) y =
      Real.exp (-(‖y‖ ^ 2 / 2)) * expSum (D.sites a) (fun j => D.bw a X j * f (D.pos a X j)) (D.pos a X) y := by
  rw [siteSum, expSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gauss_sub_eq, bw]; ring

include hD hg hX in
/-- the change of the weights as a weighted mean -/
theorem ρt_div_sub_one (y : V) : D.ρt a X y / D.ρX a X y - 1 =
    expSum (D.sites a) (fun j => D.bw a X j * ((D.ratio a X (D.pos a X j))⁻¹ - 1)) (D.pos a X) y /
      expSum (D.sites a) (D.bw a X) (D.pos a X) y := by
  have h1 : D.ρX a X y = Real.exp (-(‖y‖ ^ 2 / 2)) * expSum (D.sites a) (D.bw a X) (D.pos a X) y := by
    have h := siteSum_eq_expSum (D := D) (a := a) (X := X) (fun _ => 1) y
    simp only [mul_one] at h
    exact h
  have h2 : D.ρt a X y = Real.exp (-(‖y‖ ^ 2 / 2)) *
      expSum (D.sites a) (fun j => D.bw a X j * (D.ratio a X (D.pos a X j))⁻¹) (D.pos a X) y := by
    have h := siteSum_eq_expSum (D := D) (a := a) (X := X) (fun z => (D.ratio a X z)⁻¹) y
    exact h
  have h3 := ρX_pos hD hg hX y
  have h4 : 0 < expSum (D.sites a) (D.bw a X) (D.pos a X) y := by
    rw [h1] at h3; exact pos_of_mul_pos_right h3 (Real.exp_pos _).le
  rw [h1, h2, mul_div_mul_left _ _ (Real.exp_pos _).ne', div_sub_one h4.ne']
  congr 1
  rw [expSum, expSum, expSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

include hD hg hX in
theorem jetLe_ρt (h : D.ratioErr a ≤ 1 / 2) (hR : 1 ≤ D.B₀ / a + 1) (n : ℕ) (y : V) :
    JetLe n (fun y => D.ρt a X y / D.ρX a X y - 1) y
      (2 ^ n * ((D.B₀ / a + 1) ^ n * (2 * D.ratioErr a)) * (n ! * (n ! * (1 : ℝ)⁻¹ ^ (n + 1)) * ((D.B₀ / a + 1) ^ n) ^ n)) := by
  rw [show (fun y => D.ρt a X y / D.ρX a X y - 1) = _ from funext (ρt_div_sub_one hD hg hX)]
  refine jetLe_mean (sites_nonempty hD hg hX) hR (fun j hj => (norm_pos_lt hg hX hj).le)
    (fun j _ => mul_pos (mul_pos (mass_pos hD hg.pos _) (u_pos hD _)) (gauss_pos _)) (fun j hj => ?_) n y
  have h1 := abs_ratio_sub_one_le hg hX (norm_pos_lt hg hX hj).le
  set q := D.ratio a X (D.pos a X j)
  have h2 := abs_le.1 h1
  have hq : 1 / 2 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have h3 : q⁻¹ - 1 = (1 - q) / q := by field_simp
  rw [h3, abs_div, abs_of_pos hq0, div_le_iff₀ hq0, abs_sub_comm]
  have : 0 ≤ D.ratioErr a := (abs_nonneg _).trans h1
  nlinarith

/-- the logarithm of the product of the three quotients, in the coordinate `w` -/
def logL (D : ArraySpec V 𝓛 κ N) (a : ℝ) (X : Fin N × 𝓛 → V) (w : V) : ℝ :=
  Real.log (D.cX a X w / D.u w) + (Real.log (D.κX a X (D.A w) / heat 1 D.u (D.A w)) +
    Real.log (D.ρt a X (D.A w) / D.ρX a X (D.A w)))
end one

section family
variable (hD : D.OK) {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V}
  (hX : ∀ᶠ i in L, D.IsMotion (a i) (X i))

include hD ha in
/-- the quotient minus one is exponentially small -/
theorem rate_ratioErr : Rate L a D.β fun i => D.ratioErr (a i) := by
  have hβ := hD.β_pos
  have h1 : Rate L a D.β fun i => D.l (a i) * (D.C₀ * (D.t (a i))⁻¹ ^ D.J) :=
    (rate_l.mul (rate_coeff ha)).mono (by rw [sl]; nlinarith [sq_nonneg (D.η + 2 * D.δ)])
  have h2 : Rate L a D.β fun i => D.l (a i) * D.r (a i) ^ 2 :=
    (rate_l.mul (rate_r.pow ha 2)).mono (by
      rw [sl]; push_cast
      have : (0 : ℝ) ≤ D.J := Nat.cast_nonneg _
      nlinarith [sq_nonneg (D.η + 2 * D.δ), mul_nonneg this hβ.le])
  exact h1.add h2 ha

include hD ha hX in
theorem smallJets_ρt : SmallJets L fun i y => D.ρt (a i) (X i) y / D.ρX (a i) (X i) y - 1 := fun n δ hδ => by
  have hβ := hD.β_pos
  have h1 := rate_ratioErr hD ha
  have hR : Rate L a 0 fun i => D.B₀ / a i + 1 := by
    have h := ((rate_inv ha).const_mul ha D.B₀).add (rate_const ha 1) ha
    simpa [div_eq_mul_inv] using h
  have h2 : Rate L a D.β fun i => 2 ^ n * ((D.B₀ / a i + 1) ^ n * (2 * D.ratioErr (a i))) *
      (n ! * (n ! * (1 : ℝ)⁻¹ ^ (n + 1)) * ((D.B₀ / a i + 1) ^ n) ^ n) := by
    have h3 := (((hR.pow_zero_rate ha n).mul (h1.const_mul ha 2)).const_mul ha (2 ^ n)).mul
      (((hR.pow_zero_rate ha n).pow_zero_rate ha n).const_mul ha (n ! * (n ! * (1 : ℝ)⁻¹ ^ (n + 1))))
    exact h3.mono (by simp)
  filter_upwards [ha.eventually (eventually_good hD), hX, h1.eventually_small ha hβ (half_pos one_pos),
    h2.eventually_small ha hβ hδ, eventually_pos ha] with i g1 g2 g3 g4 g5 y
  have h4 : 0 < D.B₀ / a i := div_pos hD.B₀_pos g5
  exact (jetLe_ρt hD g1 g2 ((le_abs_self _).trans g3) (by linarith) n y).mono ((le_abs_self _).trans g4)

omit [Fintype κ] [DecidableEq κ] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] in
/-- the quotient of close functions is close to one -/
theorem smallJets_div {F : ι → V → ℝ} {f : V → ℝ} {m : ℝ} (hm : 0 < m) (hf : ContDiff ℝ ∞ f) (hmf : ∀ x, m ≤ f x)
    (hb : BddJets L fun _ => f) (hF : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) (h : SmallJets L fun i x => F i x - f x) :
    SmallJets L fun i x => F i x / f x - 1 := by
  have h1 := h.smul (hb.inv hm (.of_forall fun _ => hf) (.of_forall fun _ => hmf)) (hF.mono fun i h => h.sub hf)
    (.of_forall fun _ => contDiff_inv_of_pos hf fun x => hm.trans_le (hmf x))
  refine h1.congr (.of_forall fun i => funext fun x => ?_)
  have := (hm.trans_le (hmf x)).ne'
  simp only [smul_eq_mul]; field_simp

include hD ha hX in
/-- the logarithm of the product tends to zero with all derivatives -/
theorem smallJets_logL : (∀ᶠ i in L, ContDiff ℝ ∞ (D.logL (a i) (X i))) ∧ SmallJets L fun i => D.logL (a i) (X i) := by
  have := hD.finite
  have hcu := hD.cu_pos
  have hu := analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier
  have hub := bddJets_factor hD.band hD.meas hD.phase hD.fourier L
  have hH : ∀ y, D.cu ≤ heat 1 D.u y := fun y => (heat_mem_Icc hu.1.continuous hD.cu_le hD.le_U y).1
  have c1 := (smallJets_c hD ha hX).1.mono fun i h => h.contDiff (n := ∞)
  have c2 := (smallJets_κ hD ha hX).1.mono fun i h => h.contDiff (n := ∞)
  have d1 := smallJets_div hcu hu.1.contDiff hD.cu_le hub.1 c1 (smallJets_c hD ha hX).2
  have d2 := smallJets_div hcu hu.2.contDiff hH hub.2 c2 (smallJets_κ hD ha hX).2
  have d3 := smallJets_ρt hD ha hX
  have hgood := (ha.eventually (eventually_good hD)).and hX
  have p1 : ∀ᶠ i in L, ContDiff ℝ ∞ fun w => D.cX (a i) (X i) w / D.u w := c1.mono fun i h =>
    h.div hu.1.contDiff fun x => (hcu.trans_le (hD.cu_le x)).ne'
  have p2 : ∀ᶠ i in L, ContDiff ℝ ∞ fun w => D.κX (a i) (X i) w / heat 1 D.u w := c2.mono fun i h =>
    h.div hu.2.contDiff fun x => (hcu.trans_le (hH x)).ne'
  have p3 : ∀ᶠ i in L, ContDiff ℝ ∞ fun w => D.ρt (a i) (X i) w / D.ρX (a i) (X i) w := hgood.mono fun i h => by
    refine ContDiff.div ?_ ?_ fun y => (ρX_pos hD h.1 h.2 y).ne'
    · unfold ρt; exact contDiff_siteSum
    · unfold ρX famρ; exact contDiff_siteSum
  have q1 : ∀ᶠ i in L, ContDiff ℝ ∞ fun w => Real.log (D.cX (a i) (X i) w / D.u w) := by
    filter_upwards [p1, hgood] with i h1 h2
    exact h1.log fun x => (div_pos ((half_pos hcu).trans_le (h2.1.bounds _ h2.2 x).1.1)
      (hcu.trans_le (hD.cu_le x))).ne'
  have q2 : ∀ᶠ i in L, ContDiff ℝ ∞ fun w => Real.log (D.κX (a i) (X i) w / heat 1 D.u w) := by
    filter_upwards [p2, hgood] with i h1 h2
    exact h1.log fun x => (div_pos ((half_pos hcu).trans_le (h2.1.bounds _ h2.2 x).2.1) (hcu.trans_le (hH x))).ne'
  have q3 : ∀ᶠ i in L, ContDiff ℝ ∞ fun w => Real.log (D.ρt (a i) (X i) w / D.ρX (a i) (X i) w) := by
    filter_upwards [p3, d3 0 (1 / 2) (by norm_num)] with i h1 h2
    exact h1.log fun x => by have := (abs_le.1 (h2 x).abs_le).1; intro h0; rw [h0] at this; linarith
  have A2 := (d2.log p2).comp_clm q2 D.A
  have A3 := (d3.log p3).comp_clm q3 D.A
  have q2' := q2.mono fun i h => h.comp D.A.contDiff
  have q3' := q3.mono fun i h => h.comp D.A.contDiff
  have q23 := (q2'.and q3').mono fun i h => h.1.add h.2
  exact ⟨(q1.and q23).mono fun i h => h.1.add h.2, (d1.log p1).add (A2.add A3 q2' q3') q1 q23⟩
end family
end ArraySpec
end SGF
