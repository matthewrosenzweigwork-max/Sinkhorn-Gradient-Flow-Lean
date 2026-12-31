module
public import SinkhornGradientFlow.Background.FactorMeasures

/-! # The laws of the arrays

Support for Proposition 5.5 (manuscript, Section 5.4, line 6260). At a small scale, for the motions with
all sites at strict critical points, the atomic law `s` is a strict equilibrium of the law `p`; both are written out in the
coordinate `z = T⁻¹ x`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

theorem withDensity_map_eq {μ : Measure V} {T : V → V} (hT : Measurable T) {f : V → ℝ≥0∞} (hf : Measurable f) :
    (μ.map T).withDensity f = (μ.withDensity fun w => f (T w)).map T := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hT hs, withDensity_apply _ (hT hs), setLIntegral_map hs hf hT]

variable {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]

namespace ArraySpec
variable (D : ArraySpec V 𝓛 κ N) (a : ℝ) (X : Fin N × 𝓛 → V)

/-- the weight of a site, without the mass and the constant -/
def wt (z : V) : ℝ := D.u z * gauss z * (Real.exp (‖D.A z‖ ^ 2 / 2) * D.ρX a X (D.A z))
/-- the normalising constant -/
def Zn : ℝ := ∑ j ∈ D.sites a, D.mass a j.1 * D.wt a X (D.pos a X j)
/-- the heat integral `ρ` with the sites weighted by the inverse quotient -/
def ρt : V → ℝ := siteSum (D.sites a) (D.mass a) (D.pos a X) fun z => D.u z / D.ratio a X z
/-- the density of the second law in the coordinate `w`, without the constant -/
def pd (w : V) : ℝ := gaussConst V * gauss w * Real.exp (‖D.A w‖ ^ 2 / 2) *
  (D.cX a X w * D.κX a X (D.A w) * (D.ρt a X (D.A w) / D.ρX a X (D.A w)))

variable {D a X} (hD : D.OK) (hg : D.Good a) (hX : D.IsMotion a X)

theorem mass_pos (hD : D.OK) (ha : 0 < a) (k : Fin N) : 0 < D.mass a k := siteMass_pos ha (hD.cubature.pos k)

include hD hg hX in
theorem ρX_pos (y : V) : 0 < D.ρX a X y := by
  obtain ⟨k⟩ := nonempty_index hD
  exact pos_of_low (mul_pos (mass_pos hD hg.pos k) hD.cu_pos) (hg.low X hX k) y

include hD hg hX in
theorem sites_nonempty : (D.sites a).Nonempty := by
  by_contra h
  have h1 := ρX_pos hD hg hX 0
  rw [ρX, famρ, siteSum, ← sites, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at h1
  exact h1.false

include hD in
theorem u_pos (z : V) : 0 < D.u z := hD.cu_pos.trans_le (hD.cu_le z)

include hD hg hX in
theorem wt_pos (z : V) : 0 < D.wt a X z :=
  mul_pos (mul_pos (u_pos hD z) (gauss_pos z)) (mul_pos (Real.exp_pos _) (ρX_pos hD hg hX _))

include hD hg hX in
theorem Zn_pos : 0 < D.Zn a X :=
  Finset.sum_pos (fun j _ => mul_pos (mass_pos hD hg.pos j.1) (wt_pos hD hg hX _)) (sites_nonempty hD hg hX)

variable (D a) in
/-- the site with a number -/
def idx (i : Fin (D.sites a).card) : Fin N × 𝓛 := ((D.sites a).equivFin.symm i).1

theorem idx_mem (i : Fin (D.sites a).card) : D.idx a i ∈ D.sites a := ((D.sites a).equivFin.symm i).2

theorem idx_injective : Function.Injective (D.idx a) :=
  Subtype.val_injective.comp (D.sites a).equivFin.symm.injective

theorem sum_idx {M : Type*} [AddCommMonoid M] (f : Fin N × 𝓛 → M) : ∑ i, f (D.idx a i) = ∑ j ∈ D.sites a, f j := by
  rw [← Finset.sum_coe_sort (D.sites a)]
  exact (D.sites a).equivFin.symm.sum_comp fun j => f j.1

variable {ε : Coeff} {T T' : V →L[ℝ] V} (hT : ∀ z w, ⟪T z, T w⟫ = ε.1 * ⟪D.A z, w⟫)

variable (D a X) in
/-- the weights of the atomic factor -/
def cw (i : Fin (D.sites a).card) : ℝ :=
  D.mass a (D.idx a i).1 * D.u (D.pos a X (D.idx a i)) * gauss (D.pos a X (D.idx a i))
variable (D a X) in
/-- the continuous factor -/
def βm (T : V →L[ℝ] V) : Measure V := factorMeas T D.A (D.cX a X) (D.κX a X) (D.ρX a X)

include hD hg in
theorem cw_pos (i : Fin (D.sites a).card) : 0 < D.cw a X i :=
  mul_pos (mul_pos (mass_pos hD hg.pos _) (u_pos hD _)) (gauss_pos _)

include hT in
omit [FiniteDimensional ℝ V] [BorelSpace V] [Fintype κ] [DecidableEq κ] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem inner_div (z w : V) : ⟪T z, T w⟫ / ε.1 = ⟪D.A z, w⟫ := by rw [hT, mul_div_cancel_left₀ _ ε.2.ne']

theorem site_term (m v : ℝ) (y z : V) : m * v * gauss z * Real.exp ⟪y, z⟫ =
    Real.exp (‖y‖ ^ 2 / 2) * (m * v * gauss (y - z)) := by
  rw [gauss_sub_eq]
  have : Real.exp (‖y‖ ^ 2 / 2) * Real.exp (-(‖y‖ ^ 2 / 2)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(m * v * Real.exp ⟪y, z⟫ * gauss z)) * this

include hD hg hT in
/-- the Laplace transform of the atomic factor -/
theorem lap_sites (z : V) : lap ε (atomic (D.cw a X) fun i => T (D.pos a X (D.idx a i))) (T z) =
    Real.exp (‖D.A z‖ ^ 2 / 2) * D.ρX a X (D.A z) := by
  rw [lap_atomic ε (cw_pos hD hg)]
  simp_rw [inner_div hT, cw, site_term]
  rw [sum_idx fun j => Real.exp (‖D.A z‖ ^ 2 / 2) * (D.mass a j.1 * D.u (D.pos a X j) * gauss (D.A z - D.pos a X j)),
    ← Finset.mul_sum]
  rfl

include hD hg hX in
/-- the hypotheses on the continuous factor -/
theorem factor_facts : (Continuous (D.cX a X) ∧ Continuous (D.κX a X) ∧ Continuous (D.ρX a X)) ∧
    (∀ w, 0 < D.cX a X w) ∧ (∀ w, 0 < D.κX a X w) ∧ 0 ≤ D.B₀ / a ∧ (∀ w, |D.cX a X w| ≤ D.U + 1) ∧
    (∀ w, |D.κX a X w| ≤ D.U + 1) ∧ ∃ m > 0, ∀ y, m * Real.exp (-((max (‖y‖ - D.B₀ / a) 0 + 1) ^ 2 / 2)) ≤ D.ρX a X y := by
  obtain ⟨k⟩ := nonempty_index hD
  have hcu := half_pos hD.cu_pos
  refine ⟨⟨(hg.smooth X hX).1.continuous, (hg.smooth X hX).2.continuous, ?_⟩,
    fun w => hcu.trans_le (hg.bounds X hX w).1.1, fun w => hcu.trans_le (hg.bounds X hX w).2.1,
    (div_pos hD.B₀_pos hg.pos).le, fun w => (hg.bounds X hX w).1.2, fun w => (hg.bounds X hX w).2.2,
    _, mul_pos (mass_pos hD hg.pos k) hD.cu_pos, hg.low X hX k⟩
  unfold ρX famρ; exact (contDiff_siteSum (n := 0)).continuous

include hD hg hX hT in
/-- the Laplace transform of the continuous factor -/
theorem lap_βm (z : V) : lap ε (D.βm a X T) (T z) =
    Real.exp (‖D.A z‖ ^ 2 / 2) * heat 1 (truncFactor D.A (D.cX a X) (D.κX a X) (D.ρX a X)) (D.A z) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, m, h9, h10⟩ := factor_facts hD hg hX
  exact lap_factorMeas h1 h2 h3 h4 h5 h9 h10 hT z

include hD hg hX in
theorem βm_facts : NeZero (D.βm a X T) ∧ ∃ b > 0, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (D.βm a X T) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, m, h9, h10⟩ := factor_facts hD hg hX
  exact ⟨factorMeas_ne_zero h1 h2 h3 h4 h5 h9 h10,
    exists_gaussian_moment hD.α_nonneg hD.α_lt_one hD.norm_A h1 h2 h3 h4 h5 h6 h9 h7 h8 h10⟩

include hD hg hX hT in
/-- the quotient of the Laplace transforms -/
theorem lap_quot (z : V) : lap ε (D.βm a X T) (T z) /
    lap ε (atomic (D.cw a X) fun i => T (D.pos a X (D.idx a i))) (T z) = D.ratio a X z := by
  rw [lap_βm hD hg hX hT, lap_sites hD hg hT, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

include hD hg hX hT in
theorem ratio_pos (z : V) : 0 < D.ratio a X z := by
  obtain ⟨h1, b, hb, h2⟩ := βm_facts (T := T) hD hg hX
  have : Nonempty (Fin (D.sites a).card) := ⟨⟨0, Finset.card_pos.2 (sites_nonempty hD hg hX)⟩⟩
  rw [← lap_quot hD hg hX hT]
  exact div_pos (lap_pos hb h2 _) (lap_atomic_pos (cw_pos hD hg) _)

include hD hg hT in
theorem facZ_eq : facZ ε (D.cw a X) (fun i => T (D.pos a X (D.idx a i))) = D.Zn a X := by
  rw [facZ, Zn, ← sum_idx fun j => D.mass a j.1 * D.wt a X (D.pos a X j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lap_sites hD hg hT, cw, wt]; ring

include hD hg hX hT in
theorem facH_eq (w : V) : facH ε (D.βm a X T) (D.cw a X) (fun i => T (D.pos a X (D.idx a i))) (T w) =
    Real.exp (‖D.A w‖ ^ 2 / 2) * D.ρt a X (D.A w) := by
  rw [facH, ρt, siteSum, Finset.mul_sum, ← sum_idx fun j => Real.exp (‖D.A w‖ ^ 2 / 2) * (D.mass a j.1 *
    (D.u (D.pos a X j) / D.ratio a X (D.pos a X j)) * gauss (D.A w - D.pos a X j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inv_div, lap_quot hD hg hX hT, real_inner_comm, inner_div hT, ← site_term, cw]
  ring

theorem div_eq_exp_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x / y = Real.exp (Real.log x - Real.log y) := by
  rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy]

include hD hg hT in
/-- l. 6260: the two laws, and the strict equilibrium -/
theorem exists_laws (hTT : ∀ x, T (T' x) = x) (hTT' : ∀ x, T' (T x) = x)
    (hinj : ∀ X, D.IsMotion a X → Function.Injective (D.pos a X)) : ∃ X, D.IsMotion a X ∧ ∃ s p : PTwo V,
      HasStrictEquilibrium ε p s ∧
      s.meas = ∑ j ∈ D.sites a, ENNReal.ofReal (D.mass a j.1 * D.wt a X (D.pos a X j) / D.Zn a X) •
        Measure.dirac (T (D.pos a X j)) ∧
      p.meas = (volume.withDensity fun w => ENNReal.ofReal (D.pd a X w / D.Zn a X)).map T := by
  obtain ⟨X, hX, hcrit⟩ := exists_critical hD hg
  have hne : Nonempty (Fin (D.sites a).card) := ⟨⟨0, Finset.card_pos.2 (sites_nonempty hD hg hX)⟩⟩
  obtain ⟨hβ0, b, hb, hβ⟩ := βm_facts (T := T) hD hg hX
  have hc := cw_pos (X := X) hD hg
  have hε := ε.2
  obtain ⟨s, p, hs, hp, h1, h2⟩ := exists_factor_pair (fun i => T (D.pos a X (D.idx a i))) ε hc hb hβ
  have hσ0 := atomic_ne_zero (x := fun i => T (D.pos a X (D.idx a i))) hc
  have hσ := integrable_atomic (c := D.cw a X) (x := fun i => T (D.pos a X (D.idx a i))) fun y => Real.exp (b * ‖y‖ ^ 2)
  have hZ := Zn_pos hD hg hX
  refine ⟨X, hX, s, p, ?_, ?_, ?_⟩
  · -- the strict equilibrium
    have hR : ∀ w, D.ratio a X w = Real.exp (logQuot (D.βm a X T) (atomic (D.cw a X) fun i => T (D.pos a X (D.idx a i)))
        (((ε.1)⁻¹ • T) w)) := fun w => by
      rw [← lap_quot hD hg hX hT, div_eq_exp_log (lap_pos hb hβ _) (lap_atomic_pos hc _)]
      rfl
    have hcard : (Finset.univ : Finset (Fin (D.sites a).card)).Nonempty := Finset.univ_nonempty
    refine isStrictEquilibrium_of_factors hb hβ hσ h1 h2
      (fun i j h => idx_injective (hinj X hX (by have h3 := congrArg T' h; simpa only [hTT'] using h3)))
      (fun i => mul_pos (hc i) (div_pos (lap_atomic_pos hc _) (facZ_pos hc))) hs (T := (ε.1)⁻¹ • T) (S := ε.1 • T')
      (fun x => by simp [hTT, hε.ne']) hR (w := fun i => D.pos a X (D.idx a i)) (fun i => rfl)
      (fun i => (hcrit _ (idx_mem i)).1) (c := D.l a * (D.c₀ / 2 - D.r a))
      (mul_pos (l_pos a) (sub_pos.2 hg.r_lt)) (fun i => (hcrit _ (idx_mem i)).2)
      (C := Finset.univ.sup' hcard fun i => D.ratio a X (D.pos a X (D.idx a i))) fun i =>
        Finset.le_sup' (fun i => D.ratio a X (D.pos a X (D.idx a i))) (Finset.mem_univ i)
  · rw [hs, ← sum_idx fun j => ENNReal.ofReal (D.mass a j.1 * D.wt a X (D.pos a X j) / D.Zn a X) •
      Measure.dirac (T (D.pos a X j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lap_sites hD hg hT, facZ_eq hD hg hT, cw, wt]
    congr 2; ring
  · obtain ⟨⟨c1, c2, c3⟩, c4, c5, -, -, -, m, hm, hlow⟩ := factor_facts hD hg hX
    have hd := continuous_factorDens (A := D.A) c1 c2 c3 hm hlow
    have hd0 := factorDens_pos (A := D.A) c4 c5 hm hlow
    have hHm := measurable_facH (ε := ε) (β := D.βm a X T) (c := D.cw a X) (x := fun i => T (D.pos a X (D.idx a i)))
    rw [hp, facZ_eq hD hg hT]
    conv_lhs => rw [βm, factorMeas]
    rw [withDensity_map_eq T.continuous.measurable (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    congr 2
    funext w
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hd0 w).le]
    congr 1
    have h3 := facH_eq hD hg hX hT w
    rw [βm, factorMeas] at h3
    rw [h3, factorDens, truncFactor, pd]
    ring
end ArraySpec
end SGF
