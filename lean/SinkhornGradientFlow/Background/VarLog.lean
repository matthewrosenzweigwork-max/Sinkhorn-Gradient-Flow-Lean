module
public import SinkhornGradientFlow.Background.VarGood
public import SinkhornGradientFlow.Background.LogRatio

/-! # The log ratio for a changing box

Support for Lemma 8.3 (manuscript, Section 8.2, (sh:loss) and lines 10240 to 10297). Each derivative of the change of the
weights costs one factor of the size of the box. The normalising constant is controlled by the total mass. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
section calculus
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} {L : Filter ι} {a : ι → ℝ} {s : ℝ} {n : ℕ}
  {F : ι → V → ℝ}

theorem RateJet.contDiff_log (ha : Tendsto a L (𝓝[>] 0)) (hs : 0 < s) (h : RateJet n L a s fun i x => F i x - 1)
    (hF : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) : ∀ᶠ i in L, ContDiff ℝ ∞ fun x => Real.log (F i x) := by
  filter_upwards [h.eventually_small ha hs one_half_pos, hF] with i h1 h2
  refine h2.log fun x h0 => ?_
  have := (abs_le.1 (JetLe.abs_le (h1 x))).1
  rw [h0] at this; norm_num at this
end calculus

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛] {D : ArraySpec V 𝓛 κ N}

namespace ArraySpec
section one
variable {a : ℝ} {X : Fin N × 𝓛 → V} (hD : D.OK) (hg : D.Good a) (hX : D.IsMotion a X)

include hD hg hX in
/-- the change of the weights: each derivative costs one factor of the radius -/
theorem jetLe_ρt_linear (h : D.ratioErr a ≤ 1 / 2) (hR : 1 ≤ D.B₀ / a + 1) (n : ℕ) (y : V) :
    JetLe n (fun y => D.ρt a X y / D.ρX a X y - 1) y
      (2 ^ n * (2 * D.ratioErr a) * (n ! * n !) * (D.B₀ / a + 1) ^ n) := by
  rw [show (fun y => D.ρt a X y / D.ρX a X y - 1) = _ from funext (ρt_div_sub_one hD hg hX)]
  refine jetLe_mean_linear (sites_nonempty hD hg hX) hR (fun j hj => (norm_pos_lt hg hX hj).le)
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

include hD hg hX in
theorem contDiff_ρ_quot : ContDiff ℝ ∞ fun w => D.ρt a X w / D.ρX a X w := by
  refine ContDiff.div ?_ ?_ fun y => (ρX_pos hD hg hX y).ne'
  · unfold ρt; exact contDiff_siteSum
  · unfold ρX famρ; exact contDiff_siteSum

variable {ε : Coeff} {T T' : V →L[ℝ] V} (hT : ∀ z w, ⟪T z, T w⟫ = ε.1 * ⟪D.A z, w⟫) (hTT' : ∀ x, T' (T x) = x) {K : ℝ}
  (hK : 0 < K)

include hD hg hX hT hTT' hK in
/-- the log ratio at one scale from the bound of the three logarithms -/
theorem jetLe_logV {p b : PTwo V}
    (hp : p.meas = (volume.withDensity fun w => ENNReal.ofReal (D.pd a X w / D.Zn a X)).map T)
    (hb : b.meas = (volume.withDensity fun w => ENNReal.ofReal (K * backDens D.A D.u w)).map T)
    (hL : ContDiff ℝ ∞ (D.logL a X)) {n : ℕ} {η R : ℝ} (hη : ∀ x, JetLe n (D.logL a X) x η) (hR : 1 ≤ R) (hR' : ‖T'‖ ≤ R) :
    HasLogRatio p b (D.logV a X K T') ∧ ∀ x, JetLe n (D.logV a X K T') x (2 * R ^ n * η) := by
  have h1 := meas_eq_logV hD hg hX hT hTT' hK hp hb hL
  refine ⟨⟨contDiff_const.add (hL.comp T'.contDiff), h1⟩, fun x => ?_⟩
  have h0 : 0 ≤ η := (hη x).nonneg
  have h2 : |Real.log (gaussConst V / (K * D.Zn a X))| ≤ η :=
    abs_log_const_le (p := p.meas) (b := b.meas) h1 fun x => JetLe.abs_le (hη (T' x))
  have h3 := (jetLe_const n (Real.log (gaussConst V / (K * D.Zn a X))) x).add ((hη (T' x)).comp_clm T' hR hR' hL)
    contDiff_const (hL.comp T'.contDiff)
  refine h3.mono ?_
  have h4 : 1 ≤ R ^ n := one_le_pow₀ hR
  nlinarith
end one
end ArraySpec

section family
variable {ι : Type} {L : Filter ι} {a : ι → ℝ} {v : ι → VarSpec V} {m CA p : ℝ}
  (hU : UnifVar D L a v m CA p) (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V}
  (hX : ∀ᶠ i in L, (D.vary (v i)).IsMotion (a i) (X i)) (hp : Module.finrank ℝ V * p < D.β)

include hU ha hX hp in
theorem UnifVar.rateJet_ρt [L.NeBot] (n : ℕ) : RateJet n L a (D.β - n * p) fun i y =>
    (D.vary (v i)).ρt (a i) (X i) y / (D.vary (v i)).ρX (a i) (X i) y - 1 := by
  obtain ⟨i₀, -⟩ := (eventually_pos ha).exists
  have hβ : 0 < D.β := (hU.ok i₀).β_pos
  have h1 : Rate L a D.β fun i => D.ratioErr (a i) := ArraySpec.rate_ratioErr (hU.ok i₀) ha
  have hR : Rate L a (-p) fun i => (v i).B₀ / a i + 1 := by
    have h := (hU.rate.mul (rate_inv ha)).add ((rate_const ha 1).mono (by linarith [hU.p_nonneg])) ha
    simpa [div_eq_mul_inv] using h
  refine ⟨fun i => 2 ^ n * (2 * D.ratioErr (a i)) * (n ! * n !) * ((v i).B₀ / a i + 1) ^ n, ?_, ?_⟩
  · have h2 := (((h1.const_mul ha 2).const_mul ha (2 ^ n)).mul (rate_const ha ((n ! : ℝ) * n !))).mul (hR.pow ha n)
    exact h2.mono (le_of_eq (by ring))
  · filter_upwards [hU.eventually_good ha hp, hX, h1.eventually_small ha hβ (half_pos one_pos), eventually_pos ha]
      with i g1 g2 g3 g4 y
    have h4 : 0 < (v i).B₀ / a i := div_pos (hU.ok i).B₀_pos g4
    exact ArraySpec.jetLe_ρt_linear (hU.ok i) g1 g2 ((le_abs_self _).trans g3)
      (le_add_of_nonneg_left h4.le) n y

include hU ha hX hp in
/-- the three logarithms have a rate, uniformly along the family -/
theorem UnifVar.rateJet_logL [L.NeBot] {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ D.β - Module.finrank ℝ V * p)
    (hs2 : s ≤ D.β - n * p) : (∀ᶠ i in L, ContDiff ℝ ∞ ((D.vary (v i)).logL (a i) (X i))) ∧
      RateJet n L a s fun i => (D.vary (v i)).logL (a i) (X i) := by
  obtain ⟨i₀, -⟩ := (eventually_pos ha).exists
  have hcu : 0 < D.cu := (hU.ok i₀).cu_pos
  obtain ⟨c1, d1⟩ := hU.rateJet_c ha hX n
  obtain ⟨c2, d2⟩ := hU.rateJet_κ ha hX n
  have c1 := c1.mono fun i h => h.contDiff (n := ∞)
  have c2 := c2.mono fun i h => h.contDiff (n := ∞)
  have hu1 : ∀ᶠ i in L, ContDiff ℝ ∞ (v i).u := .of_forall fun i => (hU.analytic_u i).1.contDiff
  have hu2 : ∀ᶠ i in L, ContDiff ℝ ∞ (heat 1 (v i).u) := .of_forall fun i => (hU.analytic_u i).2.contDiff
  have hm1 : ∀ᶠ i in L, ∀ x, D.cu ≤ (v i).u x := .of_forall fun i => (hU.ok i).cu_le
  have hm2 : ∀ᶠ i in L, ∀ x, D.cu ≤ heat 1 (v i).u x := .of_forall fun i x =>
    (heat_mem_Icc (hU.analytic_u i).1.continuous (hU.ok i).cu_le (hU.ok i).le_U x).1
  have e1 := (RateJet.div ha hcu hU.bddJets.1 hu1 hm1 c1 d1).mono hs1
  have e2 := (RateJet.div ha hcu hU.bddJets.2 hu2 hm2 c2 d2).mono hs1
  have e3 := (hU.rateJet_ρt ha hX hp n).mono hs2
  have p1 : ∀ᶠ i in L, ContDiff ℝ ∞ fun w => (D.vary (v i)).cX (a i) (X i) w / (v i).u w := by
    filter_upwards [c1, hu1, hm1] with i h1 h2 h3 using h1.div h2 fun x => (hcu.trans_le (h3 x)).ne'
  have p2 : ∀ᶠ i in L, ContDiff ℝ ∞ fun w => (D.vary (v i)).κX (a i) (X i) w / heat 1 (v i).u w := by
    filter_upwards [c2, hu2, hm2] with i h1 h2 h3 using h1.div h2 fun x => (hcu.trans_le (h3 x)).ne'
  have p3 : ∀ᶠ i in L, ContDiff ℝ ∞ fun w => (D.vary (v i)).ρt (a i) (X i) w / (D.vary (v i)).ρX (a i) (X i) w := by
    filter_upwards [hU.eventually_good ha hp, hX] with i h1 h2 using ArraySpec.contDiff_ρ_quot (hU.ok i) h1 h2
  have q1 := e1.contDiff_log ha hs p1
  have q2 := e2.contDiff_log ha hs p2
  have q3 := e3.contDiff_log ha hs p3
  have hA : ∀ᶠ i in L, 1 ≤ (1 : ℝ) ∧ ‖(v i).A‖ ≤ 1 := .of_forall fun i => ⟨le_rfl,
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ((hU.ok i).norm_A x).trans (by
      gcongr; exact (hU.ok i).α_lt_one.le)⟩
  have h0 : Rate L a (-0) fun _ => (1 : ℝ) := by rw [neg_zero]; exact rate_const ha 1
  have A2 := ((e2.log ha hs p2).comp_clm ha q2 h0 hA).mono (s' := s) (by simp)
  have A3 := ((e3.log ha hs p3).comp_clm ha q3 h0 hA).mono (s' := s) (by simp)
  have q2' := q2.mono fun i h => h.comp (v i).A.contDiff
  have q3' := q3.mono fun i h => h.comp (v i).A.contDiff
  have q23 := (q2'.and q3').mono fun i h => h.1.add h.2
  exact ⟨(q1.and q23).mono fun i h => h.1.add h.2, (e1.log ha hs p1).add ha (A2.add ha A3 q2' q3') q1 q23⟩

include hU ha hp in
/-- the bound of the three logarithms for all motions -/
theorem UnifVar.eventually_logL {n : ℕ} {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ D.β - Module.finrank ℝ V * p)
    (hs2 : s ≤ D.β - n * p) (hs' : s' < s) : ∀ᶠ i in L, ∀ X, (D.vary (v i)).IsMotion (a i) X →
      ContDiff ℝ ∞ ((D.vary (v i)).logL (a i) X) ∧
        ∀ x, JetLe n ((D.vary (v i)).logL (a i) X) x (Real.exp (-(s' / a i ^ 2))) := by
  refine hU.eventually_forall_motion ha (q := fun i X => ContDiff ℝ ∞ ((D.vary (v i)).logL (a i) X) ∧
    ∀ x, JetLe n ((D.vary (v i)).logL (a i) X) x (Real.exp (-(s' / a i ^ 2)))) fun _ hU' ha' hX' => ?_
  obtain ⟨h1, r, h2, h3⟩ := hU'.rateJet_logL ha' hX' hp hs hs1 hs2
  filter_upwards [h1, h2 s' hs', h3] with i g1 g2 g3
  exact ⟨g1, fun x => (g3 x).mono ((le_abs_self _).trans g2)⟩

include hU ha in
omit [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
/-- the moved sites are separated by a fixed multiple of the scale -/
theorem UnifVar.eventually_separated {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ p q : Fin N × 𝓛, p ≠ q → σ ≤ ‖(D.w p.1 + (p.2 : V)) - (D.w q.1 + (q.2 : V))‖) :
    ∀ᶠ i in L, ∀ X, (D.vary (v i)).IsMotion (a i) X → ∀ p q, p ≠ q →
      a i * (σ / 2) ≤ ‖(D.vary (v i)).pos (a i) X p - (D.vary (v i)).pos (a i) X q‖ := by
  rcases L.eq_or_neBot with rfl | hne
  · exact Filter.eventually_bot
  obtain ⟨i₀, -⟩ := (eventually_pos ha).exists
  have hβ : 0 < D.β := (hU.ok i₀).β_pos
  have r1 := (ArraySpec.rate_μ (D := D) ha).eventually_small ha hβ (show 0 < σ / 8 by positivity)
  have r2 : Rate L a D.β fun i => (a i)⁻¹ * D.r (a i) :=
    ((rate_inv ha).mul ArraySpec.rate_r).mono (by
      have : (0 : ℝ) ≤ D.J := Nat.cast_nonneg _
      nlinarith)
  filter_upwards [r1, r2.eventually_small ha hβ (show 0 < σ / 8 by positivity), hU.near, eventually_pos ha]
    with i h1 h2 h4 h5 X hX p q hpq
  have h6 := hsep p q hpq
  have h8 : ∀ j, ‖(a i)⁻¹ • X j‖ ≤ σ / 8 := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 h5).le]
    refine le_trans ?_ ((le_abs_self _).trans h2)
    have h3 : ‖X j‖ ≤ D.r (a i) := hX.1 j
    have := (inv_pos.2 h5).le
    gcongr
  have h9 : ∀ k, ‖D.w' (a i) k - D.w k‖ ≤ σ / 8 := fun k => (h4 k).trans ((le_abs_self _).trans h1)
  have h7 : ∀ j, (D.vary (v i)).pos (a i) X j = a i • (D.w' (a i) j.1 + (j.2 : V) + (a i)⁻¹ • X j) := fun j => by
    have := ArraySpec.inv_smul_pos (D := D.vary (v i)) (X := X) h5.ne' j
    rw [show D.w' (a i) j.1 + (j.2 : V) + (a i)⁻¹ • X j = _ from this.symm, smul_smul, mul_inv_cancel₀ h5.ne', one_smul]
  rw [h7, h7, ← smul_sub, norm_smul, Real.norm_of_nonneg h5.le]
  gcongr
  have h10 : (D.w p.1 + (p.2 : V)) - (D.w q.1 + (q.2 : V)) =
      ((D.w' (a i) p.1 + (p.2 : V) + (a i)⁻¹ • X p) - (D.w' (a i) q.1 + (q.2 : V) + (a i)⁻¹ • X q)) +
      (((D.w' (a i) q.1 - D.w q.1) - (D.w' (a i) p.1 - D.w p.1)) + ((a i)⁻¹ • X q - (a i)⁻¹ • X p)) := by abel
  rw [h10] at h6
  have h11 := h6.trans (norm_add_le _ _)
  have h12 := (norm_add_le ((D.w' (a i) q.1 - D.w q.1) - (D.w' (a i) p.1 - D.w p.1)) ((a i)⁻¹ • X q - (a i)⁻¹ • X p)).trans
    (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  linarith [h8 p, h8 q, h9 p.1, h9 q.1]
end family
end SGF
