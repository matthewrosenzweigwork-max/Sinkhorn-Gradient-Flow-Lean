module
public import SinkhornGradientFlow.Nested.MeshCritical
public import SinkhornGradientFlow.Nested.MeshPair
import SinkhornGradientFlow.Nested.MeshFactors
import SinkhornGradientFlow.Nested.MeshBasic
import SinkhornGradientFlow.Nested.MeshTruncate
import SinkhornGradientFlow.Background.ArrayLaws
import SinkhornGradientFlow.Background.BackgroundDensity
import SinkhornGradientFlow.Background.MeshMain

/-! # N219: the strict target and its log ratio with the background

Manuscript, l. 10221-10233. Every pair of laws from critical sites is a strict equilibrium with an analytic target, and the formula for
`log (p/b)` holds with an additive constant. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

/-- the background in the coordinate `w` -/
theorem background_eq {ε : Coeff} {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hα1 : α < 1) (hαe : 1 - α ^ 2 = ε.1 * lam * α) {v : E d → ℝ} (hu0 : ∀ w, 0 < uu ε.1 α v w)
    (hu : Continuous (uu ε.1 α v)) (hH0 : ∀ w, 0 < heat 1 (uu ε.1 α v) w) (hH : Continuous (heat 1 (uu ε.1 α v))) {b : PTwo (E d)} (hb : IsScaledBackground ε lam α v b) :
    ∃ K : ℝ, 0 < K ∧ b.meas = (volume.withDensity fun w => ENNReal.ofReal (K * (gauss w * Real.exp (‖α • w‖ ^ 2 / 2) * (uu ε.1 α v w * heat 1 (uu ε.1 α v) (α • w))))).map
      (dil (√(α * ε.1)) (root_pos hα)) := by
  obtain ⟨K, hK, h⟩ := exists_background_eq (ε := ε) (lam := fun _ : Fin d => lam) (α := fun _ => α) (fun _ => ⟨hα, hα1⟩) (fun _ => by rw [hαe]; field_simp) hu0 hu hH0 hH
    (hb.isBackground hlam hα)
  refine ⟨K, hK, h.trans ?_⟩
  have e1 : (rootMap ε fun _ : Fin d => α : E d → E d) = dil (√(α * ε.1)) (root_pos hα) := by
    funext x; ext i
    rw [dil_apply, rootMap, diagMap_apply, mul_comm ε.1 α]; rfl
  rw [e1]
  congr 2

/-- **l. 10227–10233** at a fixed scale -/
theorem log_ratio_formula {D : Par d N} {ϑ : E d → ℝ} {ε : Coeff} {lam a α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hα1 : α < 1) (hαe : 1 - α ^ 2 = ε.1 * lam * α)
    {v : E d → ℝ} {X : Fin N × D.𝓛 → E d} {f : E d → ℝ} (hu0 : ∀ w, 0 < uu ε.1 α v w) (hu : ContDiff ℝ ∞ (uu ε.1 α v)) (hH0 : ∀ w, 0 < heat 1 (uu ε.1 α v) w)
    (hH : ContDiff ℝ ∞ (heat 1 (uu ε.1 α v))) (hc0 : ∀ w, 0 < D.cX ϑ ε.1 a α v X f w) (hc : ContDiff ℝ ∞ (D.cX ϑ ε.1 a α v X f)) (hρ0 : ∀ w, 0 < D.ρ ε.1 a α v X w)
    (hρ : ContDiff ℝ ∞ (D.ρ ε.1 a α v X)) (hG0 : ∀ w, 0 < D.GD ε.1 a α v X w) (hG : ContDiff ℝ ∞ (D.GD ε.1 a α v X)) (hL0 : ∀ w, 0 < D.Lsum ϑ ε.1 a α v X f w)
    (hL : ContDiff ℝ ∞ (D.Lsum ϑ ε.1 a α v X f)) {p b : PTwo (E d)} {Z : ℝ} (hZ : 0 < Z)
    (hp : p.meas = (volume.withDensity fun w => ENNReal.ofReal (D.βd ϑ ε.1 a α v X f w * (D.Lsum ϑ ε.1 a α v X f w / Z))).map (dil (√(α * ε.1)) (root_pos hα)))
    (hb : IsScaledBackground ε lam α v b) : ∃ K : ℝ, HasLogRatio p b fun y => K +
      Real.log (D.cX ϑ ε.1 a α v X f ((√(α * ε.1))⁻¹ • y) / uu ε.1 α v ((√(α * ε.1))⁻¹ • y)) +
      Real.log (D.ρ ε.1 a α v X (α • (√(α * ε.1))⁻¹ • y) / heat 1 (uu ε.1 α v) (α • (√(α * ε.1))⁻¹ • y)) +
      Real.log (D.Lsum ϑ ε.1 a α v X f ((√(α * ε.1))⁻¹ • y) / D.L₀ ε.1 a α v X ((√(α * ε.1))⁻¹ • y)) := by
  obtain ⟨K, hK, hbe⟩ := background_eq hlam hα hα1 hαe hu0 hu.continuous hH0 hH.continuous hb
  have hs := root_pos (ε := ε) hα
  set s := √(α * ε.1)
  have hgc := gaussConst_pos (V := E d)
  have eL : D.L₀ ε.1 a α v X = D.GD ε.1 a α v X := funext fun w => L₀_eq_GD w
  rw [eL]
  refine ⟨Real.log (gaussConst (E d) / (K * Z)), ?_⟩
  have hsc : ContDiff ℝ ∞ fun y : E d => s⁻¹ • y := contDiff_id.const_smul s⁻¹
  have hsα : ContDiff ℝ ∞ fun y : E d => α • s⁻¹ • y := hsc.const_smul α
  set G : E d → ℝ := fun y => Real.log (gaussConst (E d) / (K * Z)) + Real.log (D.cX ϑ ε.1 a α v X f (s⁻¹ • y) / uu ε.1 α v (s⁻¹ • y)) +
      Real.log (D.ρ ε.1 a α v X (α • s⁻¹ • y) / heat 1 (uu ε.1 α v) (α • s⁻¹ • y)) + Real.log (D.Lsum ϑ ε.1 a α v X f (s⁻¹ • y) / D.GD ε.1 a α v X (s⁻¹ • y)) with hGdef
  have hGc : ContDiff ℝ ∞ G := ((contDiff_const.add (((hc.div hu fun x => (hu0 x).ne').log fun x => (div_pos (hc0 x) (hu0 x)).ne').comp hsc)).add
    (((hρ.div hH fun x => (hH0 x).ne').log fun x => (div_pos (hρ0 x) (hH0 x)).ne').comp hsα)).add (((hL.div hG fun x => (hG0 x).ne').log fun x => (div_pos (hL0 x) (hG0 x)).ne').comp hsc)
  refine ⟨hGc, ?_⟩
  have m1 := hGc.continuous.measurable
  have m2 := hu.continuous.measurable
  have m3 := hH.continuous.measurable
  have mg : Measurable (gauss : E d → ℝ) := (continuous_gauss (V := E d)).measurable
  have mT : Measurable (dil s hs : E d → E d) := (dil s hs).continuous.measurable
  have hB0 : ∀ w : E d, 0 ≤ K * (gauss w * Real.exp (‖α • w‖ ^ 2 / 2) * (uu ε.1 α v w * heat 1 (uu ε.1 α v) (α • w))) := fun w => by
    have := gauss_pos w; have := hu0 w; have := hH0 (α • w); positivity
  rw [hp, hbe, withDensity_map_eq mT (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 2
  funext w
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hB0 w)]
  congr 1
  have hsw : s⁻¹ • dil s hs w = w := inv_smul_smul₀ hs.ne' w
  have hρR := (transforms_eq D ϑ ε.1 a α v X f w).1
  have p1 := hc0 w
  have p2 := hu0 w
  have p3 := hρ0 (α • w)
  have p4 := hH0 (α • w)
  have p5 := hL0 w
  have p6 := hG0 w
  rw [hGdef]
  simp only [hsw]
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity), Real.exp_log (by positivity), Real.exp_log (by positivity), Par.βd,
    g_eq_gaussConst, ← hρR]
  have hE : Real.exp (-‖α • w‖ ^ 2 / 2) = (Real.exp (‖α • w‖ ^ 2 / 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  rw [hE]
  have p7 := Real.exp_pos (‖α • w‖ ^ 2 / 2)
  field_simp

/-- the log ratio for all motions of the sites -/
theorem target_log_ratio {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ ε : Coeff, ε.1 = e → ∀ s p b : PTwo (E d),
      IsPair ε (D.sig e a α v X) (D.bet ϑ e a α v X f) s p → IsScaledBackground ε lam α v b → ∃ K : ℝ, HasLogRatio p b fun y => K +
        Real.log (D.cX ϑ e a α v X f ((√(α * e))⁻¹ • y) / uu e α v ((√(α * e))⁻¹ • y)) +
        Real.log (D.ρ e a α v X (α • (√(α * e))⁻¹ • y) / heat 1 (uu e α v) (α • (√(α * e))⁻¹ • y)) +
        Real.log (D.Lsum ϑ e a α v X f ((√(α * e))⁻¹ • y) / D.L₀ e a α v X ((√(α * e))⁻¹ • y)) := by
  have hD := hF.ok
  have hK0 := hD.KK_pos k
  obtain ⟨m, C, hm, hbdd⟩ := factors_bounded hF hlam k hv
  obtain ⟨m', U, K₀, hm', hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  refine (((hbdd.and (fixed_scale hF hlam k hv)).and (along_band h3 hlam _)).and ((factors_smooth hF hlam k hv).and (quotient_facts (ϑ := ϑ) hF hlam k hv))).mono hK0
    fun e a α he ha hα hα1 hαe ⟨⟨⟨⟨_, h5⟩, h7⟩, h10⟩, h11, h12⟩ X hX f hf ε hε s p b₀ hP hb₀ => ?_
  subst hε
  let _ : Fintype (D.ret ε.1 a) := (hD.finite_ret ε.1 ha).fintype
  have hv0 : ∀ x, 0 < v x := fun x => hm'.trans_le (h1 x)
  obtain ⟨b1, b2, -, b4, b5, b6⟩ := h7 X hX f hf
  obtain ⟨-, s2, -, -, -, s3⟩ := h11 X hX
  obtain ⟨q1, q2, -, -⟩ := h12 X hX f hf
  obtain ⟨Z, hZ, hp⟩ := target_density hD ha hα hv0 b1.continuous b2 hP b5.continuous
  have hu : ContDiff ℝ ∞ (uu ε.1 α v) := h10.contDiff
  obtain ⟨g1, -⟩ := heat_jet hu (k := 0) (A := U) (fun j => ⟨_, fun x => h10.norm_iteratedFDeriv_le zero_le_one hU.le j x⟩) fun j hj x =>
    (h10.norm_iteratedFDeriv_le zero_le_one hU.le j x).trans_eq (by rw [one_pow, one_mul])
  exact log_ratio_formula hlam hα hα1 hαe (fun w => hv0 _) hu (fun w => hm'.trans_le (heat_bounds hu.continuous (fun x => h1 _) (fun x => h2 _) w).1) g1
    (fun w => hm.trans_le (h5 X hX f hf w).1) (s3 f hf).1 (fun w => hm.trans_le (h5 X hX f hf w).2.2.1) s2 q1 q2 b6 b5 hZ hp hb₀

/-- **l. 10221–10233** -/
theorem strict_target_and_log_ratio {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) {v : E d → ℝ}
    (hv : IsBandLimitedFactor v) : Along (D.KK k) lam fun e a α => (∃ X, D.IsMotion e a X ∧ ∃ f, D.IsInverse χ e a α v X f ∧
        ∀ j ∈ D.ret e a, gradient (D.fX ϑ e a α v X f) (D.pos a X j) = 0) ∧
      ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → (∀ j ∈ D.ret e a, gradient (D.fX ϑ e a α v X f) (D.pos a X j) = 0) → ∀ ε : Coeff, ε.1 = e →
        (∃ s p : PTwo (E d), IsPair ε (D.sig e a α v X) (D.bet ϑ e a α v X f) s p) ∧
        ∀ s p b : PTwo (E d), IsPair ε (D.sig e a α v X) (D.bet ϑ e a α v X f) s p → IsScaledBackground ε lam α v b →
          HasStrictEquilibrium ε p s ∧ HasAnalyticDensity p.meas ∧ ∃ K : ℝ, HasLogRatio p b fun y => K +
            Real.log (D.cX ϑ e a α v X f ((√(α * e))⁻¹ • y) / uu e α v ((√(α * e))⁻¹ • y)) +
            Real.log (D.ρ e a α v X (α • (√(α * e))⁻¹ • y) / heat 1 (uu e α v) (α • (√(α * e))⁻¹ • y)) +
            Real.log (D.Lsum ϑ e a α v X f ((√(α * e))⁻¹ • y) / D.L₀ e a α v X ((√(α * e))⁻¹ • y)) := by
  have hD := hF.ok
  have hK0 := hD.KK_pos k
  obtain ⟨m', U, K₀, hm', hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  obtain ⟨c₁, hc₁, hsite⟩ := log_ratio_at_sites hF hlam k hB
  obtain ⟨cs, hcs, -, hsep⟩ := lattice_separation hD.discrete hD.cubature.distinct
  obtain ⟨Cs, hsep⟩ := hsep D hD rfl rfl
  refine ((exists_critical hF hlam k hB hv).and (((ret_nonempty hF hlam k hv).and ((fixed_scale hF hlam k hv).and (hsite v hv 1 one_pos))).and
    ((hsep lam hlam _ hK0).and (target_log_ratio hF hlam k hv)))).mono hK0
    fun e a α he ha hα hα1 hαe ⟨h4, ⟨h6, h7, h8⟩, h9, h12⟩ => ⟨h4, fun X hX f hf hcrit ε hε => ?_⟩
  subst hε
  let _ : Fintype (D.ret ε.1 a) := (hD.finite_ret ε.1 ha).fintype
  have : Nonempty (D.ret ε.1 a) := h6.coe_sort
  have hv0 : ∀ x, 0 < v x := fun x => hm'.trans_le (h1 x)
  obtain ⟨b1, b2, ⟨C', b, hb, b3⟩, b4, b5, b6⟩ := h7 X hX f hf
  have hc := cj_pos (ε := ε) (α := α) (X := X) hD ha hv0
  obtain ⟨b', hb', hmom⟩ := bet_moment hα b1.continuous b2 hb b3
  have hne := bet_ne_zero hα b1.continuous b2
  have hsig := sig_eq (D := D) (ε := ε) (a := a) hα (v := v) (X := X)
  have hs := root_pos (ε := ε) hα
  constructor
  · let en := (Fintype.equivFin (D.ret ε.1 a)).symm
    have : Nonempty (Fin (Fintype.card (D.ret ε.1 a))) := en.nonempty
    obtain ⟨s, p, h⟩ := Cut.exists_pair (ε := ε) (z := fun i => dil (√(α * ε.1)) hs (D.pos a X (en i).1)) (c := fun i => cj D ε.1 a α v X (en i)) (fun i => hc _) hb' hmom hne
    refine ⟨s, p, ?_⟩
    rw [Equiv.sum_comp en fun j => ENNReal.ofReal (cj D ε.1 a α v X j) • Measure.dirac (dil (√(α * ε.1)) hs (D.pos a X j.1)), ← hsig] at h
    exact h
  · intro s p b₀ hP hb₀
    have hP' : Cut.IsPair ε (D.sig ε.1 a α v X) (D.bet ϑ ε.1 a α v X f) s p := hP
    rw [hsig] at hP'
    have hfX := logFG_eq (X := X) (v := v) hα b1.continuous b2
    have hinj : Function.Injective fun i : D.ret ε.1 a => D.pos a X i.1 := fun i j hij => by
      by_contra hij'
      have h13 := (h9 X hX).2 i.1 j.1 fun h => hij' (Subtype.ext h)
      have h14 : D.pos a X i.1 = D.pos a X j.1 := hij
      rw [h14, sub_self, norm_zero] at h13
      have : 0 < cs / 2 * a * √(α * ε.1) := by positivity
      linarith
    have hl := Par.l_pos (D := D) a
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨n, en, a', κ, h⟩ := hP'.exists_strict hinj hc hb' hmom hne (fun i => by rw [hfX]; exact hcrit i.1 i.2) (κ := c₁ * D.l a * a⁻¹ ^ 2) (by positivity) fun i y => by
        rw [hfX]
        refine (h8 X hX f hf i.1 i.2).2.1 _ ?_ y
        rw [Metric.mem_closedBall, dist_eq_norm, show D.pos a X i.1 = D.pos0 a i.1 + X i.1 from rfl, add_sub_cancel_left]
        exact hX.1 _
      exact ⟨n, _, a', κ, h⟩
    · refine hP'.hasAnalyticDensity hc hb' hmom ?_
      rw [bet_eq hα]
      exact Cut.hasAnalyticDensity_map _ b1 b2
    · exact h12 X hX f hf ε rfl s p b₀ hP hb₀
end SGF.MeshText
