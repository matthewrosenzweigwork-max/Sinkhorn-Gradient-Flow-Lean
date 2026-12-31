module
public import SinkhornGradientFlow.Nested.MeshTarget
import SinkhornGradientFlow.Nested.MeshFactors
import SinkhornGradientFlow.Background.RateJets
import SinkhornGradientFlow.Background.LogRatio
import SinkhornGradientFlow.Background.BackgroundDensity

/-! # N219: the bound of the log ratio

Manuscript, (sh:loss), l. 10241-10253. The three logarithms are bounded in the coordinate `w`; the additive constant is bounded by the
error at order zero, since both laws are probability measures; each derivative in `y` costs `(αε)^{-1/2}`. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped Nat ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

/-- the log ratio is determined by the two laws -/
theorem logRatio_unique {p b : PTwo (E d)} {G G' : E d → ℝ} (h : HasLogRatio p b G) (h' : HasLogRatio p b G') (hb : (volume : Measure (E d)) ≪ b.meas) : G = G' := by
  have m1 := h.1.continuous.measurable
  have m2 := h'.1.continuous.measurable
  have hf : ∫⁻ x, ENNReal.ofReal (Real.exp (G x)) ∂b.meas ≠ ⊤ := by
    have h1 : p.meas univ = 1 := measure_univ
    rw [h.2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [h1]; exact ENNReal.one_ne_top
  have h2 := (withDensity_eq_iff (by fun_prop) (by fun_prop) hf).1 (h.2.symm.trans h'.2)
  refine (Continuous.ae_eq_iff_eq volume h.1.continuous h'.1.continuous).1 ?_
  filter_upwards [hb.ae_le h2] with x hx
  exact Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 hx)

/-- the background charges all sets of positive volume -/
theorem volume_ac_background {ε : Coeff} {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hα1 : α < 1) (hαe : 1 - α ^ 2 = ε.1 * lam * α) {v : E d → ℝ} (hu0 : ∀ w, 0 < uu ε.1 α v w)
    (hu : Continuous (uu ε.1 α v)) (hH0 : ∀ w, 0 < heat 1 (uu ε.1 α v) w) (hH : Continuous (heat 1 (uu ε.1 α v))) {b : PTwo (E d)} (hb : IsScaledBackground ε lam α v b) :
    (volume : Measure (E d)) ≪ b.meas := by
  obtain ⟨K, hK, h⟩ := background_eq hlam hα hα1 hαe hu0 hu hH0 hH hb
  have hT := (dil (d := d) (√(α * ε.1)) (root_pos hα)).continuous.measurable
  have hc := continuous_gauss (V := E d)
  have h1 : (volume : Measure (E d)) ≪ volume.withDensity fun w => ENNReal.ofReal (K * (gauss w * Real.exp (‖α • w‖ ^ 2 / 2) * (uu ε.1 α v w * heat 1 (uu ε.1 α v) (α • w)))) :=
    withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun w => (ENNReal.ofReal_pos.2 (by
      have := gauss_pos w; have := hu0 w; have := hH0 (α • w); positivity)).ne')
  obtain ⟨K₁, -, h2⟩ := exists_volume_eq_map (T := (dil (d := d) (√(α * ε.1)) (root_pos hα) : E d →L[ℝ] E d)) (T' := ((dil (d := d) (√(α * ε.1)) (root_pos hα)).symm : E d →L[ℝ] E d))
    (dil (d := d) (√(α * ε.1)) (root_pos hα)).apply_symm_apply
  rw [h]
  refine Measure.AbsolutelyContinuous.trans ?_ (h1.map hT)
  have h3 := h2 (fun _ => 1) measurable_const
  simp only [ENNReal.ofReal_one] at h3
  have h4 : ((volume : Measure (E d)).withDensity fun _ => (1 : ℝ≥0∞)) = volume := withDensity_one
  exact (h4.symm.trans h3).absolutelyContinuous.trans ((withDensity_absolutelyContinuous _ _).map hT)

/-- the logarithm of a quotient `g/h` with `g - h` small and `h` bounded below -/
theorem jetLe_log_quotient (k : ℕ) {m U : ℝ} (hm : 0 < m) : ∃ Q : ℝ, 0 < Q ∧ ∀ p q : E d → ℝ, ContDiff ℝ ∞ p → ContDiff ℝ ∞ q → (∀ x, m ≤ q x) → (∀ x, JetLe k q x U) →
    ∀ τ : ℝ, (∀ x, JetLe k (fun x => p x - q x) x τ) → Q * τ ≤ 1 / 2 → ∀ x, JetLe k (fun x => Real.log (p x / q x)) x (Q * τ) := by
  set m₀ := min m 1
  have hm₀ : 0 < m₀ := by positivity
  set A := (2 : ℝ) ^ k * (k ! * (k ! * m₀⁻¹ ^ (k + 1)) * (max U 1) ^ k) with hA
  have hA0 : 0 < A := by positivity
  have hl := logConst_pos k
  refine ⟨(logConst k + 1) * A, by positivity, fun p q hp hq h1 h2 τ h3 h4 x => ?_⟩
  have hτ : 0 ≤ τ := (h3 x).nonneg
  have hq0 : ∀ x, 0 < q x := fun x => hm.trans_le (h1 x)
  have h5 : ∀ x, JetLe k (fun x => p x / q x - 1) x (A * τ) := fun x => by
    have := (h3 x).div ((h2 x).mono (le_max_left U 1)) (hp.sub hq) hq hq0 hm₀ (min_le_right _ _) ((min_le_left _ _).trans (h1 x)) (le_max_right _ _)
    have e1 : (fun x => p x / q x - 1) = fun x => (p x - q x) / q x := by funext x; rw [sub_div, div_self (hq0 x).ne']
    rw [e1]
    exact this.mono (le_of_eq (by rw [hA]; ring))
  have h6 : A * τ ≤ (logConst k + 1) * A * τ := by
    have : 0 ≤ logConst k * (A * τ) := by positivity
    linarith
  refine (JetLe.log (hp.div hq fun x => (hq0 x).ne') h5 (h6.trans h4) x).mono ?_
  have : 0 ≤ A * τ := by positivity
  linarith

/-- **(sh:loss)**, l. 10241–10253 -/
theorem loss {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) {v : E d → ℝ}
    (hv : IsBandLimitedFactor v) : ∃ C : ℝ, Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ ε : Coeff, ε.1 = e →
      ∀ (s p b : PTwo (E d)) (G : E d → ℝ), IsPair ε (D.sig e a α v X) (D.bet ϑ e a α v X f) s p → IsScaledBackground ε lam α v b → HasLogRatio p b G →
        (∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i G y‖ ≤ C * (α * e) ^ (-(k / 2 : ℝ)) * (e⁻¹ ^ d + 1 + e⁻¹ ^ k) * Real.exp (-(D.b / 2 / a ^ 2))) ∧
        C * (α * e) ^ (-(k / 2 : ℝ)) * (e⁻¹ ^ d + 1 + e⁻¹ ^ k) * Real.exp (-(D.b / 2 / a ^ 2)) ≤ C * 3 * D.α₀ ^ (-(k / 2 : ℝ)) * e ^ 2 := by
  have hD := hF.ok
  have hK0 := hD.KK_pos k
  have hα₀ := hD.α₀_pos
  obtain ⟨m, C, hm, hbdd⟩ := factors_bounded hF hlam k hv
  obtain ⟨m', U, K₀, hm', hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  obtain ⟨CF, hfac⟩ := factor_bound hF hlam k hv
  obtain ⟨CL, hlast⟩ := last_logarithm hF hlam k hB
  obtain ⟨Q, hQ, hlog⟩ := jetLe_log_quotient (d := d) k (U := U) hm'
  set S := Q * |CF| + |CL| ^ 3 with hS
  have hS0 : 0 ≤ S := by positivity
  have hsm : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < 1 / (2 * (Q * |CF| + 1)) ∧ e < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 1 / (2 * (Q * |CF| + 1))), Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with e h h' using ⟨h.2, h'.2⟩
  refine ⟨2 * S, ((((hbdd.and (fixed_scale hF hlam k hv)).and ((along_band h3 hlam _).and (target_log_ratio hF hlam k hv))).and
    ((factors_smooth hF hlam k hv).and (quotient_facts (ϑ := ϑ) hF hlam k hv))).and (((hfac _ hK0).and (hlast v hv)).and ((Along.of_eps hsm).and (Along.alpha hlam hD.α₀_lt)))).mono hK0
    fun e a α he ha hα hα1 hαe ⟨⟨⟨⟨⟨h4, h5⟩, h6⟩, h7, h8⟩, h9, h10⟩, ⟨h11, h12⟩, ⟨h13, h14⟩, h15⟩ X hX f hf ε hε s p b G hP hb hG => ?_⟩
  subst hε
  set e := ε.1
  set η := Real.exp (-(D.b / 2 / a ^ 2)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hei : 1 ≤ e⁻¹ := (one_le_inv₀ he).2 h14.le
  have hed : 1 ≤ e⁻¹ ^ d := one_le_pow₀ hei
  have hek : 1 ≤ e⁻¹ ^ k := one_le_pow₀ hei
  obtain ⟨-, b2, -, b4, b5, b6⟩ := h6 X hX f hf
  obtain ⟨-, s2, -, -, -, s3⟩ := h9 X hX
  obtain ⟨q1, q2, -, -⟩ := h10 X hX f hf
  have hu : ContDiff ℝ ∞ (uu e α v) := h7.contDiff
  have huj : ∀ j x, ‖iteratedFDeriv ℝ j (uu e α v) x‖ ≤ U := fun j x => (h7.norm_iteratedFDeriv_le zero_le_one hU.le j x).trans_eq (by rw [one_pow, one_mul])
  obtain ⟨g1, g2⟩ := heat_jet hu (k := k) (A := U) (fun j => ⟨_, huj j⟩) fun j _ x => huj j x
  have hu0 : ∀ w, m' ≤ uu e α v w := fun w => h1 _
  have hH0 : ∀ w, m' ≤ heat 1 (uu e α v) w := fun w => (heat_bounds hu.continuous hu0 (fun x => h2 _) w).1
  obtain ⟨K, hK⟩ := h8 X hX f hf ε rfl s p b hP hb
  have hvb := volume_ac_background hlam hα hα1 hαe (fun w => hm'.trans_le (hu0 w)) hu.continuous (fun w => hm'.trans_le (hH0 w)) g1.continuous hb
  rw [logRatio_unique hG hK hvb]
  -- the three logarithms
  have hsmall : e⁻¹ ^ d * η ≤ e := by
    rw [h4, show e⁻¹ ^ d = e ^ (-(d : ℝ)) by rw [Real.rpow_neg he.le, Real.rpow_natCast, inv_pow], ← Real.rpow_add he]
    calc _ ≤ e ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge he h14.le (by linarith [le_max_left (d : ℝ) k])
      _ = e := Real.rpow_one e
  have hτ : Q * (|CF| * e⁻¹ ^ d * η) ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at h13
    calc _ = Q * |CF| * (e⁻¹ ^ d * η) := by ring
      _ ≤ Q * |CF| * e := by gcongr
      _ ≤ _ := by linarith
  have hτ' : |CF| * η ≤ |CF| * e⁻¹ ^ d * η := by
    have := mul_le_mul_of_nonneg_left hed (show 0 ≤ |CF| * η by positivity)
    linarith
  have j1 := hlog (D.cX ϑ e a α v X f) (uu e α v) (s3 f hf).1 hu hu0 (fun x j _ => huj j x) (|CF| * e⁻¹ ^ d * η) (fun x j hj =>
    ((h11 X hX f hf j hj x).1).trans (by gcongr; exact le_abs_self _)) hτ
  have j2 := hlog (D.ρ e a α v X) (heat 1 (uu e α v)) s2 g1 hH0 (fun x j hj => g2 j hj x) (|CF| * η) (fun x j hj =>
    ((h11 X hX f hf j hj x).2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hη0.le)) ((mul_le_mul_of_nonneg_left hτ' hQ.le).trans hτ)
  have hR : 0 < D.R e a := div_pos hD.B₀_pos (mul_pos he ha)
  have hl := Par.l_pos (D := D) a
  have ht := Par.t_pos (D := D) a
  have j3 : ∀ w, JetLe k (fun w => Real.log (D.Lsum ϑ e a α v X f w / D.L₀ e a α v X w)) w (|CL| ^ 3 * e⁻¹ ^ k * η) := fun w i hi => by
    obtain ⟨r1, r2, r3⟩ := h12 X hX f hf
    refine (r1 i hi w).trans ?_
    calc _ = CL * ((1 + D.R e a) ^ k * D.l a * (D.t a)⁻¹ ^ D.J) := by ring
      _ ≤ |CL| * ((1 + D.R e a) ^ k * D.l a * (D.t a)⁻¹ ^ D.J) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |CL| * (CL * (e⁻¹ ^ k * a⁻¹ ^ k * Real.exp (-((D.B - D.J) * D.b / a ^ 2)))) := mul_le_mul_of_nonneg_left (r2.trans_eq (by ring)) (abs_nonneg _)
      _ ≤ |CL| * (|CL| * (e⁻¹ ^ k * a⁻¹ ^ k * Real.exp (-((D.B - D.J) * D.b / a ^ 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (abs_nonneg _)
      _ ≤ |CL| * (|CL| * (CL * (e⁻¹ ^ k * η))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (r3.trans_eq (by ring)) (abs_nonneg _)) (abs_nonneg _)
      _ ≤ |CL| * (|CL| * (|CL| * (e⁻¹ ^ k * η))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  have hL₀ : D.L₀ e a α v X = D.GD e a α v X := funext fun w => L₀_eq_GD w
  have c1 : ContDiff ℝ ∞ fun w => Real.log (D.cX ϑ e a α v X f w / uu e α v w) := ((s3 f hf).1.div hu fun x => (hm'.trans_le (hu0 x)).ne').log fun x =>
    (div_pos (hm.trans_le (h5 X hX f hf x).1) (hm'.trans_le (hu0 x))).ne'
  have c2 : ContDiff ℝ ∞ fun w => Real.log (D.ρ e a α v X w / heat 1 (uu e α v) w) := (s2.div g1 fun x => (hm'.trans_le (hH0 x)).ne').log fun x =>
    (div_pos (hm.trans_le (h5 X hX f hf x).2.2.1) (hm'.trans_le (hH0 x))).ne'
  have c3 : ContDiff ℝ ∞ fun w => Real.log (D.Lsum ϑ e a α v X f w / D.L₀ e a α v X w) := by
    rw [hL₀]; exact (b5.div q2 fun x => (q1 x).ne').log fun x => (div_pos (b6 x) (q1 x)).ne'
  have c2' : ContDiff ℝ ∞ fun w : E d => Real.log (D.ρ e a α v X (α • w) / heat 1 (uu e α v) (α • w)) := c2.comp (contDiff_id.const_smul α)
  set Fw : E d → ℝ := fun w => Real.log (D.cX ϑ e a α v X f w / uu e α v w) + Real.log (D.ρ e a α v X (α • w) / heat 1 (uu e α v) (α • w)) +
    Real.log (D.Lsum ϑ e a α v X f w / D.L₀ e a α v X w) with hFw
  have cF : ContDiff ℝ ∞ Fw := (c1.add c2').add c3
  set E₀ := S * (e⁻¹ ^ d + 1 + e⁻¹ ^ k) * η with hE₀
  have jF : ∀ w, JetLe k Fw w E₀ := fun w => by
    refine (((j1 w).add (jetLe_dil (j2 (α • w)) c2 hα.le hα1.le) c1 c2').add (j3 w) (c1.add c2') c3).mono ?_
    have z1 : 0 ≤ Q * |CF| * (e⁻¹ ^ k * η) := by positivity
    have z2 : 0 ≤ |CL| ^ 3 * ((e⁻¹ ^ d + 1) * η) := by positivity
    rw [hE₀, hS]
    linarith
  -- the additive constant
  have hsq := root_pos (ε := ε) hα
  set r := √(α * e) with hr
  have hrl : r ≤ 1 := Real.sqrt_le_one.2 (mul_le_one₀ hα1.le he.le h14.le)
  have hri : 1 ≤ r⁻¹ := (one_le_inv₀ hsq).2 hrl
  have hform : (fun y : E d => K + Real.log (D.cX ϑ e a α v X f (r⁻¹ • y) / uu e α v (r⁻¹ • y)) + Real.log (D.ρ e a α v X (α • r⁻¹ • y) / heat 1 (uu e α v) (α • r⁻¹ • y)) +
      Real.log (D.Lsum ϑ e a α v X f (r⁻¹ • y) / D.L₀ e a α v X (r⁻¹ • y))) = fun y => K + Fw (r⁻¹ • y) := by funext y; rw [hFw]; ring
  rw [hform] at hK ⊢
  have hKb : |K| ≤ E₀ := abs_log_const_le (p := p.meas) (b := b.meas) (f := fun y => Fw (r⁻¹ • y)) hK.2 fun y => (jF _).abs_le
  have hE0 : 0 ≤ E₀ := (abs_nonneg _).trans hKb
  have hrk : r⁻¹ ^ k = (α * e) ^ (-(k / 2 : ℝ)) := by
    rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  constructor
  · intro i hi y
    have j4 := JetLe.comp_clm (r⁻¹ • ContinuousLinearMap.id ℝ (E d)) hri (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
      simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg (inv_pos.2 hsq).le]; exact le_rfl) (y := y) (jF ((r⁻¹ • ContinuousLinearMap.id ℝ (E d)) y)) cF
    have c4 : ContDiff ℝ ∞ fun x : E d => Fw ((r⁻¹ • ContinuousLinearMap.id ℝ (E d)) x) := cF.comp (ContinuousLinearMap.contDiff _)
    have j5 := (jetLe_const k K y).add j4 contDiff_const c4
    refine (j5 i hi).trans ?_
    have h16 : 1 ≤ r⁻¹ ^ k := one_le_pow₀ hri
    calc _ ≤ E₀ * r⁻¹ ^ k + E₀ * r⁻¹ ^ k := add_le_add (hKb.trans (le_mul_of_one_le_right hE0 h16)) le_rfl
      _ = _ := by rw [← hrk, hE₀]; ring
  · have h17 : (α * e) ^ (-(k / 2 : ℝ)) ≤ D.α₀ ^ (-(k / 2 : ℝ)) * e ^ (-(k / 2 : ℝ)) := by
      rw [Real.mul_rpow hα.le he.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hα₀ h15 (by linarith)) (Real.rpow_nonneg he.le _)
    set M := max (d : ℝ) k with hM
    have z1 : e⁻¹ ^ d ≤ e ^ (-M) := by
      rw [show e⁻¹ ^ d = e ^ (-(d : ℝ)) by rw [Real.rpow_neg he.le, Real.rpow_natCast, inv_pow]]
      exact Real.rpow_le_rpow_of_exponent_ge he h14.le (neg_le_neg (le_max_left _ _))
    have z2 : e⁻¹ ^ k ≤ e ^ (-M) := by
      rw [show e⁻¹ ^ k = e ^ (-(k : ℝ)) by rw [Real.rpow_neg he.le, Real.rpow_natCast, inv_pow]]
      exact Real.rpow_le_rpow_of_exponent_ge he h14.le (neg_le_neg (le_max_right _ _))
    have z3 : e⁻¹ ^ d + 1 + e⁻¹ ^ k ≤ 3 * e ^ (-M) := by linarith
    have hα0k : 0 < D.α₀ ^ (-(k / 2 : ℝ)) := Real.rpow_pos_of_pos hα₀ _
    calc _ ≤ 2 * S * (D.α₀ ^ (-(k / 2 : ℝ)) * e ^ (-(k / 2 : ℝ))) * (3 * e ^ (-M)) * η := by gcongr
      _ = 2 * S * 3 * D.α₀ ^ (-(k / 2 : ℝ)) * (e ^ (-(k / 2 : ℝ)) * e ^ (-M) * e ^ (M + k / 2 + 2)) := by rw [h4]; ring
      _ = _ := by
        rw [← Real.rpow_add he, ← Real.rpow_add he, show -(k / 2 : ℝ) + -M + (M + k / 2 + 2) = (2 : ℕ) by push_cast; ring, Real.rpow_natCast]
end SGF.MeshText
