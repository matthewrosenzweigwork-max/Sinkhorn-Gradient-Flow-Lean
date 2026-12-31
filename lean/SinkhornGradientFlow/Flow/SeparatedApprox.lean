module
public import SinkhornGradientFlow.Dense.Approx
public import SinkhornGradientFlow.Flow.MeshSeparates
public import SinkhornGradientFlow.Background.Jets
import SinkhornGradientFlow.Dense.Perturb
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Flow.BandFactorApprox
import SinkhornGradientFlow.Flow.AverageLimit
import SinkhornGradientFlow.Flow.SharpLower
import SinkhornGradientFlow.Functional.Gaussian
import SinkhornGradientFlow.Strict.TargetBounds

/-! # Approximation of every potential by separated targets

Manuscript, l. 10307–10358: near every smooth potential of the class, locally with `k` derivatives, there is for every small coefficient `ε` a target
on whose neighborhood the lower bound of Theorem 2.13 holds with the factor `c₀/√k`; `c₀` depends on `d` and `L` only. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense SGF.Scaling
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ} {m L κ : ℝ}

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {U Q h : V → ℝ}

theorem IsClass.sub_small (hQ : IsClass (m + κ) (L - κ) Q) (ch : ContDiff ℝ ∞ h) (hh : ∀ x, ‖iteratedFDeriv ℝ 2 h x‖ ≤ κ) : IsClass m L fun x => Q x - h x := by
  refine ⟨hQ.1.sub ch, ?_, ?_⟩
  · have := hQ.2.1.sub_small hQ.contDiff_two (ch.of_le (by simp)) hh
    rwa [add_sub_cancel_right] at this
  · have := hQ.2.2.sub_small hQ.contDiff_two (ch.of_le (by simp)) hh
    rwa [sub_add_cancel] at this

theorem near_sub_small {R δ : ℝ} {k : ℕ} (cQ : ContDiff ℝ ∞ Q) (ch : ContDiff ℝ ∞ h) (hh : ∀ x, JetLe k h x δ) : Near R δ k (fun x => Q x - h x) Q := fun i hi x _ => by
  have e1 : iteratedFDeriv ℝ i (fun x => Q x - h x) x = iteratedFDeriv ℝ i Q x - iteratedFDeriv ℝ i h x :=
    iteratedFDeriv_sub_apply (cQ.of_le (le_infty i)).contDiffAt (ch.of_le (le_infty i)).contDiffAt
  rw [e1, sub_sub_cancel_left, norm_neg]
  exact hh x i hi

theorem near_add_const {R δ : ℝ} {k : ℕ} (cQ : ContDiff ℝ ∞ Q) (cU : ContDiff ℝ ∞ U) {c : ℝ} (hN : Near R δ k Q fun x => U x + -c) : Near R δ k (fun x => Q x + c) U := fun i hi x hx => by
  have h1 := hN i hi x hx
  have cc : ContDiffAt ℝ i (fun _ : V => c) x := contDiffAt_const
  have e1 : iteratedFDeriv ℝ i (fun x => Q x + c) x = iteratedFDeriv ℝ i Q x + iteratedFDeriv ℝ i (fun _ => c) x :=
    iteratedFDeriv_add_apply (cQ.of_le (le_infty i)).contDiffAt cc
  have e2 : iteratedFDeriv ℝ i (fun x => U x + -c) x = iteratedFDeriv ℝ i U x - iteratedFDeriv ℝ i (fun _ => c) x := by
    rw [show (fun x => U x + -c) = fun x => U x - c from funext fun x => (sub_eq_add_neg _ _).symm]
    exact iteratedFDeriv_sub_apply (cU.of_le (le_infty i)).contDiffAt cc
  rw [e2] at h1
  rw [e1]
  convert h1 using 2; abel

end general

/-- a law with potential `λ|x|²/2 - T` is the Gaussian tilted by `T` -/
theorem tilted_of_hasPotential {lam : ℝ} (hlam : 0 < lam) {T : E d → ℝ} {b : PTwo (E d)} (hb : HasPotential b fun x => lam * ‖x‖ ^ 2 / 2 - T x) :
    b.meas = (multivariateGaussian 0 (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))).tilted T := by
  have hi : Integrable (fun x : E d => Real.exp (-(‖x - 0‖ ^ 2 / (2 * lam⁻¹)))) := by
    refine (integrable_exp_neg_mul_sq_norm (V := E d) (half_pos hlam)).congr (ae_of_all _ fun x => ?_)
    beta_reduce; rw [sub_zero]; congr 1; field_simp
  rw [hb, multivariateGaussian_smul_one_eq_gibbsMeasure 0 (inv_pos.2 hlam), Port.gibbsMeasure_def, tilted_tilted hi]
  congr 1
  funext x
  rw [Pi.add_apply, sub_zero]; field_simp; ring

/-- the parameter `α` tends to one with the coefficient -/
theorem exists_alpha_family {lam : ℝ} (hlam : 0 < lam) : ∃ a : ℝ → ℝ, (∀ e, 0 < e → 0 < a e ∧ a e < 1 ∧ 1 - a e ^ 2 = e * lam * a e) ∧ Tendsto a (𝓝[>] 0) (𝓝 1) := by
  choose! a ha using fun (e : ℝ) (he : 0 < e) => exists_one_sub_sq_eq (s := e * lam) (mul_pos he hlam)
  refine ⟨a, ha, ?_⟩
  have h1 : Tendsto (fun e : ℝ => 1 - e * lam) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun e : ℝ => 1 - e * lam) (𝓝 0) (𝓝 (1 - 0 * lam)) := (by fun_prop : Continuous fun e : ℝ => 1 - e * lam).tendsto 0
    rw [zero_mul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    obtain ⟨h2, h3, h4⟩ := ha e he
    have h5 : 0 < e * lam := mul_pos he hlam
    nlinarith
  · filter_upwards [self_mem_nhdsWithin] with e he using (ha e he).2.1.le

/-- **approximation of an arbitrary smooth potential**, l. 10307–10358, in the units `m = 1` -/
theorem separated_approx_unit (hd : 3 ≤ d) {L : ℝ} (hL : 1 < L) : ∃ c₀ > 0, ∀ U : E d → ℝ, IsClass 1 L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ → 2 ≤ k →
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = e → ∃ (p : PTwo (E d)) (U' : E d → ℝ), IsClass 1 L U' ∧ HasPotential p U' ∧ Near R δ k U' U ∧
      HasAnalyticDensity p.meas ∧ IsSeparated ε 1 L (c₀ / √k * sharpRate 1 ε.1) p := by
  obtain ⟨c₀, hc₀, H⟩ := mesh_separates hd hL
  refine ⟨c₀, hc₀, fun U hU R δ k hδ hk => ?_⟩
  set lam := (1 + L) / 2 with hlam
  have hlam0 : 0 < lam := by rw [hlam]; linarith
  -- the compactly supported perturbation
  obtain ⟨f, κ, cf, hfc, -, hκ, hQ, hN⟩ := compact_perturbation (lam := lam) (by linarith : (1 : ℝ) < lam) (by linarith) (hU.add_const (-U 0)) (by simp) R (half_pos hδ) k
  set η := min (δ / 2) κ with hη
  have hη0 : 0 < η := lt_min (half_pos hδ) hκ
  -- the band-limited factor
  obtain ⟨W, hW1, hW2, ⟨c, hc, hW3⟩, hW4⟩ := exists_band_factors (w := fun x => 1 / 2 * f x) (contDiff_const.mul cf) hfc.mul_left
  obtain ⟨n, hn⟩ := (hW4 k (η / 8) (by positivity)).exists
  set v := W n with hv
  have cv : ContDiff ℝ ∞ v := hW2 n
  have hvc : ∀ x, c ≤ v x := hW3 n
  obtain ⟨-, g, -, hg, -⟩ := hW1 n
  obtain ⟨-, ⟨C, hC⟩, K, hK⟩ := bounds_of_schwartz (v := v) g fun x => by simpa using congrArg Complex.re (hg x)
  -- the average for small coefficients
  obtain ⟨a, ha, ha1⟩ := exists_alpha_family hlam0
  have hs : Tendsto (fun e => a e * e) (𝓝[>] 0) (𝓝 0) := by simpa using ha1.mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
  obtain ⟨S1, S2⟩ := smallJets_log_heat (l := 𝓝[>] (0 : ℝ)) cv hC hK hc hvc ha1 hs (by
    filter_upwards [self_mem_nhdsWithin] with e he using ⟨(ha e he).1, (ha e he).2.1.le⟩)
  filter_upwards [H k (by omega) v (hW1 n) (η / 2) (by positivity), S1, S2 k (η / 4) (by positivity), self_mem_nhdsWithin] with e h1 h2 h3 he ε hε
  obtain ⟨hα, hα1, hαe⟩ := ha e he
  have cl : ContDiff ℝ ∞ fun x => Real.log (v x) := contDiff_log_of_pos cv fun x => hc.trans_le (hvc x)
  have ch : ContDiff ℝ ∞ fun x => Real.log (heat (a e * e) v (a e • x)) := contDiff_log_of_pos h2.1 fun x => hc.trans_le (h2.2 x)
  set T : E d → ℝ := fun x => Real.log (v x * heat (a e * e) v (a e • x)) with hT
  have hT' : ∀ x, T x = Real.log (v x) + Real.log (heat (a e * e) v (a e • x)) := fun x => Real.log_mul (hc.trans_le (hvc x)).ne' (hc.trans_le (h2.2 x)).ne'
  have cT : ContDiff ℝ ∞ T := by rw [show T = _ from funext hT']; exact cl.add ch
  have ch2 : ContDiff ℝ ∞ fun x => 1 / 2 * f x := contDiff_const.mul cf
  have jT : ∀ x, JetLe k (fun x => T x - f x) x (η / 2) := fun x => by
    have h4 := ((hn x).add (hn x) (cl.sub ch2) (cl.sub ch2)).add (h3 x) ((cl.sub ch2).add (cl.sub ch2)) (ch.sub cl)
    have e1 : (fun x => T x - f x) = fun x => (Real.log (v x) - 1 / 2 * f x + (Real.log (v x) - 1 / 2 * f x)) + (Real.log (heat (a e * e) v (a e • x)) - Real.log (v x)) :=
      funext fun x => by rw [hT']; ring
    rw [e1]
    exact h4.mono (by linarith)
  have hQb : IsClass 1 L fun x => lam * ‖x‖ ^ 2 / 2 - f x - (T x - f x) := IsClass.sub_small hQ (cT.sub cf) fun x =>
    (jT x 2 hk).trans (by linarith [min_le_right (δ / 2) κ])
  obtain ⟨b, hb⟩ := hQb.exists_law one_pos
  have hbs : IsScaledBackground ε lam (a e) v b := by
    rw [IsScaledBackground, hε]
    refine tilted_of_hasPotential hlam0 ?_
    have e1 : (fun x : E d => lam * ‖x‖ ^ 2 / 2 - f x - (T x - f x)) = fun x => lam * ‖x‖ ^ 2 / 2 - T x := funext fun x => by ring
    rwa [e1] at hb
  obtain ⟨p, γ, p1, p2, p3, p4⟩ := h1 ε (a e) b hε hα hα1 hαe hbs
  have cγ := p2.1
  have jh : ∀ x, JetLe k (fun x => (T x - f x) + γ x) x η := fun x => ((jT x).add (fun j hj => p3 j hj x) (cT.sub cf) cγ).mono (by linarith)
  have hQp : IsClass 1 L fun x => lam * ‖x‖ ^ 2 / 2 - f x - ((T x - f x) + γ x) := IsClass.sub_small hQ ((cT.sub cf).add cγ) fun x => (jh x 2 hk).trans (min_le_right _ _)
  have hpot : HasPotential p fun x => lam * ‖x‖ ^ 2 / 2 - f x - ((T x - f x) + γ x) := by
    have := p2.hasPotential hb hQb.1.continuous.measurable
    have e1 : (fun x => lam * ‖x‖ ^ 2 / 2 - f x - (T x - f x) - γ x) = fun x : E d => lam * ‖x‖ ^ 2 / 2 - f x - ((T x - f x) + γ x) := funext fun x => by ring
    rwa [e1] at this
  refine ⟨p, _, hQp.add_const (U 0), HasPotential.add_const hpot _, near_add_const hQp.1 hU.1 ?_, p1, p4 (targetClass_two_of_top (hQp.mem hpot))⟩
  have hN2 := (near_sub_small (R := R) hQ.1 ((cT.sub cf).add cγ) fun x => (jh x).mono (min_le_left _ _)).trans hN
  exact hN2.mono le_rfl (by linarith) le_rfl

end SGF
