module
public import SinkhornGradientFlow.Flow.IsometryFlow
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import Mathlib.Analysis.Matrix.Spectrum

/-! # Reduction of a Gaussian target to a centered one with diagonal covariance

An affine isometry carries `N(b,S)` to `N(0, diag β)`, where `β` lists the eigenvalues of `S` (used throughout
Section 4.2 of the manuscript, line 3905). -/

public section
open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ} {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} {γ : PTwo (E d)}

/-- **diagonalization of a Gaussian target** by an affine isometry -/
theorem exists_mapIso_gaussian_eq_diagonal (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S) :
    ∃ (T : E d ≃ᵃⁱ[ℝ] E d) (β : Fin d → ℝ), (∀ i, 0 < β i) ∧ range β = spectrum ℝ S ∧
      (PTwo.mapIso T γ).meas = multivariateGaussian 0 (Matrix.diagonal β) := by
  have hA := hS.isHermitian
  set L := hA.eigenvectorBasis.repr with hL
  set T : E d ≃ᵃⁱ[ℝ] E d := L.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ (E d) (-(L b))) with hT
  have hTx (x : E d) : T x = L x + -(L b) := by
    simp [hT, add_comm]
  set U : Matrix (Fin d) (Fin d) ℝ := star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) with hU
  have hLx (x : E d) : L x = U.toEuclideanLin x := by
    ext i
    rw [hL, hA.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hcov : U * S * U.transpose = Matrix.diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    have h1 : U.transpose = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) := by
      rw [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    rw [h1, hU]
    exact h
  refine ⟨T, hA.eigenvalues, hS.eigenvalues_pos, hA.spectrum_real_eq_range_eigenvalues.symm, ?_⟩
  rw [PTwo.mapIso_meas, hγ]
  have e : (T : E d → E d) = fun x => U.toEuclideanLin x + -(L b) := funext fun x => by rw [hTx, hLx]
  rw [e, map_affine_multivariateGaussian b hS.posSemidef, hcov, ← hLx, add_neg_cancel]

end SGF
