module
public import SinkhornGradientFlow.Independent.SimplexGram
public import SinkhornGradientFlow.Independent.CubatureData3
public import SinkhornGradientFlow.Independent.CubatureData4

/-! # Lemma 5.6 (`lem:three`, manuscript line 6715): cubature in dimensions three and four -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
namespace SGF
open Trig

theorem cubature_three_four :
    LatticeCubature 3 (3 / 4) (11 / 12 * (3 / 4)) False ∧ LatticeCubature 4 (4 / 5) (7 / 8 * (4 / 5)) False := by
  constructor
  · have hcheck : ∀ ε ∈ allNodes 3, checkNode 3 cert3 ε = true := by decide +kernel
    have hnorm : ∀ R ∈ cert3.rows,
        ((3 : ℕ) + 1) * ∑ i : Fin 3, R.at i ^ 2 - (∑ i : Fin 3, R.at i) ^ 2 ≤ (11 : ℤ) := by
      decide +kernel
    refine latticeCubature_of_cert 3 cert3 (by decide) (by decide) (by decide) hcheck
      (simplexGram_posDef 3) _ _ (fun R hR => ?_) fun z hz => ?_
    · exact simplexGram_norm_le 3 (fun i => R.at i) 11 _ (hnorm R hR) (by norm_num)
    · exact le_trans (by norm_num) (simplexGram_gap 3 z hz)
  · have hcheck : ∀ ε ∈ allNodes 4, checkNode 4 cert4 ε = true := by decide +kernel
    have hnorm : ∀ R ∈ cert4.rows,
        ((4 : ℕ) + 1) * ∑ i : Fin 4, R.at i ^ 2 - (∑ i : Fin 4, R.at i) ^ 2 ≤ (14 : ℤ) := by
      decide +kernel
    refine latticeCubature_of_cert 4 cert4 (by decide) (by decide) (by decide) hcheck
      (simplexGram_posDef 4) _ _ (fun R hR => ?_) fun z hz => ?_
    · exact simplexGram_norm_le 4 (fun i => R.at i) 14 _ (hnorm R hR) (by norm_num)
    · exact le_trans (by norm_num) (simplexGram_gap 4 z hz)

end SGF
