module
public import SinkhornGradientFlow.Independent.NineCheck

/-! # Hessian identities of Lemma 5.8 at two sign classes (the others follow by reversal) -/

@[expose] public section
namespace SGF.Nine

lemma hess0_10 : ∀ i ∈ List.range 9, checkHess0 [0, 1, 0] i = true := by decide +kernel
lemma hess1_10 : ∀ i ∈ List.range 9, checkHess1 [0, 1, 0] i = true := by decide +kernel

lemma hess0_11 : ∀ i ∈ List.range 9, checkHess0 [0, 1, 1] i = true := by decide +kernel
lemma hess1_11 : ∀ i ∈ List.range 9, checkHess1 [0, 1, 1] i = true := by decide +kernel

end SGF.Nine
