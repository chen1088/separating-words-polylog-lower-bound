import SWP.S06FactorActions.Schedules.Series

/-! # The product of the minimum degrees of composition factors (A.9)

A simple leaf has weight the least degree of a nontrivial action.
At every exact sequence both children contribute to the product,
even when isomorphic. No distinctness assumption is made.
-/
namespace SWP.Series
open SWP.PositiveWalk SWP.Counting SWP.Subnormal
open SWP.CosetWords (Whole)
variable {n m l d k : Nat} {G : FinGroup n} {T : FinGroup m} {V : FinGroup l}

def Minimum (G : FinGroup n) (m : Nat) :=
  Section.Degree G m ∧ ∀ d, Section.Degree G d → m ≤ d

inductive Factors : {n : Nat} → FinGroup n → Nat → Nat → Prop
  | unit {n : Nat} {G : FinGroup n} (all : ∀ x, x = G.one) : Factors G 0 1
  | simple {n m : Nat} {G : FinGroup n} (hs : Powers.Simple G)
      (live : ∃ x, x ≠ G.one) (μ : Minimum G m) : Factors G 1 m
  | step {n m l i j s t : Nat} {G : FinGroup n} {T : FinGroup m} {V : FinGroup l}
      {f a d : _} (seq : Exact G T V f a d) (up : Factors T i s) (low : Factors V j t) :
      Factors G (i+j) (s*t)

/-- A.9 for every composition series, with factors repeated according
to multiplicity. -/
def ProductInput := ∀ {n r : Nat} {G : FinGroup n} (A : Support.Action G r),
  2 ≤ r → Faithful A Whole → Blocks.Transitive A → Split.Primitive A →
  ∀ k, Length G k → ∃ d, Factors G k d ∧ d < r^5

end SWP.Series

namespace SWP.External

/-- **A.9, ext:primitive-product.** If a primitive permutation group has
composition factors `T_i`, with multiplicity, then the product of their least
nontrivial permutation degrees is strictly below the fifth power of the
ambient degree.  Here `Factors` retains that product and multiplicity.

Cited external: Sean Eberhard, Elena Maini, Luca Sabatini and Gareth Tracey,
*Diameter bounds for arbitrary finite groups and applications*, Theorem 1.8,
arXiv:2604.15303, https://arxiv.org/abs/2604.15303 . -/
axiom generalized_palfy_wolf : SWP.Series.ProductInput

end SWP.External
