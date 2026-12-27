import Split9
import Split10
import Split12

/-! The same number of maxima and different spectra, on explicit
optima. No lower bound for the secondary extremum is assumed. -/
namespace Hex.Honey.Grow
open Finset

def SplitAt (k m a b : ℕ) :=
  ∃ A B, Optimal A k ∧ Optimal B k ∧
    (maxima A).card=m ∧ (maxima B).card=m ∧
    frequency A k=a ∧ frequency B k=b ∧ a ≠ b ∧ ¬ Congruent A B

theorem pair_examples {A B : List Pt} {k m a b : ℕ}
    (u : Example A k m a) (v : Example B k m b) (d : a ≠ b) : SplitAt k m a b := by
  refine ⟨_,_,u.1,v.1,u.2.1,v.2.1,u.2.2,v.2.2,d,fun h => d ?_⟩
  exact u.2.2.symm.trans ((h.frequencies _).symm.trans v.2.2)

theorem different_small :
    SplitAt 9 107520 2208 2280 ∧ SplitAt 10 215040 4480 4696 ∧
    SplitAt 12 22331392 38112 37888 :=
  ⟨pair_examples example9 split9_example (by decide),
    pair_examples example10 split10_example (by decide),
    pair_examples example12 split12_example (by decide)⟩

end Hex.Honey.Grow
