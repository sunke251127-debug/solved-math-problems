import FixedToe
import BandCosts

/-! The first three paired residues come from the 13-, 22- and 31-cell seeds. The 40-cell seed is also convenient for asymmetric examples. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k n : ℕ}
variable {v p q : Pt}
open RangeProof
variable {z : ℤ}

def Zone (k : ℕ) (z : ℤ) := 2≤k ∧ k≤5 ∧ z=3*(k:ℤ)-6

structure Deep (A X : Finset Pt) (k : ℕ) (z : ℤ) : Prop where
  pairs : Pairs true A (socket 3 z) (k-1) (H k) (-2) z
  index : Zone k z
  line : ∀ p ∈ A \ socket 3 z, p.1+p.2≤3+z
  first : Toe X z
  away : Apart (A \ socket 3 z) X

theorem Zone.cost (m : Zone k z) (n : ℕ) :
    H k + 2*22+35*n=H (k+5+4*n) := by
  unfold Zone at m
  rw [(main_result.2.2 (k+5+4*n) (by omega)).1]
  by_cases t : k=2
  · rw [t,main_result.2.1]
    omega
  rw [(main_result.2.2 _ (by omega)).1]
  rcases show k=3 ∨ k=4 ∨ k=5 by omega with rfl|rfl|rfl <;> omega

theorem deep_tests (q : Zone k z) (h : k≤4) (n : ℕ) :
    Tests (-2) z 5 (12+11*n) (z-3) (z+1+2*n) (z+4) (z+11+13*n) := by
  unfold Zone at q
  unfold Tests Distinct
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · exact ⟨by omega,by omega,by omega⟩
  · omega
  omega

theorem Deep.extend (v : Deep A X k z) (h : k≤4) (n : ℕ) : Twin (k+5+8*n) := by
  have q := v.index
  have tested := deep_tests q h n
  have span := q.cost (2*n)
  unfold Zone at q
  obtain ⟨Y,p,l,a,w⟩ := v.first.grow v.away (by omega) v.line n
  have e : k-1+2*(3+4*n)=k+5+8*n := by omega
  have s := v.pairs.yield_both (n:=3+4*n) p l a w tested (by omega)
    (by rw [e,show k+5+8*n=k+5+4*(2*n) by omega];omega)
  rwa [e] at s

end Hex.Honey.FourArms
