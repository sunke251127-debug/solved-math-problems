import MeteredTail
import BandCosts

/-! Orders 10 to 14 modulo 8 use two bare arms. The short seed of order 2 here has fourteen cells. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k n : ℕ}
variable {v p q : Pt}
open RangeProof
variable {l z y : ℤ}

def ThinIndex (k : ℕ) (l z y : ℤ) :=
  (k=2 ∧ l= -1 ∧ z=3 ∧ y=2) ∨ (3≤k ∧ k≤6 ∧ l= -2 ∧ z=3*(k:ℤ)-6 ∧ y=z)

theorem thin_tests (q : ThinIndex k l z y) (m : 1≤n) :
    Tests l z 5 (5+11*n) (y-2) (y+1+2*n) (3+y+2) (3+y+1+13*n) := by
  unfold ThinIndex at q
  unfold Tests Distinct
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · exact ⟨by omega,by omega,by omega⟩
  · omega
  omega

structure Thin (A : Finset Pt) (k : ℕ) (l z y : ℤ) : Prop where
  pairs : Pairs false A (socket 3 y) k ((35*k-14)/4) l z
  index : ThinIndex k l z y
  line : ∀ p ∈ A \ socket 3 y, p.1+p.2≤3+y

theorem Thin.extend (v : Thin A k l z y) (m : 1≤n) : Twin (k+8*n) := by
  have q := v.index
  have h := thin_tests q m
  unfold ThinIndex at q
  obtain ⟨X,b,w⟩ := measured_tail m (by decide : (1:ℤ)≤3) (by omega : z+4≤3+2*y)
  have r := v.pairs.yield_both (n:=4*n) b.cost b.size (b.safe v.line) w h (by omega)
    (by rw [(main_result.2.2 _ (by omega)).1];omega)
  rwa [show k+2*(4*n)=k+8*n by omega] at r

end Hex.Honey.FourArms
