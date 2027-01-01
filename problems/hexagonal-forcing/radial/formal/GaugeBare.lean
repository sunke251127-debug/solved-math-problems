import GroveEnd
import BoughDecode

/-! The only variable part of a table with fixed excess consists of the proper rooted subtrees. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
variable {R S U V : Multiset ℕ} {K : Rows} {a b c d e m : ℕ}

def Fours (h : ℕ) (R : Multiset ℕ) :=
  R.map times + R.map unitWidth + R.map (high h) + R.map (gapWidth h)

theorem fours_sum (h : ℕ) (R S : Multiset ℕ) :
    Fours h (R+S)=Fours h R+Fours h S := by
  simp only [Fours,Multiset.map_add]
  ac_rfl

theorem fours_at (h i : ℕ) (R : Multiset ℕ) :
    Fours h (i ::ₘ R)=binary h (unitWidth i) + binary h (times i) + Fours h R := by
  have more (a : ℕ) (M : Multiset ℕ) : insert a M={a}+M := rfl
  simp only [Fours,Multiset.map_cons]
  simp only [cons_plus,binary,more,high,gapWidth]
  ac_rfl

theorem outline_equal (h : ℕ) (R : Multiset ℕ) :
    outline h R=Multiset.replicate (6*R.card) 0+Fours h R := by
  induction R using Multiset.induction_on with
  | empty => simp [outline,Fours]
  | @cons i R ih =>
    rw [outline_cons,ih,fours_at,Multiset.card_cons,Nat.mul_succ,Multiset.replicate_add]
    unfold rings unitWidth times
    ac_rfl

theorem complete_split (n x y z : ℕ) (U : Multiset ℕ) :
    complete n x y z U=Multiset.replicate (6*n+6) 0+{times (x+y+z)}+Fours (cells n) U := by
  have e : times 0=0 := rfl
  simp only [complete,columns,Fours,Multiset.map_add,Multiset.map_replicate,
    Multiset.map_singleton,e,add_assoc]

theorem Reading.remaining (p : Reading n x y z T U K) :
    (children K).card+5=n ∧ (∀ j ∈ children K, 1≤j ∧ j<x+z) := by
  constructor
  · have a := p.vertices
    rw [p.inventory,Multiset.card_add,show (roots x y z).card=5 from rfl] at a
    omega
  intro j m
  obtain ⟨g,i,v,s⟩ := below_parent m
  rw [p.same] at v
  have := p.bound v
  omega

end Forests
end Hex.Honey
