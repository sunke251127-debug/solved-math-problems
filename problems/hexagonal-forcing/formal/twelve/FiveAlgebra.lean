import FiveScale

/-! The complete histogram predicted by the five-arm decomposition, including private ports. Swapping the lengths exchanges the groups but preserves every single multiplicity. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

def binary (h x : ℕ) : Multiset ℕ := {x,h-x}

def branch (h : ℕ) : ℕ → Multiset ℕ
  | 0 => 0
  | n+1 => branch h n+binary h (22+35*n)+(if n=0 then 0 else binary h (35*n))

def frame (h x y z : ℕ) :=
  face h x y + face h (x+y) z + binary h (35*(x+z))

def measurements (h x y z : ℕ) :=
  Multiset.replicate (6*total x y z+6) 0 + frame h x y z +
  branch h x + branch h y + branch h (x+y) + branch h z + branch h (x+z)

theorem frame_swap (h x y z : ℕ) : frame h x y z=frame h x z y := by
  have pair (a b : ℕ) : ({a,b} : Multiset ℕ)={a}+{b} := rfl
  have three (a b c : ℕ) : ({a,b,c} : Multiset ℕ)={a}+({b}+{c}) := rfl
  simp only [frame,face,binary,show x+z+y=x+y+z by omega,three,pair]
  ac_rfl

theorem table_swap (h x y z : ℕ) : measurements h x y z=measurements h x z y := by
  unfold measurements
  rw [flip_total (x:=x) (z:=z) (y:=y),frame_swap h x z y]
  ac_rfl

theorem branch_size (h n : ℕ) : (branch h n).card=4*n-2 := by
  induction n with
  | zero => simp [branch]
  | succ n ih =>
    by_cases e : n=0
    · subst n;simp [branch,binary]
    simp only [branch,Multiset.card_add,if_neg e,binary,Multiset.card_cons,Multiset.card_singleton]
    omega

theorem observations (g : Valid x y z) :
    (measurements h x y z).card=10*total x y z+4 := by
  simp only [measurements,Multiset.card_add,Multiset.card_replicate,branch_size,
    frame,face,binary,Multiset.card_cons,Multiset.card_singleton]
  unfold Valid at g
  unfold total
  omega

end Shores.Five
end Hex.Honey
