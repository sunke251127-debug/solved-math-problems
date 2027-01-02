import ShoreJoint
import ShorePages
import Rates12
import BookTwins
import BookMenu

/-! Counts by intrinsic tree, by all four lattice stabilizers and by orientation-preserving congruence. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Books Census16 PointGroup
variable {c : Tally} {a : ℕ}

theorem stable_tree : Stable (OfTree a) := by
  intro A B e h
  obtain ⟨x,g,_⟩ := Books.partition.mp (e.convey h.1)
  have v : x=sheet a := unique_frame g h e.symm
  rw [v] at g
  exact g

def Frequencies (a : ℕ) (c : Tally) : Prop :=
  CountsClasses (OfTree a) c.n ∧
  CountsClasses (fun A => Describes A (sheet a,plain)) (c.n-(c.half+c.keep+c.swap)) ∧
  CountsClasses (fun A => Describes A (sheet a,rotation)) c.half ∧
  CountsClasses (fun A => Describes A (sheet a,still)) c.keep ∧
  CountsClasses (fun A => Describes A (sheet a,reflection)) c.swap ∧
  DirectCount (OfTree a) (c.keep+c.swap+2*(c.n-(c.keep+c.swap)))

namespace Result
variable (doc : Result (OfTree a) Z c)
include doc

theorem number : CountsClasses (OfTree a) c.n :=
  doc.roster.number stable_tree doc.census.length

theorem test (f : Test) : CountsClasses (fun A => OfTree a A ∧ f.holds A) (f.amount c) :=
  doc.roster.select stable_tree f.stable (f:=chosen f) (fun _ _ => decide_eq_true_iff)
    (doc.census.count f)

theorem withoutTest (f : Test) : CountsClasses (fun A => OfTree a A ∧ ¬f.holds A) (c.n-f.amount c) := by
  apply doc.roster.select stable_tree (fun e x y => x (f.stable e.symm y))
    (f:=fun E => !chosen f E)
  · intro E _
    simp [chosen]
  have t := (List.filter_append_perm (chosen f) Z).length_eq
  rw [List.length_append,doc.census.count,doc.census.length] at t
  omega

theorem count : Frequencies a c := by
  refine ⟨doc.number,(doc.withoutTest .nontrivial).rewrite ?_,(doc.test .half).rewrite ?_,
    (doc.test .keep).rewrite ?_,(doc.test .swap).rewrite ?_,?_⟩
  · intro A
    exact and_congr_right fun h =>
      (not_congr Test.moved_iff).trans (not_or.trans (plain_label h.1).symm)
  · intro A
    exact and_congr_right fun h => Test.half_iff.trans (turn_label h.1).symm
  · intro A
    exact and_congr_right fun h => Test.keep_iff.trans (mirror_label (b:=false) h.1).symm
  · intro A
    exact and_congr_right fun h => Test.swap_iff.trans (mirror_label (b:=true) h.1).symm
  exact count_hands (doc.test .mirror) (doc.withoutTest .mirror) stable_tree

end Result

end Grow.Saddle.Gauge

end Hex.Honey
