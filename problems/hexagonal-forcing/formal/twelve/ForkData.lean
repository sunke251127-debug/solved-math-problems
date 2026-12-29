import ForkCovers
import ForkSum0
import ForkSum1
import ForkSum3

/-! Coverage of the fork class and its exact number of full lattice isometry classes. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


open Saddle
namespace Fork12

def books : List Pack3 := [ForkSum0.book,ForkSum1.book,ForkSum3.book]

theorem checked : ∀ p ∈ books, Exact3 p := by
  intro p h
  simp only [books,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ForkSum0.verified
  · exact ForkSum1.verified
  exact ForkSum3.verified

theorem cover (A : Finset Pt) (v : Class12 .fork6 A) :
    Within (books.flatMap Pack3.stock) A := by
  have i : ForkSum0.book ∈ books := List.mem_cons_self ..
  have j : ForkSum1.book ∈ books := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have k : ForkSum3.book ∈ books :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact World.fork_coverage (ForkSum0.verified.extend i) (ForkSum1.verified.extend j)
    (ForkSum3.verified.extend k) v

theorem count : CountsClasses (Class12 .fork6) 32110 := by
  refine count3 checked ?_ cover rfl
  change [best3_0,best3_1,best3_3].Nodup
  decide +kernel

end Fork12

end Hex.Honey.Grow
