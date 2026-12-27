import ClipPaint
import Rings6
import Growth4

/-! A complete four-cell-core check. The cardinality of the decorated
neighbourhood alone would not suffice to deduce the colour split. -/
namespace Hex.Honey
open Finset
namespace Grow
def divided (B : List Pt) (L : List Seat) :=
  decide ((Seat.part L).card=3) || !Seat.evenTest (Seat.model B L)

def sixTest (B : List Pt) (L : List Seat) :=
  divided B (Lanes.lane 0 0 L) && divided B (Lanes.lane 0 1 L) && divided B (Lanes.lane 1 0 L)

set_option maxHeartbeats 6000000 in
theorem four_tests :
    sixTest [(0,0),(0,1),(0,2),(0,3)] rim6_0=true ∧
    sixTest [(0,0),(0,1),(0,2),(1,-1)] rim6_1=true ∧
    sixTest [(0,0),(0,1),(1,-2),(1,-1)] rim6_2=true ∧
    sixTest [(0,0),(1,-2),(1,-1),(2,-1)] rim6_3=true := by
  decide +kernel
end Grow
namespace World
open Grow
open scoped Classical
variable (D : World) {i : D.Area} {c : Bool}

theorem split_by_rim (s : D.Separated) (F : Chart c) (h : (D.sector i).Compact)
    (d : (D.figures i).D=0) (n : (D.figures i).q=6)
    {B : List Pt} (e : D.bare i=B.toFinset.image F.f) {L : List Seat} {x y}
    (r : Seat.check 6 B L x y=true) (m : sixTest B L=true) : (D.ports c i).card=3 := by
  have v (U) (p : (D.sector i).Assembly F U) (b : divided B U=true) :
      (D.ports c i).card=3 := by
    rw [D.port_model F s p]
    simpa [divided,D.even_model F h e p] using b
  simp only [sixTest,Bool.and_eq_true] at m
  rcases ((D.sector i).arranged F h d e n r).2 with g|g|g
  · exact v _ g m.1.1
  · exact v _ g m.1.2
  · exact v _ g m.2

theorem six_split (s : D.Separated) (h : (D.sector i).Compact)
    (n : (D.figures i).q=6) (d : (D.figures i).D=0) (b : Bool) :
    (D.ports b i).card=3 := by
  have v : (D.sector i).core.card=4 := by
    have t := ((D.sector i).neutral h d).2.2
    change (D.sector i).qnum=6 at n
    omega
  obtain ⟨B,a,c,F,e⟩ := Grow.sector (D.sector i) level4 h d v
  have w : (D.ports c i).card=3 := by
    simp only [pool4,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl
    · exact D.split_by_rim s F h d n e checked6_0 four_tests.1
    · exact D.split_by_rim s F h d n e checked6_1 four_tests.2.1
    · exact D.split_by_rim s F h d n e checked6_2 four_tests.2.2.1
    · exact D.split_by_rim s F h d n e checked6_3 four_tests.2.2.2
  have := D.ports_count s i c
  have : b=c ∨ b=(!c) := by cases b <;> cases c <;> decide
  rcases this with rfl|rfl <;> omega
end World
end Hex.Honey
