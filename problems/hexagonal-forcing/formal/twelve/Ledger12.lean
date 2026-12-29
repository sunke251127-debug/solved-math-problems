import ChartedCover
import SeatPairs

/-! Gather classified pairs belonging to one central tile without expanding the full list of completed shapes in the kernel. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}


structure Part where
  seats : Seat × Seat
  stock : Stock
  score : Tally

structure Verified (D : List Pt) (P : Part) : Prop where
  marks : ∀ E ∈ P.stock, MarkedAt E.toFinset D P.seats.1 P.seats.2
  distinct : P.stock.Pairwise Distinct
  covers : JoinsAt P.stock D P.seats.1 P.seats.2 addW addW
  stats : Measured P.stock P.score

theorem certify_board (a : Center D s t) (l : Shelf D s L) (d : Shelf D t M)
    (m : Charted b L M n k) (q : MotionRule D s t L M b g) :
    Verified D ⟨(s,t),layouts b D L M,tally n k g⟩ := by
  have h : Sheet D s t L M b := ⟨a,l,d,g,q⟩
  exact ⟨fun _ i => a.marks l d i,h.separated,m.join h,m.measure q a l d⟩

def blank : Tally := ⟨0,0,0,0⟩
def total (l : List Tally) := l.foldr Tally.plus blank

theorem empty_stats : Measured [] blank :=
  ⟨rfl,fun f => by cases f <;> rfl⟩

theorem total_stats {α : Type} (V : α → Stock) (C : α → Tally) (L : List α)
    (u : ∀ p ∈ L, Measured (V p) (C p)) :
    Measured (L.flatMap V) (total (L.map C)) := by
  induction L with
  | nil => exact empty_stats
  | cons x L ih =>
    exact (u x (List.mem_cons_self ..)).add (ih fun y i => u y (List.mem_cons_of_mem _ i))

def Split (G : List Pose) (p q : Seat × Seat) :=
  ∀ g ∈ G, ¬Pairs g p.1 p.2 q.1 q.2

variable {H : List Part} {G : List Pose} {C : List Seat}

theorem separated_parts (v : ∀ p ∈ H, Verified D p) (m : AllTurns D G)
    (r : (H.map Part.seats).Pairwise (Split G)) : (H.flatMap Part.stock).Pairwise Distinct := by
  refine List.pairwise_flatMap.mpr ⟨fun p i => (v p i).distinct,?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp r)
  intro p q i j f E e J h z
  obtain ⟨g,b⟩ := Congruent.pose_iff.mp z
  obtain ⟨s,t⟩ := ((v p i).marks E e).rigid ((v q j).marks J h) b
  exact f _ (m _ s) t

theorem pair_cover (v : ∀ p ∈ H, Verified D p)
    (e : SeatPairs D C (H.map Part.seats) G) :
    TwoSeats D C addW (H.flatMap Part.stock) := by
  apply e.use
  intro x i
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp i
  exact (v p h).covers.mono fun _ m => List.mem_flatMap.mpr ⟨_,h,m⟩

end Saddle
end Grow
end Hex.Honey
