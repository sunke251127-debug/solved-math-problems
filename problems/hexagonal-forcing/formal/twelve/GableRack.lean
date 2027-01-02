import GablePages
import WrenTip

/-! Combine each pinned arm with a small marked subcomponent or a list of private ends. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Gable
open Shores Books Rooms Pendants
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m k : ℕ} {Z W : Stock}

variable {j a : ℕ}

structure Proof (E : List Pt) (k m n : ℕ) : Prop where
  lock : LockedArm basePair.toFinset E.toFinset true k
  mark : Yield (basePair.toFinset ∪ E.toFinset) E.toFinset m n

theorem private_ends {C : List Seat} (v : LockedArm basePair.toFinset E.toFinset true k)
    (a : Buds (basePair++E) E.toFinset n C) : Proof E k 2 n := by
  refine ⟨v,?_⟩
  simpa only [List.toFinset_append] using a.all

theorem internal {w : Piece} (v : LockedArm basePair.toFinset E.toFinset true k)
    (a : Cliff.Spot m E D p w g) : Proof E k m 1 := ⟨v,Cliff.one a⟩

structure Pins (s : Seat) (k m n : ℕ) (L : List Panel) : Prop where
  locked : PivotPins s k L
  keep : ∀ x ∈ L, Yield (cap s ∪ x.cells.toFinset) x.cells.toFinset m n

theorem Pins.nil (s : Seat) (k m n : ℕ) : Pins s k m n [] :=
  ⟨PivotPins.nil _ _,by simp⟩

theorem Pins.add (u : Proof E k m n) (w : Pins s k m n L) :
    Pins s k m n (⟨turned s E,a,d,e⟩::L) := by
  refine ⟨PivotPins.add u.lock w.locked,?_⟩
  intro x h
  rcases List.mem_cons.mp h with rfl|v
  · exact Heron.pay u.mark s
  exact w.keep _ v

def EndsAt (s : Seat) (x : Panel) :=
  s.1 ∈ x.cells.toFinset ∧ (∀ i ∈ cap s, Adj s.1 i) ∧
    (∀ i ∈ cap s, ∀ j ∈ x.cells.toFinset, Adj i j → j=s.1)

instance : Decidable (EndsAt s x) := by
  unfold EndsAt
  infer_instance

structure PageSide (D : List Pt) (s : Seat) (k j m n : ℕ) (L : List Panel) : Prop where
  board : PivotBoard D s k j L
  seated : ∀ x ∈ L, Shores.Gable.Neck (cap s) x.cells.toFinset s.1
  keep : ∀ x ∈ L, Yield (cap s ∪ x.cells.toFinset) x.cells.toFinset m n

theorem PageSide.make (u : Pins s k m n L) (a : ∀ x ∈ L, ClearAt D s j x)
    (v : ∀ x ∈ L, EndsAt s x) : PageSide D s k j m n L := by
  refine ⟨⟨fun _ i => (a _ i).sound,u.locked⟩,?_,u.keep⟩
  intro x i
  exact ⟨(v x i).1,(v x i).2.1,(v x i).2.2⟩

theorem PageSide.join (l : PageSide D s k j m n L) (r : PageSide D s k j m n M) :
    PageSide D s k j m n (L++M) :=
  ⟨l.board.append r.board,fun x i => (List.mem_append.mp i).elim (l.seated x) (r.seated x),
   fun x i => (List.mem_append.mp i).elim (l.keep x) (r.keep x)⟩

structure Rack (D : List Pt) (s : Seat) (Z : Stock) (k j m n : ℕ) (L : List Panel)
    : Prop extends PageSide D s k j m n L where
  keys : Cliff.Names L
  screen : Accepts D s Z L

theorem PageSide.attach (a : PageSide D s k j m n L)
    (h : (L.map Panel.ix).Nodup) (q : (L.map Cliff.code).Nodup)
    (c : List Mark) (u : review (screenRow D s L) Z c=true) :
    Rack D s Z k j m n L :=
  ⟨a,⟨h,q,fun _ i => (a.board.basic _ i).2.1⟩,accepts_of c u⟩

end Grow.Saddle.Gauge.Gable
end Hex.Honey
