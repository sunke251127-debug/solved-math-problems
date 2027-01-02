import LarkTray
import TrioShort

/-! Decorate the previously priced W arms with their seven certified private ends. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Wren
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M N : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}

variable {C : List Seat}

structure Stem (D : List Pt) : Prop where
  cost : BranchCredit basePair.toFinset D.toFinset true 4
  hooks : Hooks 0 basePair.toFinset D.toFinset
  ends : Yield (basePair.toFinset ∪ D.toFinset) D.toFinset 2 7

theorem stem (g : BranchCredit basePair.toFinset D.toFinset true 4)
    (p : Hooks 0 basePair.toFinset D.toFinset)
    (v : Buds (basePair++D) D.toFinset 7 C) : Stem D := by
  refine ⟨g,p,?_⟩
  simpa only [List.toFinset_append] using v.all

structure Bundle (s : Seat) (L : List Panel) : Prop where
  fee : DeepPins s 4 L
  prints : Lines s L
  ends : ∀ x ∈ L, Yield (cap s ∪ x.cells.toFinset) x.cells.toFinset 2 7

theorem Bundle.nil (s : Seat) : Bundle s [] :=
  ⟨DeepPins.nil _ _,Lines.nil _,by simp⟩

theorem Bundle.add (h : Stem E) (r : Bundle s L) :
    Bundle s (⟨turned s E,i,u,v⟩::L) := by
  refine ⟨DeepPins.add h.cost r.fee,Lines.add h.hooks r.prints,?_⟩
  intro x j
  rcases List.mem_cons.mp j with rfl|m
  · exact Heron.pay h.ends s
  exact r.ends _ m

structure Side (D : List Pt) (s : Seat) (L : List Panel) : Prop where
  bundle : Bundle s L
  board : DeepBoard D s 4 35 L

theorem Side.make (w : Bundle s L) (c : ∀ x ∈ L, ClearAt D s 35 x) : Side D s L :=
  ⟨w,⟨fun _ i => (c _ i).sound,w.fee⟩⟩

theorem Side.append (l : Side D s L) (r : Side D s M) : Side D s (L++M) :=
  ⟨⟨fun x i => (List.mem_append.mp i).elim (l.bundle.fee x) (r.bundle.fee x),
    l.bundle.prints.append r.bundle.prints,
    fun x i => (List.mem_append.mp i).elim (l.bundle.ends x) (r.bundle.ends x)⟩,
    l.board.append r.board⟩

structure Rack (D : List Pt) (s : Seat) (L : List Panel) : Prop extends Side D s L where
  keys : Keys L
  screen : Accepts D s addW L

theorem attach (l : Side D s L) (h : (L.map Panel.ix).Nodup) (q : (L.map line).Nodup)
    (c : List Mark) (u : review (screenRow D s L) addW c=true) : Rack D s L :=
  ⟨l,⟨h,q,fun _ i => (l.board.basic _ i).2.1⟩,accepts_of c u⟩

theorem Rack.arm (r : Rack D s L) (i : x ∈ L) : Trio.Arm D s x.cells.toFinset 35 :=
  ⟨r.bundle.prints _ i,r.board.far i,(r.board.fit _ i).flat.linked,r.board.free i,r.board.len i⟩

end Grow.Saddle.Gauge.Wren
end Hex.Honey
