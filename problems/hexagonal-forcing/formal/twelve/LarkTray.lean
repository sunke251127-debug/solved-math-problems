import LarkGift
import LarkBatch

/-! Long panels at a fixed centre carry two side counts in addition to the active contact credit. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Heron
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M N : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}

theorem pay (h : Yield (basePair.toFinset ∪ E.toFinset) E.toFinset m n) (s : Seat) :
    Yield (cap s ∪ (turned s E).toFinset) (turned s E).toFinset m n := by
  have y := h.move s.pose.chart
  have d : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  rw [image_union,funext s.pose.action,← map_list,← map_list,d] at y
  exact y

structure Bonus (s : Seat) (L : List Panel) : Prop where
  fit : DeepPins s 5 L
  prints : Lines s L
  tip : ∀ x ∈ L, Yield (cap s ∪ x.cells.toFinset) x.cells.toFinset 33 1
  nine : ∀ x ∈ L, Yield (cap s ∪ x.cells.toFinset) x.cells.toFinset 2 9

theorem Bonus.nil (s : Seat) : Bonus s [] :=
  ⟨DeepPins.nil _ _,Lines.nil _,by simp,by simp⟩

theorem Bonus.add (p : Lark.Tall E) (w : Bonus s L) :
    Bonus s (⟨turned s E,i,u,v⟩::L) := by
  refine ⟨DeepPins.add p.cost w.fit,Lines.add p.prints w.prints,?_,?_⟩
  · intro x r
    rcases List.mem_cons.mp r with rfl|r
    · exact pay p.tip s
    exact w.tip _ r
  intro x r
  rcases List.mem_cons.mp r with rfl|r
  · exact pay p.nine s
  exact w.nine _ r

theorem Bonus.append (l : Bonus s L) (r : Bonus s M) : Bonus s (L++M) :=
  ⟨fun x i => (List.mem_append.mp i).elim (l.fit x) (r.fit x),l.prints.append r.prints,
    fun x i => (List.mem_append.mp i).elim (l.tip x) (r.tip x),
    fun x i => (List.mem_append.mp i).elim (l.nine x) (r.nine x)⟩

structure Sheet (D : List Pt) (s : Seat) (Z : Stock) (L : List Panel) : Prop where
  gift : Bonus s L
  board : DeepBoard D s 5 44 L
  screen : Accepts D s Z L

theorem Sheet.make (g : Bonus s L) (c : ∀ x ∈ L, ClearAt D s 44 x)
    (a : Accepts D s Z L) : Sheet D s Z L :=
  ⟨g,⟨fun _ i => (c _ i).sound,g.fit⟩,a⟩

theorem Sheet.pair (l : Sheet D s P L) (r : Sheet D s Q M) :
    Sheet D s (P++Q) (L++M) :=
  ⟨l.gift.append r.gift,l.board.append r.board,l.screen.pair r.screen⟩

structure Rack (D : List Pt) (s : Seat) (Z : Stock) (L : List Panel)
    : Prop extends Sheet D s Z L where
  keys : Keys L

theorem Sheet.rack (q : Sheet D s Z L) (p : (L.map Panel.ix).Nodup)
    (l : (L.map line).Nodup) : Rack D s Z L :=
  ⟨q,⟨p,l,fun _ i => (q.board.basic _ i).2.1⟩⟩

end Grow.Saddle.Gauge.Heron
end Hex.Honey
