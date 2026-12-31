import CliffTag
import CliffExact
import ProofBody12

/-! Accumulate payment and sub-branch measurements in groups before checking cross-group uniqueness. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Cliff
open Shores Books 
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M N : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v f : ℕ}

open Heron (pay)

structure Pack (s : Seat) (m f : ℕ) (L : List Panel) : Prop where
  fit : DeepPins s 3 L
  prints : Lines s L
  ends : ∀ x ∈ L, Yield (cap s ∪ x.cells.toFinset) x.cells.toFinset m f

theorem Pack.nil (s : Seat) (m f : ℕ) : Pack s m f [] :=
  ⟨DeepPins.nil _ _,Lines.nil _,by simp⟩

theorem Pack.add (p : Tip E m f) (w : Pack s m f L) :
    Pack s m f (⟨turned s E,i,u,v⟩::L) := by
  refine ⟨DeepPins.add p.price w.fit,Lines.add p.hooks w.prints,?_⟩
  intro x r
  rcases List.mem_cons.mp r with rfl|r
  · exact pay p.gift s
  exact w.ends _ r

theorem Pack.append (l : Pack s m f L) (r : Pack s m f M) : Pack s m f (L++M) :=
  ⟨fun x i => (List.mem_append.mp i).elim (l.fit x) (r.fit x),l.prints.append r.prints,
    fun x i => (List.mem_append.mp i).elim (l.ends x) (r.ends x)⟩

structure Sheet (D : List Pt) (s : Seat) (Z : Stock) (m f : ℕ) (L : List Panel) : Prop where
  pack : Pack s m f L
  board : DeepBoard D s 3 27 L
  screen : Accepts D s Z L

theorem Sheet.make (g : Pack s m f L) (c : ∀ x ∈ L, ClearAt D s 27 x)
    (a : Accepts D s Z L) : Sheet D s Z m f L :=
  ⟨g,⟨fun _ i => (c _ i).sound,g.fit⟩,a⟩

theorem Sheet.pair (l : Sheet D s P m f L) (r : Sheet D s Q m f M) :
    Sheet D s (P++Q) m f (L++M) :=
  ⟨l.pack.append r.pack,l.board.append r.board,l.screen.merge r.screen⟩

structure Rack (D : List Pt) (s : Seat) (Z : Stock) (m f : ℕ) (L : List Panel)
    : Prop extends Sheet D s Z m f L where
  keys : Names L

theorem Sheet.rack (q : Sheet D s Z m f L) (p : (L.map Panel.ix).Nodup)
    (l : (L.map code).Nodup) : Rack D s Z m f L :=
  ⟨q,⟨p,l,fun _ i => (q.board.basic _ i).2.1⟩⟩

theorem Rack.arm (r : Rack D s Z m f L) (i : x ∈ L) : Trio.Arm D s x.cells.toFinset 27 :=
  ⟨r.pack.prints _ i,r.board.far i,(r.board.fit _ i).flat.linked,r.board.free i,r.board.len i⟩

structure Both (s : Seat) (L : List Panel) : Prop where
  base : Wren.Bundle s L
  tip : ∀ x ∈ L, Yield (cap s ∪ x.cells.toFinset) x.cells.toFinset 24 1

theorem Both.nil (s : Seat) : Both s [] := ⟨Wren.Bundle.nil _,by simp⟩

theorem Both.add (p : Twin E) (w : Both s L) : Both s (⟨turned s E,i,u,v⟩::L) := by
  refine ⟨Wren.Bundle.add p.basic w.base,?_⟩
  intro x r
  rcases List.mem_cons.mp r with rfl|r
  · exact pay p.tip s
  exact w.tip _ r

structure Side (D : List Pt) (s : Seat) (L : List Panel) : Prop where
  old : Wren.Side D s L
  tip : ∀ x ∈ L, Yield (cap s ∪ x.cells.toFinset) x.cells.toFinset 24 1

theorem Side.make (b : Both s L) (c : ∀ x ∈ L, ClearAt D s 35 x) : Side D s L :=
  ⟨Wren.Side.make b.base c,b.tip⟩

theorem Side.append (l : Side D s L) (r : Side D s M) : Side D s (L++M) :=
  ⟨l.old.append r.old,fun x i => (List.mem_append.mp i).elim (l.tip x) (r.tip x)⟩

structure Whole (D : List Pt) (s : Seat) (L : List Panel) : Prop where
  old : Wren.Rack D s L
  tip : ∀ x ∈ L, Yield (cap s ∪ x.cells.toFinset) x.cells.toFinset 24 1

theorem Side.all (l : Side D s L) (h : (L.map Panel.ix).Nodup) (q : (L.map line).Nodup)
    (c : List Mark) (u : review (screenRow D s L) addW c=true) : Whole D s L :=
  ⟨Wren.attach l.old h q c u,l.tip⟩

end Grow.Saddle.Gauge.Cliff
end Hex.Honey
