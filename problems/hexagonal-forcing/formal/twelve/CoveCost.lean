import CoveBoard
import PierCost

/-! The four-cell witness removes the other possible row with a 51-cell side and eighteen private ends. -/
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

open Shores Books
variable {a f h i j p q : ℕ} {C : List Seat}

theorem primary_pair
    (c : Central D.toFinset (cap s) (cap t) (tint s.2) (tint t.2) a)
    (l : Cart D s Z f n i L) (r : Cart D t W h m j M)
    (z : Buds D D.toFinset (p+2) C) (l₀ : s ∈ C) (r₀ : t ∈ C)
    (w : D.toFinset.card+n+m=84) (g₀ : a+f+h=10) (w₀ : p+i+j=18)
    (tag : BiLines s L) (na : n=49) (ma : m=22)
    (v : Charted false L M d 0) (u : FixedOrder D s t) (j₀ : n≠m) :
    Listed (OfTree 1) n m D Z W
      ⟨(s,t),layouts false D L M,tally d 0 identity⟩ := by
  refine Straight.listed ⟨l.keys,r.keys,u,?_⟩ l.screen r.screen v
  intro x ix y iy bxy
  suffices OfTree 1 (D++x.cells++y.cells).toFinset ∧
      Seal (2+n) (2+m) (D++x.cells++y.cells).toFinset D s t x.cells.toFinset y.cells.toFinset from
    ⟨this.1,this.2,l.board.len ix,r.board.len iy,j₀⟩
  have ab := apart_of_clear (l.board.basic _ ix).1 (r.board.basic _ iy).1 bxy
  have fx := l.board.far ix
  have fy := r.board.far iy
  have count := aggregate (z.two l₀ r₀) (l.ends _ ix) (r.ends _ iy) c.lsub c.rsub fx fy ab
    (by decide)
  rw [w₀] at count
  have ok := c.fork (l.board.fit _ ix) (r.board.fit _ iy)
    fx fy ab (by omega) (by rw [l.board.len ix,r.board.len iy,w,g₀,formula];decide)
  rw [g₀] at ok
  have ls := (z.2.2.1 _ l₀).1
  have rs := (z.2.2.1 _ r₀).1
  have left := ls.slot.ray c.lsub c.separate (l.prints x ix) fx fy ab
    (l.board.fit _ ix).flat.linked
  have right := rs.slot.ray c.rsub c.separate.symm (r.prints y iy) fy fx ab.symm
    (r.board.fit _ iy).flat.linked
  rw [union_right_comm] at right
  rw [List.toFinset_append,List.toFinset_append]
  have back := ls.slot.at_pin c.lsub c.separate (l.prints x ix) fx fy ab
    (l.board.fit _ ix).flat.linked
  have lsize : (cap s ∪ x.cells.toFinset).card=2+n := by
    rw [cap,card_union_of_disjoint (l.board.fit _ ix).clear,l.board.len ix]
    exact congrArg (· + n) ls.2.2.2.2
  have rsize : (cap t ∪ y.cells.toFinset).card=2+m := by
    rw [cap,card_union_of_disjoint (r.board.fit _ iy).clear,r.board.len iy]
    exact congrArg (· + m) rs.2.2.2.2
  obtain ⟨good,bound⟩ := primary ok count back (tag _ ix) (by rw [lsize,na])
  refine ⟨good,make_pair left right c.one.non c.two.non c.separate.disj
    (l.board.free ix) (r.board.free iy) lsize rsize ?_⟩
  rw [na,ma]
  exact bound

end Grow.Saddle.Gauge

end Hex.Honey
