import TrioLink
import ShoreSix
import PierCost
import NinthHalf

/-! A 33-cell side and a 37-cell side identify row 7. Those sides are unique and their lengths distinguish the two interfaces. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 12000000

namespace Grow.Saddle.Gauge.Reed
open Shores Books Books.Sections
variable {A S T X Y : Finset Pt} {D : List Pt} {s t : Seat}
  {L M : List Panel} {n : ℕ}

theorem six_seven_thirty (v : Capsule) (e : v ∈ album) :
    v.2.2.count 33+v.2.2.count 37≤2 ∧
    (0<v.2.2.count 33 ∧ 0<v.2.2.count 37 ↔ v.1=sheet 7) ∧
    (v.2.2.count 33+v.2.2.count 37=2 ↔ v.1=sheet 6 ∨ v.1=sheet 7 ∨ v.1=sheet 30) := by
  revert v
  decide +kernel

theorem paired_read (a : Optimal A 10) :
    (read A 33).card+(read A 37).card≤2 ∧
    (0<(read A 33).card ∧ 0<(read A 37).card ↔ OfTree 7 A) ∧
    ((read A 33).card+(read A 37).card=2 ↔ OfTree 6 A ∨ OfTree 7 A ∨ OfTree 30 A) := by
  obtain ⟨M,b⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,b⟩
  obtain ⟨u,w,g⟩ := exhibit_entry (D:=D) a
  have f (m) : (read A m).card=u.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) a m).trans (entry_tally w g m)
  have q (j) : u.1=sheet j ↔ Exhibits A (sheet j) :=
    ⟨fun y => y ▸ (show Exhibits A u.1 from g),fun l => unique_frame g l (Congruent.refl _)⟩
  rw [f,f]
  obtain ⟨c,r,d⟩ := six_seven_thirty u w
  exact ⟨c,r.trans (q 7),d.trans (or_congr (q 6) (or_congr (q 7) (q 30)))⟩

theorem from_two (a : Optimal (A ∪ X ∪ Y) 10) (s : Ray (A ∪ X ∪ Y) S X)
    (t : Ray (A ∪ X ∪ Y) T Y) (u : S.Nonempty) (v : T.Nonempty) (j : Disjoint S T)
    (p : Disjoint A X) (q : Disjoint A Y) (h : (S ∪ X).card=33) (k : (T ∪ Y).card=37) :
    OfTree 7 (A ∪ X ∪ Y) ∧ Shores.Pair 33 37 (A ∪ X ∪ Y) A S T X Y := by
  obtain ⟨c,l,_⟩ := paired_read a
  exact ⟨l.mp ⟨card_pos.mpr ⟨_,s.here h⟩,card_pos.mpr ⟨_,t.here k⟩⟩,
    make_pair s t u v j p q h k ((card_union_le _ _).trans c)⟩

theorem listed7
    (c : HalfCredit D.toFinset (cap s) (cap t) (tint s.2) (tint t.2) 2)
    (l : Tray6 D s L) (r : Tray30 D t M) (w : D.toFinset.card=18)
    (v : Charted false L M n 0) (u : FixedOrder D s t) :
    Listed (OfTree 7) 31 35 D addP8 addW
      ⟨(s,t),layouts false D L M,tally n 0 identity⟩ := by
  refine Straight.listed ⟨l.keys,r.keys,u,?_⟩ l.screen r.screen v
  intro x i y j h
  have ab := apart_of_clear (l.board.basic _ i).1 (r.board.basic _ j).1 h
  have fx := l.board.far i
  have fy := r.board.far j
  have ok := c.fork (l.board.fit _ i) (r.board.fit _ j) fx fy ab (by decide)
    (by rw [w,l.board.len i,r.board.len j,formula];decide)
  have left := l.posts.slot.ray c.lsub c.separate (l.prints _ i) fx fy ab
    (l.board.fit _ i).flat.linked
  have right := r.posts.slot.ray c.rsub c.separate.symm (r.prints _ j) fy fx ab.symm
    (r.board.fit _ j).flat.linked
  rw [union_right_comm] at right
  obtain ⟨a,e⟩ := from_two ok left right c.one.non c.two.non c.separate.disj
    (l.board.free i) (r.board.free j)
    (by rw [cap,card_union_of_disjoint (l.board.fit _ i).clear,l.board.len i]
        exact congrArg (· + 31) l.posts.2.2.2.2)
    (by rw [cap,card_union_of_disjoint (r.board.fit _ j).clear,r.board.len j]
        exact congrArg (· + 35) r.posts.2.2.2.2)
  rw [List.toFinset_append,List.toFinset_append]
  exact ⟨a,e,l.board.len i,r.board.len j,by decide⟩

end Grow.Saddle.Gauge.Reed
end Hex.Honey
