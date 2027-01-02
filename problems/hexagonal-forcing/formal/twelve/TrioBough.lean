import TrioYield
import TrioSeal

/-! Cut witnesses for a centre with two ordinary arms and possibly one shorter arm. The 20-cell side is distinguished by its size. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trio
open Shores Books
variable {A B X Y Z S T U : Finset Pt} {a b c e k l m n : ℕ} {p q r : Pt}
  {s t u : Seat} {D E : List Pt} {L M N : List Panel} {x y z : Panel}
  {g : Pose} {f : Bool} {F : Chart f}

structure Hub (D : List Pt) (s t u : Seat) : Prop where
  a : Posts D s
  b : Posts D t
  c : Posts D u
  l : cap s ⊆ D.toFinset
  m : cap t ⊆ D.toFinset
  r : cap u ⊆ D.toFinset
  lm : Apart (cap s) (cap t)
  lr : Apart (cap s) (cap u)
  mr : Apart (cap t) (cap u)

structure Arm (D : List Pt) (s : Seat) (X : Finset Pt) (n : ℕ) : Prop where
  hooks : Hooks s.1 (cap s) X
  far : Apart (D.toFinset \ cap s) X
  linked : Meets (cap s ∪ X)
  free : Disjoint D.toFinset X
  length : X.card=n

theorem Arm.size (g : Arm D s X n) (j : Posts D s) (v : cap s ⊆ D.toFinset) :
    (cap s ∪ X).card=2+n := by
  rw [card_union_of_disjoint (Disjoint.mono_left v g.free),j.2.2.2.2,g.length]

theorem Hub.mark (h : Hub D s t u)
    (x : Arm D s X n) (y : Arm D t Y 22) (z : Arm D u Z 22)
    (xy : Apart X Y) (xz : Apart X Z) (yz : Apart Y Z)
    (a : Optimal (D.toFinset ∪ X ∪ Y ∪ Z) 10) (w : n=22 ∨ n=18) :
    Marked n (D.toFinset ∪ X ∪ Y ∪ Z) D (s,t,u) X Y Z ∧
    3 ≤ (read (D.toFinset ∪ X ∪ Y ∪ Z) 24).card+(read (D.toFinset ∪ X ∪ Y ∪ Z) 20).card ∧
    (n=22 → 3 ≤ (read (D.toFinset ∪ X ∪ Y ∪ Z) 24).card) ∧
    (n=18 → 0 < (read (D.toFinset ∪ X ∪ Y ∪ Z) 20).card) := by
  have l := h.a.slot.three h.l h.lm h.lr x.hooks x.far y.far z.far xy xz x.linked
  have m := h.b.slot.three h.m h.lm.symm h.mr y.hooks y.far x.far z.far xy.symm yz y.linked
  have r := h.c.slot.three h.r h.lr.symm h.mr.symm z.hooks z.far x.far y.far xz.symm yz.symm z.linked
  rw [union_right_comm D.toFinset Y X] at m
  rw [union_right_comm D.toFinset Z X,union_right_comm (D.toFinset ∪ X) Z Y] at r
  have nz : (cap s).Nonempty := card_pos.mp (by rw [h.a.2.2.2.2]; decide)
  have nt : (cap t).Nonempty := card_pos.mp (by rw [h.b.2.2.2.2]; decide)
  have sx := x.size h.a h.l
  have sy : (cap t ∪ Y).card=24 := y.size h.b h.m
  have sz : (cap u ∪ Z).card=24 := z.size h.c h.r
  obtain ⟨f,b⟩ := make_three a l m r nz nt h.lm.disj h.lr.disj h.mr.disj x.free y.free z.free
    (by omega) sy sz
  refine ⟨⟨f,x.length,y.length,z.length⟩,b.trans (card_union_le _ _),?_,?_⟩
  · intro v
    rw [← tri_set l m r nz nt h.lm.disj h.lr.disj h.mr.disj]
    exact card_le_card (insert_subset (l.here (by omega))
      (insert_subset (m.here sy) (singleton_subset_iff.mpr (r.here sz))))
  intro v
  exact card_pos.mpr ⟨_,l.here (by omega)⟩

theorem common_arm {Q : Stock} (h : Cart D s Q k n m L) (i : x ∈ L) :
    Arm D s x.cells.toFinset n :=
  ⟨h.prints _ i,h.board.far i,(h.board.fit _ i).flat.linked,h.board.free i,h.board.len i⟩

end Grow.Saddle.Gauge.Trio
end Hex.Honey
