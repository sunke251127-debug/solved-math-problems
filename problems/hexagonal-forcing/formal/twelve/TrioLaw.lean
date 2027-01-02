import TrioBough
import TrioSheet
import TrioFloor

/-! Local certificates for three 22-cell wings on an 18-cell centre. Two private centre ends survive and the wings supply five each. -/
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
variable {G : List Pose} {C R : List Seat}

theorem apart3 (p : x.ok) (q : y.ok) (r : z.ok) (e : allowed x y z=true) :
    Apart x.cells.toFinset y.cells.toFinset ∧ Apart x.cells.toFinset z.cells.toFinset ∧
    Apart y.cells.toFinset z.cells.toFinset := by
  simp only [allowed,Bool.and_eq_true] at e
  exact ⟨apart_of_clear p q e.1.1,apart_of_clear p r e.1.2,apart_of_clear q r e.2⟩

theorem row15
    (a : ThreeSite D.toFinset (cap s) (cap t) (cap u) (tint s.2) (tint t.2) (tint u.2) 1)
    (l : Cart D s add6 3 22 5 L) (m : Cart D t add6 3 22 5 M) (r : Cart D u add6 3 22 5 N)
    (h : Buds D D.toFinset 5 C) (i : s ∈ C) (j : t ∈ C) (k : u ∈ C)
    (e : Buds D (D.toFinset \ (cap s ∪ (cap t ∪ cap u))) 2 R)
    (c : D.toFinset.card=18) (v : ValidSeats (s,t,u)) : Legal 15 22 D (s,t,u) L M N := by
  refine ⟨l.keys,m.keys,r.keys,v,?_⟩
  intro x ix y iy z iz w
  obtain ⟨xy,xz,yz⟩ := apart3 (l.board.basic _ ix).1 (m.board.basic _ iy).1 (r.board.basic _ iz).1 w
  have f := common_arm l ix
  have g := common_arm m iy
  have p := common_arm r iz
  have u₀ : Hub D s t u :=
    ⟨(h.2.2.1 _ i).1,(h.2.2.1 _ j).1,(h.2.2.1 _ k).1,a.lsub,a.msub,a.rsub,a.lm,a.lr,a.mr⟩
  have t₀ := a.join (l.board.fit _ ix) (m.board.fit _ iy) (r.board.fit _ iz)
    f.far g.far p.far xy xz yz (by decide)
    (by rw [c,f.length,g.length,p.length,formula];decide)
  have o := aggregate3 e.all (l.ends _ ix) (m.ends _ iy) (r.ends _ iz)
    a.lsub a.msub a.rsub f.far g.far p.far xy xz yz f.free (by decide)
  obtain ⟨b,_,z',_⟩ := u₀.mark f g p xy xz yz t₀ (.inl rfl)
  simp only [draw,List.toFinset_append]
  exact ⟨(triple_read t₀).2.1.mp ⟨z' rfl,o⟩,b⟩

end Grow.Saddle.Gauge.Trio
end Hex.Honey
