import TrioTip
import TrioLaw

/-! The two possible short arms are distinguished intrinsically by the number of private ends or the existence of a seven-cell side. -/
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
variable {C R : List Seat} {W : Stock}

theorem Short.arm (l : Short D s W m n L) (i : x ∈ L) : Arm D s x.cells.toFinset 18 := by
  have b := l.basic _ i
  have f : Apart (D.toFinset \ cap s) x.cells.toFinset := by
    unfold cap
    rw [← without_set]
    exact apart_check b.2.2.2
  exact ⟨l.pack.prints _ i,f,(l.pack.fit _ i).flat.linked,
    disjoint_patch (l.pack.fit _ i).clear f,(List.toFinset_card_of_nodup b.2.1).trans b.2.2.1⟩

theorem rowS (tag : (a=17 ∧ b=2 ∧ n=4) ∨ (a=23 ∧ b=7 ∧ n=1))
    (d : ForkPriceCore D.toFinset (cap s) (cap t) (cap u) (tint s.2) (tint t.2) (tint u.2))
    (l : Short D s W b n L) (m : Cart D t add6 3 22 5 M) (r : Cart D u add6 3 22 5 N)
    (h : Buds D D.toFinset 6 C) (i : s ∈ C) (j : t ∈ C) (k : u ∈ C)
    (e : Buds D (D.toFinset \ (cap s ∪ (cap t ∪ cap u))) 3 R)
    (c : D.toFinset.card=22) (v : ValidSeats (s,t,u)) : Legal a 18 D (s,t,u) L M N := by
  refine ⟨l.keys,m.keys,r.keys,v,?_⟩
  intro x ix y iy z iz w
  obtain ⟨xy,xz,yz⟩ := apart3 (l.basic _ ix).1 (m.board.basic _ iy).1 (r.board.basic _ iz).1 w
  have f := l.arm ix
  have g := common_arm m iy
  have p := common_arm r iz
  have u₀ : Hub D s t u :=
    ⟨(h.2.2.1 _ i).1,(h.2.2.1 _ j).1,(h.2.2.1 _ k).1,d.sub,d.west,d.east,d.sw,d.se,d.we⟩
  have t₀ := d.join_ten (l.pack.fit _ ix) (m.board.fit _ iy) (r.board.fit _ iz)
    f.far g.far p.far xy xz yz (by rw [c,f.length,g.length,p.length,formula];decide)
  obtain ⟨v',o,_,z'⟩ := u₀.mark f g p xy xz yz t₀ (.inr rfl)
  simp only [draw,List.toFinset_append]
  refine ⟨?_,v'⟩
  rcases tag with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have q := aggregate3 e.all (l.pack.ends _ ix) (m.ends _ iy) (r.ends _ iz)
      d.sub d.west d.east f.far g.far p.far xy xz yz f.free (by decide)
    apply ((tri_read t₀).2 17 (by decide)).mp
    simpa only [TriCode,if_false,if_true,show (17:ℕ)≠15 by decide] using
      And.intro o (And.intro (z' rfl) q)
  have q := ((l.pack.ends _ ix).limb d.sub f.far (xy.add xz)).count
  rw [← union_assoc] at q
  apply ((tri_read t₀).2 23 (by decide)).mp
  simp only [TriCode,show (23:ℕ)≠15 by decide,show (23:ℕ)≠17 by decide,show (23:ℕ)≠21 by decide,
    if_false]
  exact ⟨o,True.intro,z' rfl,q⟩

end Grow.Saddle.Gauge.Trio
end Hex.Honey
