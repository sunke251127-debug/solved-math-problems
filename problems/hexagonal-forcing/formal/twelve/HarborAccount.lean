import HarborPlain

/-! Combine checked placements, a complete ordinary partition and a sorted rooted list. These are independent of any future extension. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

structure Account (A : Finset Pt) (v : ℕ) (L : List Tag) : Prop where
  ready : Start A
  mouth : Mouth A cap 0 before
  small : counter A=v
  book : ∀ f, entry A 0 f=evaluate f L

theorem build {R : List Ticket} {W : List (List Pt)} {v : ℕ} {L : List Tag}
    (a : Start A) (b : Mouth A cap 0 before) (g : Complete A R)
    (e : restOf A R=W.flatten.toFinset) (j : W.flatten.Nodup)
    (h : ∀ P ∈ W, Closed W.flatten.toFinset P) (q : (W.map fun P => value P.length).sum=v)
    (t : (R.flatMap Ticket.tags).Perm L) : Account A v L := by
  refine ⟨a,b,(g.counter a.opt e j h).trans q,fun f => ?_⟩
  rw [g.entry_eq a.opt,evaluate,evaluate]
  exact (t.map _).sum_eq

theorem Start.same_size (a : Start A) (b : Start B) : A.card=B.card :=
  a.opt.2.2.2.trans b.opt.2.2.2.symm

theorem Account.pair {v w : ℕ} {L : List Tag} (a : Account A v L) (b : Account B w L)
    (e : v≠w) : Twins A B cap 0 before := by
  refine ⟨a.mouth,b.mouth,a.ready.same_size b.ready,
    fun f => (a.book f).trans (b.book f).symm,?_⟩
  rwa [a.small,b.small]

def pick (n : ℕ) := addSize n (fun m => hit 55 m true)

theorem pick_zero : pick 0=hit 55 := by
  funext m b
  simp [pick,addSize,hit]

theorem extra (a : Start A) (c : Start B)
    (b : Bridge A K cap joint 0 before {after}) (d : Bridge B K cap joint 0 before {after})
    (m : Mouth A cap 0 before) (n : Mouth B cap 0 before)
    (h : entry A 0 (pick (K.card-1))=entry B 0 (pick (K.card-1))+1) :
    (read (A ∪ K) 55).card=(read (B ∪ K) 55).card+1 := by
  have u := b.dock.two b.good (fun l => hit 55 l true)
  have v := d.dock.two d.good (fun l => hit 55 l true)
  change entry (A ∪ K) 0 (hit 55)=entry A 0 (pick (K.card-1))+entry K 0 (pick (A.card-1)) at u
  change entry (B ∪ K) 0 (hit 55)=entry B 0 (pick (K.card-1))+entry K 0 (pick (B.card-1)) at v
  rw [b.good.single b.rim b.start,d.good.single d.rim d.start,u,v,
    b.mouth m,d.mouth n,h,a.same_size c]
  omega

end Harbors

end Hex.Honey
