import SurfTables
import SurfBridge
import EstuaryCollision

/-! Replacing a prefix by another with the same rooted record preserves the histogram. A discrepancy in shared degree distinguishes the trees after every common extension. -/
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

open Books.Estuary

structure Launch (A : Finset Pt) (k b c : ℕ) (l : List Tag) : Prop where
  base : Origin A k
  endcap : Mouth A cap 0 before
  light : beacon A=b
  later : muted A 0=c
  record : ∀ f, entry A 0 f=evaluate f l

theorem launch {b c : ℕ} {l : List Tag} {Z : List Ticket} {W : List (List Pt)}
    (a : Origin A k) (v : Mouth A cap 0 before) (g : FullMap A k Z)
    (e : restOf A Z=W.flatten.toFinset) (j : W.flatten.Nodup)
    (h : ∀ C ∈ W, Closed W.flatten.toFinset C)
    (d : lightSum W (drawn Z)=b) (y : lightSum W (quiet Z)=c)
    (p : (Z.flatMap Ticket.tags).Perm l) : Launch A k b c l := by
  obtain ⟨r,s⟩ := g.lights e j h
  refine ⟨a,v,r.trans d,s.trans y,fun f => ?_⟩
  rw [g.entry f,evaluate,evaluate]
  exact (p.map _).sum_eq

theorem exchange (s : Bridge A K X Y o p R) (u : Bridge B K X Y o p R)
    (a : Mouth A X o p) (b : Mouth B X o p) (v : A.card=B.card)
    (e : ∀ f, entry A o f=entry B o f) (m : ℕ) :
    (read (A ∪ K) m).card=(read (B ∪ K) m).card := by
  have z : hit m=(fun n _ => hit m n true) := rfl
  have h := s.dock.two s.good (fun n => hit m n true)
  have j := u.dock.two u.good (fun n => hit m n true)
  rw [← z] at h j
  rw [s.good.single s.rim s.start,u.good.single u.rim u.start,h,j,
    s.mouth a,u.mouth b,v,e]

theorem differing (hk : 3≤k) (a : Optimal A k) (b : Optimal B k)
    (e : ∀ m, (read A m).card=(read B m).card) (r : beacon A≠beacon B) : Confusion k := by
  obtain ⟨D,d,u⟩ := Good.world (A:=A) ⟨k,hk,a⟩
  obtain ⟨E,f,v⟩ := Good.world (A:=B) ⟨k,hk,b⟩
  subst A
  subst B
  exact ⟨D,E,a,b,e,fun g => r (beacon_tree u v g)⟩

theorem Launch.family {b c d e : ℕ} {l : List Tag} (a : Launch A k b c l)
    (z : Launch B k d e l) (g : b≠d) (t : c≠e) (n : ℕ) : Confusion (k+4*n) := by
  have w (f) := (a.record f).trans (z.record f).symm
  have hk := a.base.low
  cases n with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    apply differing hk a.base.opt z.base.opt
    · intro m
      rw [a.endcap.root,z.endcap.root,w]
    rwa [a.light,z.light]
  | succ n =>
    obtain ⟨S,p,r⟩ := extension k n
    have j : 3≤k+4*(n+1) := by omega
    have x := a.base.bridge a.endcap p ⟨_,j,r _ a.base⟩
    have y := z.base.bridge z.endcap p ⟨_,j,r _ z.base⟩
    have v : A.card=B.card := a.base.opt.2.2.2.trans z.base.opt.2.2.2.symm
    apply differing j (r _ a.base) (r _ z.base) (exchange x y a.endcap z.endcap v w)
    have f : joint.card≠2 := by decide +kernel
    rw [x.charge a.endcap f,y.charge z.endcap f,a.later,z.later]
    exact fun q => t (Nat.add_right_cancel q)

end Harbors

end Hex.Honey
