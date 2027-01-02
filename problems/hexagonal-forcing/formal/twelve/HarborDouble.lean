import HarborAccount

/-! The same suffix can carry two different collisions. A coefficient below all expandable records certifies that their histograms stay different. -/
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

def Double (k : ℕ) :=
  ∃ A B C D : Finset Pt, Collision A B k ∧ Collision C D k ∧
    (read A 55).card=(read C 55).card+1

theorem double_family {C Z : Finset Pt}
    (a : Start A) (b : Start B) (c : Start C) (d : Start Z)
    (x : Twins A B cap 0 before) (y : Twins C Z cap 0 before)
    (v : ∀ n, entry A 0 (pick n)=entry C 0 (pick n)+1) (n : ℕ) :
    Double (14+4*n) := by
  cases n with
  | zero =>
    refine ⟨A,B,C,Z,x.base (k:=14) (by decide) a.opt b.opt,
      y.base (k:=14) (by decide) c.opt d.opt,?_⟩
    have h := v 0
    rw [pick_zero] at h
    rw [x.first.root,y.first.root,h,add_assoc]
  | succ n =>
    obtain ⟨S,w,g⟩ := tails n
    have hk : 3≤14+4*(n+1) := by omega
    have r := bridge a x.first w ⟨_,hk,g _ a⟩
    have s := bridge b x.second w ⟨_,hk,g _ b⟩
    have t := bridge c y.first w ⟨_,hk,g _ c⟩
    have u := bridge d y.second w ⟨_,hk,g _ d⟩
    exact ⟨_,_,_,_,x.replace r s hk (g _ a) (g _ b),y.replace t u hk (g _ c) (g _ d),
      extra a c r t x.first y.first (v _)⟩

theorem of_records {C Z : Finset Pt} {L L' : List Tag}
    (a : Account A 5 L) (b : Account B 0 L) (c : Account C 0 L') (d : Account Z 5 L')
    (v : ∀ n, evaluate (pick n) L=evaluate (pick n) L'+1) (n : ℕ) :
    Double (14+4*n) := by
  apply double_family a.ready b.ready c.ready d.ready
    (a.pair b (by decide)) (c.pair d (by decide)) _ n
  intro i
  rw [a.book,c.book,v]

end Harbors

end Hex.Honey
