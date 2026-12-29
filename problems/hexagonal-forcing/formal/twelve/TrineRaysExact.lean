import SharpenTrine
import MirrorSeed9PRange
import MirrorSeed14ERange
import MirrorSeed14HRange
import MirrorSeed18ERange
import MirrorSeed18HRange

/-! All five nontrivial progressions are attained, with both directions referring to the original extremal problem. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open Grow
variable {m : Bool}

theorem Ray.reach (h : Ray k v n q m s) : Reached k m s := by
  rcases h.2 with ⟨_,_,t,u,rfl,rfl⟩|⟨_,_,t,u,rfl⟩|⟨_,_,t,u,rfl⟩
  · have e : 9+8*((k-9)/8)=k := by omega
    exact e ▸ MirrorSeed9P.family ((k-9)/8)
  · have e : 14+8*((k-14)/8)=k := by omega
    cases m
    · exact e ▸ MirrorSeed14H.family ((k-14)/8)
    exact e ▸ MirrorSeed14E.family ((k-14)/8)
  have e : 18+8*((k-18)/8)=k := by omega
  cases m
  · exact e ▸ MirrorSeed18H.family ((k-18)/8)
  exact e ▸ MirrorSeed18E.family ((k-18)/8)

theorem motion_iff (hk : 1≤k) (x : 0<v) :
    (∃ A, Optimal A k ∧ ShowsMode A v n q ∧ Motion A m s) ↔ Ray k v n q m s := by
  refine ⟨fun ⟨_,a,t,w⟩ => restrain hk a x t w,fun y => ?_⟩
  obtain ⟨A,a,t,w⟩ := y.reach
  obtain ⟨u,z,l,r⟩ := read_ray hk a t w
  obtain ⟨rfl,rfl,rfl⟩ := y.one r
  exact ⟨A,a,l,w⟩

theorem nontrivial_iff (hk : 1≤k) : Reached k m s ↔
    (9≤k ∧ k%8=1 ∧ m=true ∧ s=false) ∨ (14≤k ∧ (k%8=6 ∨ k%8=2) ∧ s=true) := by
  constructor
  · rintro ⟨_,a,t,w⟩
    obtain ⟨_,_,_,_,h⟩ := read_ray hk a t w
    rcases h with ⟨_,_,p,u,b,c⟩|⟨_,_,p,u,c⟩|⟨_,_,p,u,c⟩
    · exact .inl ⟨p,u,b,c⟩
    · exact .inr ⟨p,.inl u,c⟩
    exact .inr ⟨by omega,.inr u,c⟩
  rintro (⟨p,u,b,c⟩|⟨p,u,c⟩)
  · exact Ray.reach (v:=1) (n:=0) (q:=2) ⟨rfl,.inl ⟨rfl,rfl,p,u,b,c⟩⟩
  rcases u with u|u
  · exact Ray.reach (v:=2) (n:=0) (q:=2) ⟨rfl,.inr (.inl ⟨rfl,rfl,p,u,c⟩)⟩
  exact Ray.reach (v:=2) (n:=0) (q:=4) ⟨rfl,.inr (.inr ⟨rfl,rfl,by omega,u,c⟩)⟩

end Ternary

end Hex.Honey
