import TrineMotionRule
import ForkMirrorStop

/-! The five necessary progressions of nontrivial actions, distinguished by the symmetry and the intrinsic junction data. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {m : Bool}

def Ray (k v n q : ℕ) (m s : Bool) :=
  n=0 ∧
    ((v=1 ∧ q=2 ∧ 9≤k ∧ k%8=1 ∧ m=true ∧ s=false) ∨
     (v=2 ∧ q=2 ∧ 14≤k ∧ k%8=6 ∧ s=true) ∨
     (v=2 ∧ q=4 ∧ 18≤k ∧ k%8=2 ∧ s=true))

theorem alone (hk : 1≤k) (a : Optimal A k) (t : ShowsMode A 2 n q)
    (u : Motion A m s) : s=true := by
  have h : 3≤k := le_trans (by decide) (lower hk a (shape_triple t (by decide)))
  obtain ⟨D,rfl,b⟩ := t
  obtain ⟨p,e,_,rfl⟩ := exists_wheel (D:=D) u
  obtain ⟨v,_,w⟩ := b
  rcases w with ⟨w,_⟩|⟨_,r,d,_⟩
  · omega
  exact p.two_exchange h a d e v

theorem restrain (hk : 1≤k) (a : Optimal A k) (v' : 0<v)
    (t : ShowsMode A v n q) (u : Motion A m s) : Ray k v n q m s := by
  obtain ⟨z,_,w⟩ := necessary hk a v' t u
  refine ⟨z,w.imp_right (Or.imp_right ?_)⟩
  rintro ⟨rfl,f,b,y⟩
  exact ⟨rfl,f,b,y,alone hk a t u⟩

theorem read_ray (hk : 1≤k) (a : Optimal A k) (t : HasTriple A)
    (u : Motion A m s) : ∃ v q, ShowsMode A v 0 q ∧ Ray k v 0 q m s := by
  obtain ⟨v,q,y,_,_,w⟩ := reading hk a t u
  have h : 0<v := by rcases w with w|w|w <;> omega
  exact ⟨v,q,y,restrain hk a h y u⟩

theorem Ray.one {v' q' n' : ℕ} (a : Ray k v n q m s)
    (b : Ray k v' n' q' m s) : v=v' ∧ n=n' ∧ q=q' := by
  unfold Ray at a b
  omega

theorem no_negative (hk : 1≤k) (a : Optimal A k)
    (v' : 0<v) (t : ShowsMode A v n q) (w : 0<n) : Asymmetric A := by
  by_contra! b
  obtain ⟨m,s,l⟩ := has_motion hk a (shape_triple t v') b
  exact (Nat.ne_of_gt w) (restrain hk a v' t l).1

end Ternary

end Hex.Honey
