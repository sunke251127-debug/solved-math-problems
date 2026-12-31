import FiveScale
import CinderCarry

/-! Missing width 35(x+y) and visible width 35(x+y+z). All uncommitted mass sits at the fourth port. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

variable {a b : ℕ} {R : ℕ → ℕ} {M Z : Multiset ℕ}

def Fits (n x y z : ℕ) : Prop :=
  0<x ∧ 0<y ∧ 0<z ∧ 2*(x+y)+z≤n

theorem split_model (f : Rail h a b R M Z) (v : h=cells n) :
    ∃ x y z, Fits n x y z ∧ a=35*(x+y) ∧ b=35*(x+y+z) ∧
      Z=trace h x y z ∧ M=face h x y+face h (x+y) z := by
  obtain ⟨i,j,p,q,e,t,s,u⟩ := f.parts
  have := f.mark
  have := f.lt
  have := f.room
  let x := i/35
  let y := j/35
  let z := (b-a)/35
  have X : 35*x=i := by unfold x;omega
  have Y : 35*y=j := by unfold y;omega
  have W : 35*z=b-a := by unfold z;omega
  have A : 35*(x+y)=a := by omega
  have B : 35*(x+y+z)=b := by omega
  refine ⟨x,y,z,?_,A.symm,B.symm,?_,?_⟩
  · unfold cells at v
    unfold Fits
    omega
  · rw [trace,B,W,Y,X,u]
  have two (a b : ℕ) : ({a,b} : Multiset ℕ)={a}+{b} := rfl
  have three (a b c : ℕ) : ({a,b,c} : Multiset ℕ)={a}+({b}+{c}) := rfl
  have four (a b c d : ℕ) : ({a,b,c,d} : Multiset ℕ)={a}+({b}+({c}+{d})) := rfl
  have six (a b c d e f : ℕ) : ({a,b,c,d,e,f} : Multiset ℕ)={a}+({b}+{c,d,e,f}) := rfl
  rw [f.restore,u,face,face,B,A,X,Y,W]
  change ({a,h-a,b,h-(b-a),h-j,h-i} : Multiset ℕ)=_
  simp only [six,four,three,two]
  ac_rfl

theorem face_triple (p : Fits n x y z) (l : h=cells n) : Triple h (face h x y) := by
  unfold cells at l
  unfold Fits at p
  refine ⟨by simp [face],?_,?_⟩
  · simp only [face,Multiset.sum_cons,Multiset.sum_singleton]
    omega
  intro i j
  simp [face] at j
  omega

theorem pieces (d : 3≤k) (a : Optimal D.A k) (w : D.Dull)
    (l : D.A.card=cells n) (u : Seen D.A Z) :
    ∃ x y z, Fits n x y z ∧ Z=trace D.A.card x y z ∧ D.forkSizes=signature D.A.card x y z := by
  obtain ⟨_,U,v,i,j,f⟩ := w.pass a d
  rw [← u.unique v] at f
  obtain ⟨x,y,z,p,_,_,t,e⟩ := split_model f l
  obtain ⟨r,s,m,b⟩ := card_eq_two.mp (w.enough a d)
  rw [World.peaks,b,sum_pair m] at e
  refine ⟨x,y,z,p,t,?_⟩
  rw [D.pair_sizes m b,signature]
  rcases ordered (face_triple p l) (D.widths_triple d a (t:=r) (by rw [b];simp))
    (D.widths_triple d a (t:=s) (by rw [b];simp)) e.symm with ⟨h,g⟩|⟨h,g⟩
  · rw [h,g]
  rw [h,g]
  exact Multiset.pair_comm _ _

end Shores.Five
end Hex.Honey
