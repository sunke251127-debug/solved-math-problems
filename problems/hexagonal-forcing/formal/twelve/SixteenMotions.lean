import BranchComplete16
import TenModels
import QuarticProof

/-! At order sixteen the three possible lattice stabilizers are distinguished by testing for a half-turn and for a reflection. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open PointGroup
namespace Census16
variable {r : ℕ} {b s e : Bool} {u : PointGroup.Label}

def plain : Label := (1,false,false,false)
def rotation : Label := (2,false,false,true)
def reflection : Label := (1,true,false,false)

def HasLabel (A : Finset Pt) (u : Label) :=
  GridType A u.1 u.2.1 u.2.2.1 u.2.2.2

theorem motion_list (a : Optimal A 16) (v : HasLabel A u) :
    u=plain ∨ u=rotation ∨ u=reflection := by
  obtain ⟨r,b,s,e⟩ := u
  have t := (grid_spectrum (k:=16) (r:=r) (b:=b) (s:=s) (e:=e) (by decide)).mp ⟨A,a,v⟩
  cases b <;> cases s <;> cases e <;>
    simp [GridOrders,Detailed,Allowed,PairOrder,IsHalfTurn.FaceOrder,
      plain,rotation,reflection] at t ⊢ <;> omega

theorem has_motion (a : Optimal A 16) :
    HasLabel A plain ∨ HasLabel A rotation ∨ HasLabel A reflection := by
  obtain ⟨r,b,s,e,v⟩ := grid_complete A
  have z : HasLabel A (r,b,s,e) := v
  rcases motion_list a z with d|d|d
  · exact .inl (d ▸ z)
  · exact .inr (.inl (d ▸ z))
  exact .inr (.inr (d ▸ z))

theorem same_label (v : HasLabel A u) {w : Label} (z : HasLabel A w) : u=w := by
  obtain ⟨r,b,s,e⟩ := u
  obtain ⟨q,d,t,f⟩ := w
  obtain ⟨h,i,j,k⟩ := GridType.unique v z
  exact Prod.ext h (Prod.ext i (Prod.ext j k))

theorem plain_iff (a : Optimal A 16) :
    HasLabel A plain ↔ ¬Twofold A ∧ ¬ParityMotion true A A := by
  constructor
  · intro h
    have v := bare_iff.mp h.1.1
    exact ⟨v.1.1,v.2⟩
  rintro ⟨x,y⟩
  rcases has_motion a with u|u|u
  · exact u
  · exact (x ((half_only_iff (by decide) a).mp u.1.1).1).elim
  exact (y (mirror_iff.mp u.1.1).2).elim

theorem plain_of_rigid (a : Optimal A 16) (v : Asymmetric A) : HasLabel A plain := by
  have m : 0<A.card := by rw [a.2.2.2,formula];decide
  have y := bare_iff.mp ((asymmetric_iff m).mpr v)
  exact (plain_iff a).mpr ⟨y.1.1,y.2⟩

theorem rotation_iff (a : Optimal A 16) : HasLabel A rotation ↔ Twofold A := by
  refine ⟨fun t => ((half_only_iff (by decide) a).mp t.1.1).1, fun t => ?_⟩
  rcases has_motion a with u|u|u
  · exact (((plain_iff a).mp u).1 t).elim
  · exact u
  exact ((mirror_iff.mp u.1.1).1.1 t).elim

theorem reflection_iff (a : Optimal A 16) : HasLabel A reflection ↔ ParityMotion true A A := by
  refine ⟨fun t => (mirror_iff.mp t.1.1).2,fun t => ?_⟩
  rcases has_motion a with u|u|u
  · exact (((plain_iff a).mp u).2 t).elim
  · exact (((half_only_iff (by decide) a).mp u.1.1).2 t).elim
  exact u

end Census16

end Hex.Honey
