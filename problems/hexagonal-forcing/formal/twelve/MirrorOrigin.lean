import PointType

/-! A reflection stabilising a nonempty finite set of cells always passes through a lattice point. For a one-rotation stabilizer a lattice point is fixed by the full group. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s e : Bool} {p q : Pt}

def Common (A : Finset Pt) (p : Pt) : Prop :=
  ∀ g : Pose, A=A.image g.map → g.map p=p

theorem mirror_point (m : g.mirror=true) (l : 0<A.card) (w : A=A.image g.map) :
    ∃ x : Pt, g.map x=x := by
  have y := g.mirror_square m l w 0
  rw [g.home_point,g.action] at y
  have t : ∀ j : I, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide
  rcases t g.turn with h|h|h|h|h|h
  · exact ⟨(g.center.1,0),by simp [Pose.map,m,h,Chart.rot,Prod.ext_iff] at y ⊢;omega⟩
  · exact ⟨(-g.center.2,0),by simp [Pose.map,m,h,Chart.rot,Prod.ext_iff] at y ⊢;omega⟩
  · exact ⟨(0,g.center.1),by simp [Pose.map,m,h,Chart.rot,Prod.ext_iff] at y ⊢;omega⟩
  · exact ⟨(0,g.center.1),by simp [Pose.map,m,h,Chart.rot,Prod.ext_iff] at y ⊢;omega⟩
  · exact ⟨(g.center.2,0),by simp [Pose.map,m,h,Chart.rot,Prod.ext_iff] at y ⊢;omega⟩
  exact ⟨(0,-g.center.1),by simp [Pose.map,m,h,Chart.rot,Prod.ext_iff] at y ⊢;omega⟩

theorem one_pose (l : 0<A.card) (e : (angles A b).card=1)
    (w : A=A.image g.map) (u : A=A.image h.map) (m : g.mirror=b) (n : h.mirror=b) : g=h := by
  obtain ⟨x,y⟩ := card_eq_one.mp e
  have z (f : Pose) (t : A=A.image f.map) (a : f.mirror=b) : f.turn=x := by
    rw [← mem_singleton,← y]
    exact angle_iff.mpr ⟨f,a,rfl,t⟩
  exact orientation_unique l w u (m.trans n.symm) ((z g w m).trans (z h u n).symm)

theorem one_center (l : 0<A.card) (p : Has A 1 b) : ∃ x : Pt, Common A x := by
  let u : Pose := ⟨0,0,false⟩
  have keep : A=A.image u.map := by
    change A=A.image (fun v => (0:Pt)+v)
    simp
  have id (g : Pose) (y : A=A.image g.map) (m : g.mirror=false) (x) : g.map x=x := by
    rw [one_pose l p.1 y keep m rfl]
    exact zero_add _
  cases b
  · refine ⟨0,fun g y => id g y ?_ _⟩
    cases h : g.mirror
    · rfl
    exact (Bool.false_ne_true (p.2.mp ⟨g,h,y⟩)).elim
  obtain ⟨g,v,w⟩ := p.2.mpr rfl
  obtain ⟨x,z⟩ := mirror_point v l w
  refine ⟨x,?_⟩
  intro f y
  cases h : f.mirror
  · exact id f y h x
  rw [one_pose l (by simpa using (counts p).2 : (angles A true).card=1) y w h v]
  exact z

end PointGroup

end Hex.Honey
