import SixArms
import AxisMotion
import SteadyPack

/-! Two commuting reflections and a half-turn in axial coordinates. The second axis need not run through a cell center. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}
variable {v p q : Pt}
abbrev leftPose : Pose := ⟨(4,-2),1,true⟩
abbrev halfPose (z : ℤ) : Pose := ⟨(4,z),3,false⟩
def left (X : Finset Pt) := X.image leftPose.map
def half (z : ℤ) (X : Finset Pt) := X.image (halfPose z).map
def both (X : Finset Pt) := X ∪ left X
def cross (z : ℤ) (A X : Finset Pt) := A ∪ both X ∪ half z (both X)
def sector (z : ℤ) (X : Finset Pt) :=
  ∀ p ∈ X, 3≤p.1 ∧ z+4≤p.1+2*p.2
def symmetric (z : ℤ) (A : Finset Pt) := left A=A ∧ half z A=A
variable {z : ℤ}

theorem left_xy (x : Pt) : leftPose.map x=(4-x.1,x.1+x.2-2) := by
  simp [Pose.map,Chart.rot,Prod.ext_iff]
  omega

theorem half_xy (z : ℤ) (x : Pt) : (halfPose z).map x=(4-x.1,z-x.2) :=
  IsHalfTurn.point (g:=halfPose z) ⟨rfl,rfl⟩ x

theorem left_left (X : Finset Pt) : left (left X)=X := by
  unfold left
  rw [image_image]
  have h : leftPose.map ∘ leftPose.map=id := by
    funext p
    simp [Function.comp_apply,left_xy,Prod.ext_iff]
    omega
  rw [h,image_id]

theorem half_half (z : ℤ) (X : Finset Pt) : half z (half z X)=X := by
  unfold half
  rw [image_image]
  have h : (halfPose z).map ∘ (halfPose z).map=id := by
    funext p
    simp [Function.comp_apply,half_xy]
  rw [h,image_id]

theorem commute (z : ℤ) (X : Finset Pt) : left (half z X)=half z (left X) := by
  unfold left half
  rw [image_image,image_image]
  congr 1
  funext p
  simp [Function.comp_apply,left_xy,half_xy,Prod.ext_iff]
  omega

theorem left_union (X Y) : left (X ∪ Y)=left X ∪ left Y := image_union _ _
theorem half_union (z X Y) : half z (X ∪ Y)=half z X ∪ half z Y := image_union _ _
theorem left_both (X) : left (both X)=both X := by
  rw [both,left_union,left_left,union_comm]

theorem symmetric.axes (a : symmetric z A) : TwoAxes A :=
  ⟨⟨halfPose z,⟨rfl,rfl⟩,a.2.symm⟩,leftPose,rfl,a.1.symm⟩

theorem symmetric.whole (a : symmetric z A) (X) : TwoAxes (cross z A X) := by
  apply symmetric.axes (z:=z)
  constructor
  · rw [cross,left_union,left_union,a.1,left_both,commute,left_both]
  rw [cross,half_union,half_union,a.2,half_half]
  ac_rfl

theorem sector.pair (h : sector z X) : Apart X (left X) := by
  intro x m y w d
  obtain ⟨u,v,rfl⟩ := mem_image.mp w
  have := h x m
  have := h u v
  have f := gap (d.imp Eq.symm Adj.symm)
  rw [left_xy] at f
  omega

theorem sector.upper (h : sector z X) (x : Pt) (m : x ∈ both X) :
    z+4≤x.1+2*x.2 := by
  rcases mem_union.mp m with w|w
  · exact (h _ w).2
  obtain ⟨u,v,rfl⟩ := mem_image.mp w
  have := h u v
  rw [left_xy]
  omega

theorem sector.far (h : sector z X) : Apart (both X) (half z (both X)) := by
  intro x m y w d
  obtain ⟨u,v,rfl⟩ := mem_image.mp w
  have := h.upper x m
  have := h.upper u v
  have f := gap (d.imp Eq.symm Adj.symm)
  rw [half_xy] at f
  omega

theorem mapped_apart {g : Pose} (a : Apart X Y) :
    Apart (X.image g.map) (Y.image g.map) := by
  intro p h q m b
  obtain ⟨x,r,rfl⟩ := mem_image.mp h
  obtain ⟨y,u,rfl⟩ := mem_image.mp m
  apply a _ r _ u
  rcases b with b|b
  · exact .inl (g.injective b)
  rw [← g.action,← g.action] at b
  exact .inr (g.chart.reflect b)

end Hex.Honey.FourArms
