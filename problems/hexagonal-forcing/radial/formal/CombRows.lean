import CombLimit

/-! A rectangular envelope for any finite comb. The leading tile, both side rays and every later tooth are separated in one coordinate system. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 12000000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
open Twig
variable {Z : Finset Pt} {a b c p₀ : ℕ} {v w : Pt} {r : Pose}

def teeth (a b : ℕ) := tile ∪ ray g1 a ∪ ray g2 b
def spine (a b n : ℕ) := column (teeth a b) pitch n
def onward (a b n : ℕ) := ThreeArms.rise pitch (spine a b n)
def combZone (g : Pose) (a b n : ℕ) := (spine a b n).image g.map

def Ruling (X : Finset Pt) (v : Pt) :=
  Shield X v tile 0 ∧ Shield X v (head g1) (stride g1) ∧
    Shield X v (head g2) (stride g2)

theorem Ruling.gap (h : Ruling X v) (k a b n : ℕ) :
    Apart (column X v k) (onward a b n) := by
  rw [onward,spine,teeth,column_union,column_union]
  have t : ∀ A B, ThreeArms.rise pitch (A ∪ B)=
      ThreeArms.rise pitch A ∪ ThreeArms.rise pitch B := by
    intro A B
    exact image_union A B
  rw [t,t]
  exact ((h.1.flat k n).add (h.2.1.gap k a n)).add (h.2.2.gap k b n)

theorem front_safe : Ruling ((socket ∪ tile) \ (outlet g0).area) 0 := by
  refine ⟨⟨(-1,0),11,13,1,?_⟩,⟨(0,1),7,14,1,?_⟩,⟨(-1,0),11,20,1,?_⟩⟩
  all_goals decide +kernel

theorem lower_safe : Ruling (head g1) (stride g1) := by
  refine ⟨⟨(-1,-1),1,7,1,?_⟩,⟨(-2,-1),16,23,2,?_⟩,⟨(-1,-1),1,14,1,?_⟩⟩
  all_goals decide +kernel

theorem upper_safe : Ruling (head g2) (stride g2) := by
  refine ⟨⟨(0,1),2,4,1,?_⟩,⟨(0,1),2,14,1,?_⟩,⟨(-1,1),18,25,2,?_⟩⟩
  all_goals decide +kernel

theorem local_rows (a b n : ℕ) :
    LocalSpace (onward a b n) (ray g1 a) (ray g2 b) := by
  have z := front_safe.gap 1 a b n
  rw [show ∀ F : Finset Pt, column F 0 1=F by intro F;simp [column,ThreeArms.rise]] at z
  refine ⟨z,?_,?_,(lower_safe.gap a a b n).symm,(upper_safe.gap b a b n).symm,?_⟩
  · exact Screen.start (show Screen ((socket ∪ tile) \ (outlet g1).area) 0
      (head g1) (stride g1) from ⟨(1,3),11,15,3,by decide +kernel⟩) a
  · exact Screen.start (show Screen ((socket ∪ tile) \ (outlet g2).area) 0
      (head g2) (stride g2) from ⟨(-1,-1),6,8,1,by decide +kernel⟩) b
  exact Screen.gap (show Screen (head g1) (stride g1) (head g2) (stride g2) from
    ⟨(0,-1),-8,-2,1,by decide +kernel⟩) a b

end Radial
end Hex.Honey
