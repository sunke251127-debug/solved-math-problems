import ArmGrow

/-! Two reflected arms with three images each. The inequality on each side reserves a full line of cells between sectors. -/
namespace Hex.Honey.ThreeArms
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}
variable {v p q : Pt}
abbrev sigma : Pose := ⟨(0,0),1,true⟩
abbrev liftPose : Pose := ⟨(0,3),0,true⟩

def reflect (X : Finset Pt) := X.image sigma.map
def liftTo (X : Finset Pt) := X.image liftPose.map
def outerPair := liftTo port

def orbit3 (X : Finset Pt) := X ∪ turn X ∪ turn (turn X)
def dihedral (A X : Finset Pt) := A ∪ orbit3 X ∪ orbit3 (reflect X)
def inside (X : Finset Pt) := ∀ p ∈ X, 2≤p.1 ∧ 2≤p.2 ∧ 7≤p.1+p.2

theorem reflect_map (p : Pt) : sigma.map p=(-p.1,p.1+p.2) := by
  simp [Pose.map,Chart.rot,add_comm]

theorem lift_map (p : Pt) : liftPose.map p=(p.2,p.1+3) := by
  simp [Pose.map,Chart.rot,add_comm]

theorem reflect_card (X) : (reflect X).card=X.card :=
  card_image_of_injective _ sigma.injective

theorem reflect_union (X Y) : reflect (X ∪ Y)=reflect X ∪ reflect Y := image_union _ _

theorem reflect_twice (X) : reflect (reflect X)=X := by
  unfold reflect
  rw [image_image]
  have h : sigma.map ∘ sigma.map=id := by
    funext p
    simp [Function.comp_apply,reflect_map]
  rw [h,image_id]

theorem reflect_turn (X) : reflect (turn X)=turn (turn (reflect X)) := by
  unfold reflect turn
  rw [image_image,image_image,image_image]
  congr 1
  ext p : 1
  simp [rotate,reflect_map,Prod.ext_iff]
  omega

theorem orbit_turn (X) : turn (orbit3 X)=orbit3 X := by
  rw [orbit3,turn_union,turn_union,turn_three]
  ac_rfl

theorem orbit_reflect (X) : reflect (orbit3 X)=orbit3 (reflect X) := by
  rw [orbit3,reflect_union,reflect_union,reflect_turn,reflect_turn,reflect_turn,
    turn_three,orbit3]
  ac_rfl

theorem dihedral_symmetry (a : turn A=A) (e : reflect A=A) :
    Threefold (dihedral A X) ∧ ParityMotion true (dihedral A X) (dihedral A X) := by
  refine ⟨⟨rho,⟨rfl,.inl rfl⟩,?_⟩,sigma,rfl,?_⟩
  · change dihedral A X=turn (dihedral A X)
    rw [dihedral,turn_union,turn_union,a,orbit_turn,orbit_turn]
  change dihedral A X=reflect (dihedral A X)
  rw [dihedral,reflect_union,reflect_union,e,orbit_reflect,orbit_reflect,reflect_twice]
  ac_rfl

theorem reflect_apart (a : Apart X Y) : Apart (reflect X) (reflect Y) := by
  intro p h q m b
  obtain ⟨x,g,rfl⟩ := mem_image.mp h
  obtain ⟨y,r,rfl⟩ := mem_image.mp m
  apply a _ g _ r
  rcases b with b|b
  · exact .inl (sigma.injective b)
  rw [← sigma.action,← sigma.action] at b
  exact .inr (sigma.chart.reflect b)

theorem inside.sep (a : inside X) : Apart X (turn X) := by
  have f : confined X := by
    intro p m
    have := a p m
    omega
  exact (first_gap f f).symm

theorem inside.mirror_sep (a : inside X) : Apart (reflect X) (turn (reflect X)) := by
  have t := rotate_apart (rotate_apart a.sep)
  rw [turn_three] at t
  have z := reflect_apart t.symm
  rw [reflect_turn,reflect_turn,turn_three] at z
  exact z

theorem inside.cross (a : inside X) : Apart (orbit3 X) (reflect X) := by
  intro p m q n d
  obtain ⟨y,w,rfl⟩ := mem_image.mp n
  have e := a y w
  have g := gap (d.imp Eq.symm Adj.symm)
  have h := gap d
  rw [reflect_map] at g h
  rcases mem_union.mp m with l|l
  · rcases mem_union.mp l with r|r
    · have := a _ r
      omega
    obtain ⟨x,b,rfl⟩ := mem_image.mp r
    have := a x b
    simp only [rotate] at g h
    omega
  obtain ⟨u,r,rfl⟩ := mem_image.mp l
  obtain ⟨x,b,rfl⟩ := mem_image.mp r
  have := a x b
  simp only [rotate] at g h
  omega

end Hex.Honey.ThreeArms
