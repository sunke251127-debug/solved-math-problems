import QuarticProof

/-! The tests concern geometric congruence classes, hence do not
depend on an origin or a choice of the two grid generators. -/
namespace Hex.Honey.Quartic
open Finset Angular
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {A B : Finset Pt}

theorem half_move (e : Congruent A B) (h : HalfTurn A) : HalfTurn B := by
  obtain ⟨g,rfl⟩ := Congruent.pose_iff.mp e
  obtain ⟨u,m,t,f⟩ := h
  let v : Pose := ⟨g.map u.center+g.map 0,3,false⟩
  have a (x : Pt) : u.map x=u.center-x := by
    simp [Pose.map,t,m,Chart.rot,sub_eq_add_neg,Prod.ext_iff]
  have b (x : Pt) : v.map x=g.map u.center+g.map 0-x := by
    change g.map u.center+g.map 0+ -x=_
    rw [sub_eq_add_neg]
  have w : v.map ∘ g.map=g.map ∘ u.map := by
    funext x
    rw [Function.comp_apply,Function.comp_apply,a,b]
    have i := g.diff_translate u.center x
    rw [sub_eq_iff_eq_add.mp i]
    rw [add_sub_right_comm]
  refine ⟨v,rfl,rfl,?_⟩
  rw [image_image,w,← image_image,f]

theorem mirror_move (e : Congruent A B) (h : ParityMotion true A A) : ParityMotion true B B := by
  obtain ⟨g,rfl⟩ := Congruent.pose_iff.mp e
  have m : ParityMotion g.mirror A (A.image g.map) := ⟨g,rfl,rfl⟩
  have v := (m.symm.trans h).trans m
  simpa [show xor g.mirror (xor true g.mirror)=true by cases g.mirror <;> rfl] using v

theorem axis_move (e : Congruent A B) (h : hand (moment A)=0) : hand (moment B)=0 := by
  obtain ⟨g,rfl⟩ := Congruent.pose_iff.mp e
  rw [pose,(oriented g _).2,h]
  simp

def convertPhase : Pt →+ Pt where
  toFun x := (2*x.1+x.2,x.2)
  map_zero' := by decide +kernel
  map_add' x y := by
    ext <;> simp
    ring

theorem phase_zero (A : Finset Pt) :
    moment3 A=0 ↔ ∑ p ∈ A, phase (baryVector A p)=0 := by
  have x : ∑ p ∈ A, phase (baryVector A p)=convertPhase (moment3 A) := by
    rw [moment3,map_sum]
    rfl
  rw [x]
  constructor
  · intro h
    rw [h,map_zero]
  intro h
  change (2*(moment3 A).1+(moment3 A).2,(moment3 A).2)=(0,0) at h
  rw [Prod.mk.injEq] at h
  ext <;> simp <;> omega

theorem cubic_move (e : Congruent A B) (h : moment3 A=0) : moment3 B=0 := by
  obtain ⟨g,rfl⟩ := Congruent.pose_iff.mp e
  obtain ⟨u,_,t⟩ := phase_shift g
  apply (phase_zero _).mpr
  rw [sum_image g.injective.injOn]
  simp only [Pose.bary,t,← map_sum,(phase_zero _).mp h,map_zero]

theorem Signs.move (t : Signs A) (e : Congruent A B) : Signs B := by
  refine ⟨?_,⟨fun h => mirror_move e (t.mirror.mp (axis_move e.symm h)),ParityMotion.zero_of_flip⟩,
    ⟨fun h => half_move e (t.half.mp (cubic_move e.symm h)),?_⟩,fun h =>
    t.exclusive ⟨axis_move e.symm h.1,cubic_move e.symm h.2⟩⟩
  · intro h
    obtain ⟨g,rfl⟩ := Congruent.pose_iff.mp e.symm
    exact t.nonzero (by rw [pose,h,map_zero])
  rintro ⟨g,m,v,w⟩
  exact obstructs_half w m v

end Hex.Honey.Quartic
