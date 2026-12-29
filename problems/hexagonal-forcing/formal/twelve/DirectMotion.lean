import Symmetry

/-! Record the parity of an isometry of the hexagonal grid.
It is independent of a swap of the two vertex colours. -/
namespace Hex.Honey
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Pose

def bearing (b : Bool) (i j : I) : I := if b then i+(1-j) else i+j

theorem direction (g : Pose) (i : I) : g.chart.d i=bearing g.mirror g.turn i := by
  unfold chart bearing
  cases g.mirror <;> rfl

theorem home_point (g : Pose) : g.chart.f 0=g.center := by
  rw [g.action,map]
  have e : (if g.mirror then ((0:Pt).2,(0:Pt).1) else (0:Pt))=0 := by cases g.mirror <;> rfl
  rw [e,show Chart.rot g.turn 0=0 from (by decide +kernel : ∀ i : I, Chart.rot i 0=0) _,add_zero]

theorem compose (g h : Pose) :
    ∃ u : Pose, u.mirror=xor g.mirror h.mirror ∧ u.map=g.map ∘ h.map := by
  have q : ∀ a b : Bool, ∀ i j : I, ∃ k : I, ∀ x : I,
      bearing (xor a b) k x=bearing a i (bearing b j x) := by decide +kernel
  obtain ⟨k,t⟩ := q g.mirror h.mirror g.turn h.turn
  let u : Pose := ⟨g.map h.center,k,xor g.mirror h.mirror⟩
  have d (x) : u.chart.d x=(g.chart.comp h.chart).d x := by
    change u.chart.d x=g.chart.d (h.chart.d x)
    rw [direction,direction,direction]
    exact t x
  have z : u.chart.f 0=(g.chart.comp h.chart).f 0 := by
    change u.chart.f 0=g.chart.f (h.chart.f 0)
    rw [home_point,home_point,action]
  refine ⟨u,rfl,?_⟩
  ext p : 1
  rw [← action,u.chart.same_map _ z (d 0) (d 1)]
  change g.chart.f (h.chart.f p)=g.map (h.map p)
  rw [action,action]

theorem reverse (g : Pose) :
    ∃ u : Pose, u.mirror=g.mirror ∧ ∀ p, u.map (g.map p)=p := by
  have q : ∀ a : Bool, ∀ i : I, ∃ k : I, ∀ x : I,
      bearing a k (bearing a i x)=x := by decide +kernel
  obtain ⟨k,t⟩ := q g.mirror g.turn
  let u : Pose := ⟨-Chart.rot k (if g.mirror then (g.center.2,g.center.1) else g.center),
    k,g.mirror⟩
  let e : Pose := ⟨0,0,false⟩
  have d (x) : (u.chart.comp g.chart).d x=e.chart.d x := by
    change u.chart.d (g.chart.d x)=e.chart.d x
    rw [direction,direction,direction]
    simpa [e,bearing] using t x
  have z : (u.chart.comp g.chart).f 0=e.chart.f 0 := by
    change u.chart.f (g.chart.f 0)=e.chart.f 0
    rw [home_point,home_point,action]
    exact neg_add_cancel _
  refine ⟨u,rfl,fun p => ?_⟩
  rw [← g.action,← u.action]
  change (u.chart.comp g.chart).f p=p
  rw [Chart.same_map _ _ z (d 0) (d 1),action]
  exact zero_add _

end Pose

variable {A B C : Finset Pt} {b c : Bool}

def ParityMotion (b : Bool) (A B : Finset Pt) :=
  ∃ g : Pose, g.mirror=b ∧ B=A.image g.map

abbrev Direct := ParityMotion false

theorem ParityMotion.congruent (h : ParityMotion b A B) : Congruent A B := by
  obtain ⟨g,_,e⟩ := h
  exact Congruent.pose_iff.mpr ⟨g,e⟩

theorem ParityMotion.symm (h : ParityMotion b A B) : ParityMotion b B A := by
  obtain ⟨g,rfl,rfl⟩ := h
  obtain ⟨u,d,e⟩ := g.reverse
  exact ⟨u,d,by rw [image_image];simp [Function.comp_def,e]⟩

theorem ParityMotion.trans (h : ParityMotion b A B) (p : ParityMotion c B C) :
    ParityMotion (xor c b) A C := by
  obtain ⟨g,rfl,rfl⟩ := h
  obtain ⟨f,rfl,rfl⟩ := p
  obtain ⟨u,d,e⟩ := f.compose g
  exact ⟨u,d,by rw [image_image,e]⟩

theorem ParityMotion.refl (A : Finset Pt) : Direct A A := by
  refine ⟨⟨0,0,false⟩,rfl,?_⟩
  change A=A.image (fun p => (0:Pt)+p)
  simp

end Hex.Honey
