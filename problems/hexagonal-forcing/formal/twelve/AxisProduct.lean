import WheelLaw
import AxisMotion

/-! Half-turn, colour-reversing reflection, and their colour-preserving product. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

structure PairAxes where
  half : D.Wheel
  first : D.Wheel
  second : D.Wheel
  rotate : IsHalfTurn half.g
  odd : first.g.mirror=true
  colour : (!tint first.g.turn)=true
  even : second.g.mirror=true
  product : half.g.chart.f ∘ first.g.chart.f=second.g.chart.f

namespace PairAxes
variable {D} (p : D.PairAxes)

theorem of_axes (s : TwoAxes D.A) : Nonempty D.PairAxes := by
  obtain ⟨⟨g,r,z⟩,h,m,b⟩ := s
  have l : 0<D.A.card := card_pos.mpr D.flat.non
  obtain ⟨q,a,c,d⟩ := r.other m
  have y : D.A=D.A.image q.map := by rw [c,← image_image,← b,← z]
  let R : D.Wheel := ⟨g,r.twice,by rw [funext g.action];exact z⟩
  let F : D.Wheel := ⟨h,Pose.mirror_square m l b,by rw [funext h.action];exact b⟩
  let G : D.Wheel := ⟨q,Pose.mirror_square a l y,by rw [funext q.action];exact y⟩
  have t : R.g.chart.f ∘ F.g.chart.f=G.g.chart.f := by
    change g.chart.f ∘ h.chart.f=q.chart.f
    rw [funext g.action,funext h.action,funext q.action,c]
  by_cases u : (!tint h.turn)=true
  · exact ⟨⟨R,F,G,r,m,u,a,t⟩⟩
  refine ⟨⟨R,G,F,r,a,?_,m,?_⟩⟩
  · change (!tint q.turn)=true
    rw [d]
    simpa using u
  rw [← t,← Function.comp_assoc,show R.g.chart.f ∘ R.g.chart.f=id from funext R.invol]
  rfl

theorem axes : p.half.areaMap ∘ p.first.areaMap=p.second.areaMap := by
  funext j
  have y : (p.half.areaMap (p.first.areaMap j)).val=(p.second.areaMap j).val := by
    rw [p.half.area,p.first.area,p.second.area,image_image,p.product]
  obtain ⟨x,u⟩ := (regions D.rest).non (p.second.areaMap j)
  exact (regions D.rest).unique_cell
    (show x ∈ (p.half.areaMap (p.first.areaMap j)).val by rw [y]; exact u) u

theorem commute : Function.Commute p.half.areaMap p.first.areaMap := by
  have q : Function.Involutive (p.half.areaMap ∘ p.first.areaMap) :=
    p.axes.symm ▸ p.second.area_action
  intro j
  have e := q (p.first.areaMap (p.half.areaMap j))
  simp only [Function.comp_apply,p.first.area_action _,p.half.area_action _] at e
  exact e

theorem fixed (hk : 3≤k) (a : Optimal D.A k) :
    ∃ i, p.half.areaMap i=i ∧ p.first.areaMap i=i ∧ p.second.areaMap i=i := by
  obtain ⟨i,m⟩ := p.half.center p.rotate.switch hk a
  have f : p.first.areaMap i=i := p.half.unique p.rotate.switch hk a m
    ((p.commute i).trans (congrArg p.first.areaMap m))
  refine ⟨i,m,f,?_⟩
  rw [← p.axes,Function.comp_apply,f,m]

end PairAxes

end Hex.Honey.World
