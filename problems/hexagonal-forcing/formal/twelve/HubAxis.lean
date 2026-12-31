import AxisProduct
import AxisSwap
import HubCheck

/-! Normalize the two reflections in a four-terminal hub chart. The hub admits precisely the diagonal and the anti-diagonal reflections. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow

theorem hub_reflections {c : Bool} (F : Chart c) (v : g.mirror=true)
    (e : hubCells.toFinset.image F.f=(hubCells.toFinset.image F.f).image g.chart.f) :
    (∀ x, g.chart.f (F.f x)=F.f (x.2,x.1)) ∨
    (∀ x, g.chart.f (F.f x)=F.f (-x.2,-x.1)) := by
  obtain ⟨h,w,d⟩ := g.in_chart F
  have t : hubCells.toFinset=hubCells.toFinset.image h.map := by
    apply image_injective F.inj
    rw [image_image,show F.f ∘ h.map=g.chart.f ∘ F.f from funext d,← image_image]
    exact e
  have b := bary_fixed (by decide +kernel : 0<hubCells.toFinset.card)
    (by decide +kernel : baryVector hubCells.toFinset 0=0) t
  have a := h.home_point.symm.trans ((h.action _).trans b)
  have m := w.trans v
  have r : ∀ j : I, hubCells.toFinset=hubCells.toFinset.image (Pose.map ⟨0,j,true⟩) →
      j=0 ∨ j=3 := by decide +kernel
  have y : h=⟨0,h.turn,true⟩ := by
    cases h with | mk u j side =>
      change u=0 at a
      change side=true at m
      subst u side
      rfl
  have z := r h.turn (by rw [← y]; exact t)
  rcases z with l|l
  · left
    intro x
    rw [← d]
    simp [Pose.map,a,l,m,Chart.rot]
  right
  intro x
  rw [← d]
  simp [Pose.map,a,l,m,Chart.rot]

theorem Grow.NearAxis.close {x : Pt} (e : NearAxis x) :
    x=(-x.2,-x.1) ∨ (x=(x.2,x.1) ∨ Adj x (x.2,x.1)) := by
  rcases e with l|l
  · left
    exact Prod.ext (by simp;omega) (by simp;omega)
  right
  rcases lt_trichotomy x.1 x.2 with h|h|h
  · exact .inr ⟨5,by simp [dir,Prod.ext_iff];omega⟩
  · exact .inl (Prod.ext h h.symm)
  exact .inr ⟨2,by simp [dir,Prod.ext_iff];omega⟩

end Hex.Honey
