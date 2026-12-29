import MirrorAxis

/-! In a contact chart, a reflection preserving the base and its two visible cells exchanges the coordinates. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

theorem Pose.in_chart {c : Bool} (h : Pose) (F : Chart c) :
    ∃ u : Pose, u.mirror=h.mirror ∧ ∀ x, F.f (u.map x)=h.chart.f (F.f x) := by
  obtain ⟨g,t⟩ := F.poses
  obtain ⟨r,b,w⟩ := g.reverse
  have v (x) : g.map (r.map x)=x := by
    have s : Function.Injective r.map := r.injective
    exact s (w (r.map x))
  obtain ⟨y,a,e⟩ := h.compose g
  obtain ⟨z,j,d⟩ := r.compose y
  refine ⟨z,?_,fun x => ?_⟩
  · rw [j,b,a]; cases h.mirror <;> cases g.mirror <;> rfl
  rw [t,d,e,Function.comp_apply,Function.comp_apply,v,h.action]

theorem Pose.swap_near (m : g.mirror=true) (u : g.map 0=0)
    (a : g.map (1,0)=(1,0) ∨ g.map (1,0)=(0,1))
    (b : g.map (0,1)=(1,0) ∨ g.map (0,1)=(0,1)) :
    ∀ x, g.map x=(x.2,x.1) := by
  have d := g.home_point.symm.trans ((g.action 0).trans u)
  have r : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  have t : g.turn=0 := by
    rcases r g.turn with l|l|l|l|l|l <;>
      simp [Pose.map,l,m,d,Chart.rot] at a b ⊢
  intro x
  simp [Pose.map,t,m,d,Chart.rot]

theorem Chart.swap_if {c : Bool} (F : Chart c) (m : g.mirror=true)
    (u : g.chart.f (F.f 0)=F.f 0)
    (p : ∀ x ∈ ({(1,0),(0,1)} : Finset Pt),
      g.chart.f (F.f x) ∈ ({F.f (1,0),F.f (0,1)} : Finset Pt)) :
    ∀ x, g.chart.f (F.f x)=F.f (x.2,x.1) := by
  obtain ⟨h,w,d⟩ := g.in_chart F
  have e (x) (a : x ∈ ({(1,0),(0,1)} : Finset Pt)) :
      h.map x=(1,0) ∨ h.map x=(0,1) := by
    have z := p _ a
    rw [← d,mem_insert,mem_singleton] at z
    exact z.imp (fun r => F.inj r) (fun r => F.inj r)
  have l := Pose.swap_near (w.trans m) (F.inj ((d _).trans u))
    (e (1,0) (by simp)) (e (0,1) (by simp))
  intro x
  rw [← d,l]

end Hex.Honey
