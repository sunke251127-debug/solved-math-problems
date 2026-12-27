import BridgePlan

/-! Comparing the two contact frames of a joint. Each branch catalogue
allows the exchange of the two visible cells. This removes reflection
from the actual attachment operation. -/
namespace Hex.Honey
open Finset

namespace Seat
def pose (s : Seat) : Pose := ⟨s.1,s.2,false⟩
theorem home (s : Seat) : s.pose.map 0=s.1 := by
  change s.1+Chart.rot s.2 0=s.1
  rw [show ∀ i, Chart.rot i 0=0 by decide +kernel,add_zero]

theorem first_ray (s : Seat) : s.pose.map (1,0)=lo s := by
  change s.1+Chart.rot s.2 (1,0)=_
  rw [show ∀ i, Chart.rot i (1,0)=dir i by decide +kernel]
  rfl

theorem second_ray (s : Seat) : s.pose.map (0,1)=hi s := by
  change s.1+Chart.rot s.2 (0,1)=_
  rw [show ∀ i, Chart.rot i (0,1)=dir (i+1) by decide +kernel]
  rfl
end Seat

namespace Chart
variable {c b : Bool} (F : Chart c)

theorem seat_basis :
    let s : Seat := (F.f 0,F.a 0)
    F.f=s.pose.map ∨ F.swap.f=s.pose.map := by
  let s : Seat := (F.f 0,F.a 0)
  have x := F.move 0 0
  have y := F.move 0 1
  change F.f 0+dir (F.d 0)=F.f (1,0) at x
  change F.f 0+dir (F.d 1)=F.f (0,1) at y
  have z : s.pose.chart.f 0=F.f 0 := (s.pose.action 0).trans (Seat.home s)
  have p : s.pose.chart.f (1,0)=F.f 0+dir (F.a 0) := (s.pose.action _).trans (Seat.first_ray s)
  have q : s.pose.chart.f (0,1)=F.f 0+dir (F.a 0+1) := (s.pose.action _).trans (Seat.second_ray s)
  rcases F.angle 0 with ⟨a,d⟩|⟨a,d⟩
  · rw [a] at x
    rw [show F.d 1=F.a 0+1 from d] at y
    exact .inl ((F.three s.pose.chart z.symm (x.symm.trans p.symm) (y.symm.trans q.symm)).trans
      (funext s.pose.action))
  rw [a] at x
  rw [show F.d 1=F.a 0 from d] at y
  exact .inr ((F.swap.three s.pose.chart z.symm (y.symm.trans p.symm) (x.symm.trans q.symm)).trans
    (funext s.pose.action))

theorem relative (G : Chart c) : ∃ s : Seat, tint s.2=true ∧
    (G.f=F.f ∘ s.pose.map ∨ G.swap.f=F.f ∘ s.pose.map) := by
  let R := F.inverse.comp G
  let s : Seat := (R.f 0,R.a 0)
  refine ⟨s,?_,?_⟩
  · change tint (R.a 0)=true
    rw [R.shade]
    cases c <;> decide +kernel
  rcases R.seat_basis with h|h
  · left
    change R.f=s.pose.map at h
    rw [← h]
    exact funext fun p => (F.redo (G.f p)).symm
  right
  change R.swap.f=s.pose.map at h
  rw [← h]
  exact funext fun p => (F.redo (G.swap.f p)).symm

theorem image_nbr (p : Pt) (A : Finset Pt) :
    (nbr p ∩ A).image F.f=nbr (F.f p) ∩ A.image F.f := by
  ext x
  rw [mem_image,mem_inter,mem_nbr,mem_image]
  constructor
  · rintro ⟨q,v,rfl⟩
    obtain ⟨u,r⟩ := mem_inter.mp v
    exact ⟨F.adj (mem_nbr.mp u),q,r,rfl⟩
  rintro ⟨v,q,m,rfl⟩
  exact ⟨_,mem_inter.mpr ⟨mem_nbr.mpr (F.reflect v),m⟩,rfl⟩

theorem recover (A : Finset Pt) : (A.image F.inverse.f).image F.f=A := by
  rw [image_image]
  simp [Function.comp_def,F.redo]

end Chart
end Hex.Honey
