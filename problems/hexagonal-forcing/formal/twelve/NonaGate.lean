import TrineBalance
import SpursW

/-! The two hub arms of a ternary nine. Each has a binary edge
to a distinct six-terminal leaf. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable (D : World) {i j r h : D.Area} {t u : D.Gate} {k : ℕ}

structure NineStar (r : D.Area) (t : D.Gate) : Prop where
  best : Optimal D.A 9
  triple : D.forks 3={t}
  hub : D.forkHubs t=D.hubs
  hubs : D.hubs.card=2
  main : (D.figures r).q=2
  pos : 0<(D.figures r).D
  normal : ∀ i, i≠r → D.StandardHub i ∨ D.StandardSix i
  degree : ∀ i, (D.joint i).card=1+(if i ∈ D.hubs then 1 else 0)

theorem nine_star (T : TrineTables) (a : Optimal D.A 9) (m : t ∈ D.forks 3) :
    ∃ r, D.NineStar r t := by
  obtain ⟨r,x,q,y,_,w,b,z⟩ := D.ninth_shape T a m
  exact ⟨r,a,x,b,w,q,by omega,z,D.nine_joint T a m⟩

structure NineArm (t : D.Gate) (i : D.Area) where
  tip : D.Area
  post : D.Gate
  inside : t ∈ D.split.neighbors i
  small : i ∈ D.hubs
  leaf : D.StandardSix tip
  edge : D.JoinAt i tip post
  color : D.hue t.val ≠ D.hue post.val

namespace NineStar
variable {D} (x : D.NineStar r t)
include x

theorem mem : t ∈ D.forks 3 := by rw [x.triple];simp
theorem arity : D.numRegion t=3 := (D.at_fork 3).mp x.mem
theorem linked : t ∈ D.joint r := D.root_near (by decide) x.best x.pos x.mem

theorem find_arm (m : t ∈ D.split.neighbors i) (n : i≠r) :
    Nonempty (D.NineArm t i) := by
  have v : i ∈ D.hubs := by
    have k := D.at_area.mpr (D.at_joint.mp x.linked).1
    have e : D.hubs ⊆ (D.adjacentAreas t).erase r := by
      intro j h
      have o := mem_inter.mp (show j ∈ D.forkHubs t by rw [x.hub];exact h)
      exact mem_erase.mpr ⟨fun e => x.pos.ne' (D.atHub.mp (e ▸ h)).2,o.1⟩
    have b := eq_of_subset_of_card_le e (by
      rw [card_erase_of_mem k,D.area_card,x.arity,x.hubs])
    rw [b]
    exact mem_erase.mpr ⟨n,D.at_area.mpr m⟩
  have l : Lower (OrderStates D.le) 9 := x.best.2.2.1 ▸ D.firm (witness_iff D.A)
  have big : D.StandardHub i := (x.normal i n).resolve_right fun a => by
    have := a.1
    have := (D.atHub.mp v).1
    omega
  obtain ⟨u,c,e⟩ := D.standard_pair (D.separated (by decide) l) big
    (D.at_joint.mpr ⟨m,by rw [x.arity];decide⟩)
  have y : u ∈ D.joint i := by rw [e];simp
  obtain ⟨j,g,b⟩ := D.pair_regions y
  have ne : u≠t := by rintro rfl;exact c rfl
  have nt : t ∉ D.split.neighbors j := by
    intro o
    exact ne (D.shared_gate g o m (D.at_joint.mp b).1 (D.at_joint.mp y).1)
  have nr : j≠r := by rintro rfl;exact nt (D.at_joint.mp x.linked).1
  have no : j ∉ D.hubs := fun q =>
    nt (D.at_area.mp (mem_inter.mp (show j ∈ D.forkHubs t by rw [x.hub];exact q)).1)
  have tip : D.StandardSix j := (x.normal j nr).resolve_left (fun q => no q.1)
  have own : D.joint j={u} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr b)
    rw [x.degree,if_neg no,card_singleton]
  have count : D.numRegion u=2 := by
    have := (D.at_joint.mp y).2
    have := (D.six_cells (by decide) x.best.2.2.1 x.best.2.2.2 u).1
    have h : D.numRegion u≠3 := fun h => ne (mem_singleton.mp
      (show u ∈ ({t} : Finset D.Gate) by rw [← x.triple];exact (D.at_fork 3).mpr h))
    omega
  exact ⟨⟨j,u,m,v,tip,⟨g,own,y,count⟩,c⟩⟩

end NineStar
end Hex.Honey.World
