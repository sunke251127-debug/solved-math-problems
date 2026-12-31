import DuoSigns
import NonaCrown
import TrineCore

/-! The order-ten tree selected by a negative incidence. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable (D : World) {i j r h : D.Area} {t u v : D.Gate} {k : ℕ}

structure TenStar (r i : D.Area) (t : D.Gate) : Prop where
  crown : D.SmallCrown r t 10
  loss : (i,t) ∈ D.losses
  pos : 0<(D.figures r).D
  triple : D.forks 3={t}
  hub : i ∈ D.hubs
  three : (D.joint i).card=3
  others : ∀ j, j≠i → (D.joint j).card=1
  leaf : ∀ j, j≠i → j≠r → D.StandardSix j

theorem ten_star (a : Optimal D.A 10) (e : (i,t) ∈ D.losses) :
    ∃ r, D.TenStar r i t := by
  obtain ⟨r,x,y,h,u,_,q,f,d⟩ := D.ten_negative_tree trine_tables a e
  have w := (D.loss_arity (by decide) a e).1
  have p : 0<(D.figures r).D := by omega
  exact ⟨r,⟨by decide,a,x,D.root_near (by decide) a p w,(D.at_fork 3).mp w⟩,
    e,p,u,by rw [h];simp,q,f,d⟩

namespace TenStar
variable {D} (z : D.TenStar r i t)
include z

theorem apart : i≠r := by
  intro e
  exact z.pos.ne' (D.atHub.mp (e ▸ z.hub)).2

theorem inside : t ∈ D.split.neighbors i :=
  D.at_area.mp (D.loss_iff.mp z.loss).1

theorem shared : t ∈ D.joint i :=
  D.at_joint.mpr ⟨z.inside,by rw [z.crown.arity];decide⟩

theorem make_arm (m : u ∈ D.joint i) (n : u ≠ t) :
    ∃ x : D.NineArm t i, x.post=u := by
  obtain ⟨j,g,b⟩ := D.pair_regions m
  have h := (D.at_joint.mp m).1
  have nr : j≠r := by
    intro e
    exact n (D.shared_gate g (e.symm ▸ (D.at_joint.mp z.crown.linked).1) z.inside
      (D.at_joint.mp b).1 h)
  have s : D.joint j={u} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr b)
    rw [z.others _ g,card_singleton]
  have count : D.numRegion u=2 := by
    have := (D.at_joint.mp m).2
    have a := z.crown.best
    have := (D.six_cells (by decide) a.2.2.1 a.2.2.2 u).1
    have h : D.numRegion u≠3 := fun h => n (mem_singleton.mp
      (show u ∈ ({t} : Finset D.Gate) by rw [← z.triple];exact (D.at_fork 3).mpr h))
    omega
  exact ⟨⟨j,u,z.inside,z.hub,z.leaf j g nr,⟨g,s,m,count⟩,
    (D.loss_pair_hue trine_tables (by decide) z.crown.best z.loss z.three m n).2⟩,rfl⟩

theorem two_arms : ∃ x y : D.NineArm t i, x.post ≠ y.post := by
  have c : 1<((D.joint i).erase t).card := by
    rw [card_erase_of_mem z.shared,z.three]
    decide
  obtain ⟨u,a,v,b,n⟩ := one_lt_card.mp c
  obtain ⟨j,m⟩ := mem_erase.mp a
  obtain ⟨k,l⟩ := mem_erase.mp b
  obtain ⟨x,f⟩ := z.make_arm m j
  obtain ⟨y,g⟩ := z.make_arm l k
  exact ⟨x,y,by rwa [f,g]⟩

theorem last_side :
    ∃ j, j≠r ∧ j≠i ∧ t ∈ D.split.neighbors j ∧ D.joint j={t} ∧ D.StandardSix j := by
  have c : ¬ D.adjacentAreas t ⊆ {r,i} := by
    intro h
    have e := card_le_card h
    rw [D.area_card,z.crown.arity] at e
    have q := card_insert_le r ({i} : Finset D.Area)
    rw [card_singleton] at q
    omega
  obtain ⟨j,m,d⟩ := not_subset.mp c
  rw [mem_insert,mem_singleton,not_or] at d
  have a := D.at_area.mp m
  refine ⟨j,d.1,d.2,a,?_,z.leaf j d.2 d.1⟩
  symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (D.at_joint.mpr ⟨a,by rw [z.crown.arity];decide⟩))
  rw [z.others _ d.2,card_singleton]

end TenStar
end Hex.Honey.World
