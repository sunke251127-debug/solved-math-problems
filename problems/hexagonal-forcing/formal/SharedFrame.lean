import Relative
import BridgeTable
import LeafCases

/-! An exact common coordinate system for two regions incident to a
four-cell terminal. No condition on the intersection of the two sights. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

open Grow Seat
variable {F : Chart (D.hue t.val)}

theorem trim_optimal (hk : 3 ≤ k) (a : Optimal D.A k) (t : D.Gate) : D.Trim t := by
  have e := D.clean_min a.2.2.1 a.2.2.2
  exact D.trimmed (k:=k) (by omega) (a.2.2.1 ▸ D.firm (witness_iff D.A)) e.2.1 t (e.2.2 t)

theorem other_frame (h : D.Trim t) (m : t ∈ D.split.neighbors i)
    (F : Chart (D.hue t.val)) :
    ∃ s : Seat, tint s.2=true ∧ ∃ G, D.Dock i t G ∧ G.f=F.f ∘ s.pose.map := by
  obtain ⟨G,u⟩ := D.dock_exists (h.small i) m
  obtain ⟨s,c,e|e⟩ := F.relative G
  · exact ⟨s,c,G,u,e⟩
  · exact ⟨s,c,G.swap,u.swap,e⟩

theorem shared_layout (h : D.Trim t) (d : D.numRegion t=2)
    (n : i ≠ j) (m : t ∈ D.split.neighbors i) (r : D.Dock j t F) :
    ∃ L ∈ bridges, D.room t.val=L.room.toFinset.image F.f ∧
      ∃ G, D.Dock i t G ∧ G.f=F.f ∘ L.side.pose.map := by
  obtain ⟨s,c,G,u,e⟩ := D.other_frame h m F
  have z : G.f 0=F.f s.1 := by rw [e,Function.comp_apply,Seat.home]
  let A := (D.room t.val).image F.inverse.f
  have y : A.image F.f=D.room t.val := F.recover _
  have l : Meets A := (F.inverse.hex (flat_iff_holeFree.mp (D.end_flat (D.gate t)))).2.1
  have f : A.card=4 := by
    unfold A
    rw [card_image_of_injective _ F.inverse.inj,h.size,d]
  have w : Balanced A := (F.balanced_image _).mp (y.symm ▸ D.end_balanced (D.gate t))
  have b : F.f s.1 ∈ i.val := z ▸ u.pos
  have v : F.f 0 ∈ j.val := r.pos
  have a : 0 ∉ A := fun g => disjoint_left.mp (D.diff j t) v
    (y ▸ mem_image_of_mem F.f g)
  have a' : s.1 ∉ A := fun g => disjoint_left.mp (D.diff i t) b
    (y ▸ mem_image_of_mem F.f g)
  have p : s.1 ≠ 0 := fun g => n ((regions D.rest).unique_cell b (g.symm ▸ v))
  have q : ¬Adj 0 s.1 := fun g => n ((regions D.rest).unique_adj b v (F.adj g).symm)
  have first : nbr 0 ∩ A=basePair.toFinset := by
    apply image_injective F.inj
    rw [F.image_nbr,y,show (0 : Pt)=(0,0) from rfl,r.pair.two h.slim]
    simp only [basePair,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,image_insert,image_singleton]
  have second : nbr s.1 ∩ A={lo s,hi s} := by
    apply image_injective F.inj
    rw [F.image_nbr,y,← z,show (0 : Pt)=(0,0) from rfl,u.pair.two h.slim,image_insert,image_singleton,e,
      Function.comp_apply,Function.comp_apply,Seat.first_ray,Seat.second_ray]
  obtain ⟨L,g,x,o⟩ := link_complete l f a first w c p q a' second
  obtain ⟨R,jr,t',k'⟩ := lookup_room g
  rw [x,t'] at y
  rw [o,k'] at e
  exact ⟨_,jr,y.symm,_,u,e⟩

end Hex.Honey.World