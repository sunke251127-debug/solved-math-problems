import NonaSymmetry
import NonaBlock

/-! The three-way condition is intrinsic even after rotations and reflections. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {c : Bool} {F : Chart c} {D E : World} {v w : V} {x y : D.Block}
variable (e : E.A=D.A.image F.f)
include e
variable {k : ℕ}

theorem place_room (x : D.Block) :
    E.room (placement e x)=(D.room x).image F.f := by
  ext p
  constructor
  · intro m
    obtain ⟨h,t⟩ := E.inRoom.mp m
    rw [e] at h
    obtain ⟨u,i,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨u,D.inRoom.mpr ⟨i,?_⟩,rfl⟩
    intro v g
    have w : v ∈ D.U := mem_verts.mpr ⟨_,i,g⟩
    have h' : F.point v ∈ Honey.corners (F.f u) := by
      rw [← F.corners_image]
      exact mem_image_of_mem _ g
    refine D.labelled.mpr ⟨w,(placement e).injective ?_⟩
    exact (place_lab e w).trans (E.labelled.mp (t h')).2
  intro m
  obtain ⟨u,h,rfl⟩ := mem_image.mp m
  obtain ⟨a,b⟩ := D.inRoom.mp h
  refine E.inRoom.mpr ⟨by rw [e];exact mem_image_of_mem _ a,?_⟩
  intro v g
  rw [← F.corners_image] at g
  obtain ⟨v,t,rfl⟩ := mem_image.mp g
  obtain ⟨i,m⟩ := D.labelled.mp (b t)
  exact E.labelled.mpr ⟨place_vertex e i,
    (place_lab e i).symm.trans (congrArg (placement e) m)⟩

noncomputable def placedGate (e : E.A=D.A.image F.f) (t : D.Gate) : E.Gate :=
  ⟨placement e t.val,E.inTops.mpr (place_end e _ (D.gate t))⟩

theorem place_count (hk : 3≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (t : D.Gate) : E.numRegion (placedGate e t)=D.numRegion t := by
  have u := (D.six_cells hk a.2.2.1 a.2.2.2 t).2.1
  have w := (E.six_cells hk b.2.2.1 b.2.2.2 (placedGate e t)).2.1
  change (E.room (placement e t.val)).card=_ at w
  rw [place_room e,card_image_of_injective _ F.inj] at w
  omega

theorem place_fork_bound (hk : 3≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (n : ℕ) : (D.forks n).card≤(E.forks n).card := by
  refine card_le_card_of_injOn (placedGate e) ?_ ?_
  · intro t m
    exact (E.at_fork n).mpr ((place_count e hk a b t).trans ((D.at_fork n).mp m))
  intro t _ u _ h
  exact Subtype.ext ((placement e).injective (congrArg Subtype.val h))

theorem place_forks (hk : 3≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (n : ℕ) : (D.forks n).card=(E.forks n).card :=
  le_antisymm (place_fork_bound e hk a b n) (place_fork_bound (place_inverse e) hk b a n)

end Hex.Honey.World

namespace Hex.Honey
open Finset
set_option autoImplicit false
variable {A B : Finset Pt} {k : ℕ}

theorem Congruent.keeps_triple (h : Congruent A B) (hk : 3≤k) (a : Optimal A k)
    (t : HasTriple A) : HasTriple B := by
  have u := h.convey a
  obtain ⟨D,rfl,z⟩ := t
  obtain ⟨c,F,e⟩ := h
  obtain ⟨M,m⟩ := u.2.1
  let E : World := ⟨B,M,flat_iff_holeFree.mpr u.1,m⟩
  refine ⟨E,rfl,card_pos.mp ?_⟩
  rw [← World.place_forks (D:=D) (E:=E) e hk a u]
  exact card_pos.mpr z

end Hex.Honey
