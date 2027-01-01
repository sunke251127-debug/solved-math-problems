import RadialEntry

/-! A seam may carry external loads on both sides at once. Each side sees only the total external load across the seam. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}

theorem add_loads (M N : Loads) : loadSize (M++N)=loadSize M+loadSize N := by
  simp only [loadSize,List.map_append,List.sum_append]

theorem add_charge (U : Finset Pt) (M N : Loads) :
    charge U (M++N)=charge U M+charge U N := by
  induction M with
  | nil => simp [charge]
  | cons b M ih =>
    rcases b with ⟨p,n⟩
    simp only [List.cons_append,charge,ih,add_assoc]

theorem mixed_bank (b : Dock A B o) (a : Good (A ∪ B)) (h : X ∈ away A o)
    (s : OnBoard A M) (u : OnBoard B N) :
    panel (A ∪ B) X (M++N)=panel A X ((o,B.card-1+loadSize N)::M) := by
  obtain ⟨v,r⟩ := mem_filter.mp h
  apply panel_congr (b.close (inside v) r)
  intro p i
  rw [b.adjust a h i,add_charge,equal_charge s (basin_members b a h i).1,
    outside_charge u (basin_members b a h i).2,charge]
  split <;> omega

theorem banks (b : Dock A B o) (a : Good (A ∪ B)) (s : OnBoard A M) (u : OnBoard B N)
    (t : Gauge) :
    bank (A ∪ B) o (M++N) t=
      bank A o ((o,B.card-1+loadSize N)::M) t+
      bank B o ((o,A.card-1+loadSize M)::N) t := by
  obtain ⟨e,d⟩ := b.split a
  unfold bank
  rw [e,sum_union d]
  congr 1
  · exact sum_congr rfl fun _ i => by rw [mixed_bank b a i s u]
  rw [union_comm] at a ⊢
  refine sum_congr rfl fun X i => congrArg t ?_
  rw [← mixed_bank b.swap a i u s]
  exact panel_congr rfl (fun _ _ => by rw [add_charge,add_charge,add_comm (charge _ M)])

def convey (f : Pt → Pt) (M : Loads) : Loads := M.map fun b => (f b.1,b.2)

theorem move_size (f : Pt → Pt) (M : Loads) :
    loadSize (convey f M)=loadSize M := by
  rw [loadSize,convey,List.map_map]
  rfl

variable {c : Bool} (F : Chart c)

theorem move_charge (U : Finset Pt) (M : Loads) :
    charge (U.image F.f) (convey F.f M)=charge U M := by
  induction M with
  | nil => rfl
  | cons b M ih =>
    rcases b with ⟨p,n⟩
    simp only [convey,List.map_cons,charge,in_image_iff] at ih ⊢
    rw [ih]

theorem bank_image (A : Finset Pt) (o : Pt) (M : Loads) (t : Gauge) :
    bank (A.image F.f) (F.f o) (convey F.f M) t=bank A o M t := by
  have inj : Function.Injective (fun X : Finset Pt => X.image F.f) := by
    intro U V h
    have a := congrArg (fun X : Finset Pt => X.image F.inverse.f) h
    simpa only [F.unimage] using a
  rw [bank,bank,carry_away,sum_image inj.injOn]
  refine sum_congr rfl fun X _ => congrArg t ?_
  apply Multiset.ext.mpr
  intro m
  rw [panel,panel,spots_image,count_map,count_map,sum_image F.inj.injOn]
  refine sum_congr rfl fun p _ => ?_
  rw [carry_basin,card_image_of_injective _ F.inj,move_charge]

end Radial
end Hex.Honey
