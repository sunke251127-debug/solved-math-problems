import RoomPrimitive
import RoomMark

/-! An exact seven-template detector. The board is translated back into the chart of the small template. Only occupied cells within one step are consulted. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

noncomputable def nearby (A U : Finset Pt) := A.filter (NearRoom U)

theorem keep_near (A U : Finset Pt) : SameAround U A (nearby A U) := by
  intro x h
  simp [nearby,h]

def Shows (A X : Finset Pt) :=
  ∃ L ∈ Rooms.forms, ∃ c, ∃ F : Chart c,
    X=L.toFinset.image F.f ∧
    TrialRoom (nearby (A.image F.inverse.f) L.toFinset) L.toFinset

theorem read_template (p : 3≤k) (a : Optimal D.A k) {X : Finset Pt} :
    Shows D.A X ↔ ∃ t : D.Gate, D.room t.val=X := by
  constructor
  · rintro ⟨L,h,c,F,rfl,y⟩
    have f : Optimal (D.A.image F.inverse.f) k := (Congruent.convey ⟨_,F.inverse,rfl⟩ a)
    obtain ⟨M,m⟩ := f.2.1
    let W : World := ⟨_,M,flat_iff_holeFree.mpr f.1,m⟩
    have w : TrialRoom W.A L.toFinset := y.transport (keep_near _ _).flip
    obtain ⟨u,v⟩ := (W.local_end_iff p f).mp (inside_primitive w (all_primitive L h))
    have z : D.A=W.A.image F.f := (F.recover _).symm
    refine ⟨placedGate z u,?_⟩
    change D.room (placement z u.val)=_
    rw [place_room z,v]
  rintro ⟨t,rfl⟩
  obtain ⟨L,h,c,F,q⟩ := D.room_choices p a t
  refine ⟨L,h,c,F,q,?_⟩
  have f : Optimal (D.A.image F.inverse.f) k := (Congruent.convey ⟨_,F.inverse,rfl⟩ a)
  obtain ⟨M,m⟩ := f.2.1
  let W : World := ⟨_,M,flat_iff_holeFree.mpr f.1,m⟩
  have z : W.A=D.A.image F.inverse.f := rfl
  have w := W.try_gate p f (placedGate z t)
  change TrialRoom W.A (W.room (placement z t.val)) at w
  rw [place_room z,q,F.unimage] at w
  exact w.transport (keep_near _ _)

end Grow.Rooms

end Hex.Honey
