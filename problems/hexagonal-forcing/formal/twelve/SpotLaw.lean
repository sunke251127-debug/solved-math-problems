import SpotReach
import RoomLaw

/-! Matching-free classification from seven masks, with exact order restrictions. The moment of just the contacting cells already separates the seven masks. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {X P : Finset Pt} {u v : Piece}

theorem spot_marks : patterns.map (fun u => mark2 u.2)=[0,14,8,18,78,64,70] := by
  decide +kernel

theorem spot_simple : (patterns.map (fun u => mark2 u.2)).Nodup := by
  rw [spot_marks]
  decide +kernel

theorem visible_label (h : WindowAt A X u) :
    mark2 u.1=inertia X ∧ mark2 u.2=inertia (spots A X) := by
  obtain ⟨_,c,F,y,r⟩ := h
  exact ⟨Congruent.invariant ⟨c,F,y⟩,Congruent.invariant ⟨c,F,r⟩⟩

theorem literal_iff (hk : 2≤k) (a : Optimal D.A k) :
    (∃! u, u ∈ patterns ∧ WindowAt D.A X u) ↔ ∃ t : D.Gate, D.room t.val=X := by
  constructor
  · rintro ⟨u,⟨h,y⟩,_⟩
    exact detect hk a h y
  rintro ⟨t,rfl⟩
  obtain ⟨u,h,y⟩ := pattern_here hk a t
  refine ⟨u,⟨h,y⟩,fun v g => ?_⟩
  exact List.inj_on_of_nodup_map spot_simple g.1 h
    ((visible_label g.2).2.trans (visible_label y).2.symm)

theorem literal_exists (hk : 2≤k) (h : u ∈ patterns) :
    (∃ A X, Optimal A k ∧ WindowAt A X u) ↔ TerminalRule k (mark2 u.1) := by
  rw [← exact_types]
  constructor
  · rintro ⟨A,X,a,w⟩
    obtain ⟨M,g⟩ := a.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,g⟩
    obtain ⟨z,m⟩ := detect (D:=D) hk a h w
    exact ⟨A,a,D,rfl,z,(congrArg inertia m).trans (visible_label w).1.symm⟩
  rintro ⟨_,a,D,rfl,t,f⟩
  obtain ⟨v,g,w⟩ := pattern_here (D:=D) hk a t
  have y : v=u := List.inj_on_of_nodup_map no_double g h ((visible_label w).1.trans f)
  exact ⟨_,_,a,y ▸ w⟩

theorem spots_size (hk : 2≤k) (a : Optimal D.A k) (t : D.Gate) :
    (spots D.A (D.room t.val)).card=D.numRegion t := by
  have j := (trim_at hk a t).size
  obtain ⟨u,g,_,_,F,q,r⟩ := pattern_here hk a t
  have y : u.1.toFinset.card=2*u.2.toFinset.card :=
    (show ∀ u ∈ patterns, u.1.toFinset.card=2*u.2.toFinset.card by decide +kernel) u g
  rw [r,card_image_of_injective _ F.inj]
  rw [q,card_image_of_injective _ F.inj] at j
  omega

end Grow.Rooms

end Hex.Honey
