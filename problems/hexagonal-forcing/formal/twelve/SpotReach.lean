import RoomWindow
import SpotMap
import SpotCert

/-! A placement specifies all occupied neighbours, including the requirement that the other cells of the halo are vacant. The converse is a literal one-step recognition test. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {X P : Finset Pt} {u : Piece}

def WindowAt (A X : Finset Pt) (u : Piece) :=
  X ⊆ A ∧ ∃ c, ∃ F : Chart c, X=u.1.toFinset.image F.f ∧
    spots A X=u.2.toFinset.image F.f

theorem pattern_here (hk : 2≤k) (a : Optimal D.A k) (t : D.Gate) :
    ∃ u ∈ patterns, WindowAt D.A (D.room t.val) u := by
  obtain ⟨u,g,_,F,q⟩ := by_pattern hk a t
  have h : Optimal (D.A.image F.inverse.f) k := Congruent.convey ⟨_,F.inverse,rfl⟩ a
  obtain ⟨M,b⟩ := h.2.1
  let E : World := ⟨_,M,flat_iff_holeFree.mpr h.1,b⟩
  have e : E.A=D.A.image F.inverse.f := rfl
  have w : E.room (placedGate e t).val=u.1.toFinset := by
    change E.room (placement e t.val)=_
    rw [place_room e,q,F.unimage]
  obtain ⟨v,_,y,r⟩ := spots_exact (trim_at hk h (placedGate e t)) g w
  refine ⟨u,g,D.room_sub _,_,F.comp v.chart,?_,?_⟩
  · change D.room t.val=u.1.toFinset.image (F.f ∘ v.chart.f)
    rw [← image_image,funext v.action,← y,q]
  have o : D.A=E.A.image F.f := (F.recover _).symm
  change spots D.A (D.room t.val)=u.2.toFinset.image (F.f ∘ v.chart.f)
  rw [← image_image,funext v.action,q,o,spots_image,r]

theorem same_board (s : X ⊆ A) (e : spots A X=P) : insideWindow A (X ∪ P) X := by
  rw [← e]
  refine ⟨union_subset s inter_subset_left,?_⟩
  rintro p y ⟨q,m,t⟩
  by_cases v : p ∈ X
  · exact mem_union_left _ v
  have d : Adj p q := t.resolve_left (fun r => v (r.symm ▸ m))
  exact mem_union_right _ (mem_inter.mpr ⟨y,in_halo.mpr ⟨⟨_,m,d.symm⟩,v⟩⟩)

theorem detect (hk : 2≤k) (a : Optimal D.A k) (g : u ∈ patterns)
    (t : WindowAt D.A X u) : ∃ z : D.Gate, D.room z.val=X := by
  obtain ⟨s,_,F,rfl,o⟩ := t
  have h : Optimal (D.A.image F.inverse.f) k := Congruent.convey ⟨_,F.inverse,rfl⟩ a
  obtain ⟨M,b⟩ := h.2.1
  let E : World := ⟨_,M,flat_iff_holeFree.mpr h.1,b⟩
  have y : u.1.toFinset ⊆ E.A := by
    have d := image_subset_image (f:=F.inverse.f) s
    rw [F.unimage] at d
    exact d
  have f : spots E.A u.1.toFinset=u.2.toFinset := by
    have m := congrArg (fun v => v.image F.inverse.f) o
    dsimp only at m
    rw [← spots_image,F.unimage,F.unimage] at m
    exact m
  obtain ⟨z,q⟩ := gate_from_cert (D:=E)
    (to_board (same_board y f) (all_fit u g).1) (size_cases hk h)
  have j : D.A=E.A.image F.f := (F.recover _).symm
  refine ⟨placedGate j z,?_⟩
  change D.room (placement j z.val)=_
  rw [place_room j,q]

end Grow.Rooms

end Hex.Honey
