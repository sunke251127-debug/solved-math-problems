import SpotLaw
import SpotOrbit

/-! Possible placements with the neighbouring cell coordinates fixed. The surrounding optimal board may vary. The forcing number is always held fixed. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {X Y P Q : Finset Pt} {c : Bool} {u : Piece}

def Possible (k : ℕ) (P X : Finset Pt) :=
  ∃ D : World, Optimal D.A k ∧ ∃ t : D.Gate, D.room t.val=X ∧ spots D.A X=P

theorem Possible.move (h : Possible k P X) (F : Chart c) :
    Possible k (P.image F.f) (X.image F.f) := by
  obtain ⟨D,a,t,rfl,rfl⟩ := h
  have u : Optimal (D.A.image F.f) k := Congruent.convey ⟨_,F,rfl⟩ a
  obtain ⟨M,b⟩ := u.2.1
  let E : World := ⟨_,M,flat_iff_holeFree.mpr u.1,b⟩
  have e : E.A=D.A.image F.f := rfl
  exact ⟨E,u,placedGate e t,place_room e t.val,spots_image F _ _⟩

theorem canonical (hk : 2≤k) (h : u ∈ patterns) :
    Possible k u.2.toFinset u.1.toFinset ↔ TerminalRule k (mark2 u.1) := by
  rw [← exact_types]
  constructor
  · rintro ⟨D,a,t,z,_⟩
    exact ⟨_,a,D,rfl,t,congrArg inertia z⟩
  intro q
  obtain ⟨A,Y,a,r⟩ := (literal_exists hk h).mpr (exact_types.mp q)
  obtain ⟨M,b⟩ := a.2.1
  let D : World := ⟨_,M,flat_iff_holeFree.mpr a.1,b⟩
  obtain ⟨t,w⟩ := detect (D:=D) hk a h r
  obtain ⟨_,_,F,e,p⟩ := r
  have o : Possible k (u.2.toFinset.image F.f) Y := ⟨D,a,t,w,p⟩
  have l := o.move F.inverse
  rw [e,F.unimage,F.unimage] at l
  exact l

theorem choices_iff (hk : 2≤k) (h : u ∈ patterns)
    (e : TerminalRule k (mark2 u.1)) :
    Possible k u.2.toFinset X ↔ X ∈ copies u := by
  rw [normalized h]
  constructor
  · rintro ⟨D,a,t,rfl,p⟩
    obtain ⟨v,d,g⟩ := pattern_here hk a t
    have y : mark2 v.2=mark2 u.2 := by
      have l := (visible_label g).2
      rw [p] at l
      exact l
    have i : v=u := List.inj_on_of_nodup_map spot_simple d h y
    subst v
    obtain ⟨_,c,F,s,z⟩ := g
    exact ⟨c,F,s.symm,z.symm.trans p⟩
  rintro ⟨_,F,rfl,q⟩
  have o := ((canonical hk h).mpr e).move F
  rwa [q] at o

theorem read_contacts (hk : 2≤k) (p : Possible k P X) :
    ∃ u ∈ patterns, TerminalRule k (mark2 u.1) ∧ Congruent u.2.toFinset P := by
  obtain ⟨D,a,t,rfl,rfl⟩ := p
  obtain ⟨u,d,g⟩ := pattern_here hk a t
  have l := (literal_exists hk d).mp ⟨_,_,a,g⟩
  obtain ⟨_,c,F,_,z⟩ := g
  exact ⟨_,d,l,c,F,z⟩

end Grow.Rooms

end Hex.Honey
