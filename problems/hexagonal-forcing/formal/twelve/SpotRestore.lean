import SpotCarry

/-! Given a feasible contact set in fixed lattice coordinates, count the possible terminal footprints, keeping the order fixed as well. For three contacts the footprint is unique even across different optimal boards. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {X Y P Q : Finset Pt} {c : Bool}

theorem feasible_iff (hk : 2≤k) :
    (∃ X, Possible k P X) ↔
      ∃ u ∈ patterns, TerminalRule k (mark2 u.1) ∧ Congruent u.2.toFinset P := by
  constructor
  · rintro ⟨_,v⟩
    exact read_contacts hk v
  rintro ⟨u,h,r,_,F,rfl⟩
  exact ⟨_,((canonical hk h).mpr r).move F⟩

theorem exact_ambiguity (hk : 2≤k) (f : ∃ X, Possible k P X) :
    ∃ C : Finset (Finset Pt), C.card=ambiguity P.card ∧ ∀ X, X ∈ C ↔ Possible k P X := by
  obtain ⟨u,h,r,_,F,rfl⟩ := (feasible_iff hk).mp f
  let lift := fun X : Finset Pt => X.image F.f
  have i : Function.Injective lift := by
    intro X Y d
    have e := congrArg (fun V : Finset Pt => V.image F.inverse.f) d
    simp only [lift,F.unimage] at e
    exact e
  refine ⟨(copies u).image lift,?_,fun X => ?_⟩
  · rw [card_image_of_injective _ i,card_image_of_injective _ F.inj,multiplicity u h]
  constructor
  · intro m
    obtain ⟨Y,j,rfl⟩ := mem_image.mp m
    exact ((choices_iff hk h r).mpr j).move F
  intro m
  have q := m.move F.inverse
  rw [F.unimage] at q
  exact mem_image.mpr ⟨_,(choices_iff hk h r).mp q,F.recover _⟩

theorem three_restore (hk : 2≤k) (n : P.card=3)
    (a : Possible k P X) (b : Possible k P Y) : X=Y := by
  obtain ⟨C,d,r⟩ := exact_ambiguity hk ⟨_,a⟩
  rw [n] at d
  exact card_le_one.mp (show C.card≤1 by rw [d];decide) _ ((r X).mpr a) _ ((r Y).mpr b)

end Grow.Rooms

end Hex.Honey
