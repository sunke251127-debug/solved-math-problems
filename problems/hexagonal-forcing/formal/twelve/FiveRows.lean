import FiveScale

/-! Count the nonnegative pairs (i,j) with 3i+2j at most m, including the empty third summand. The recursion removes one length-three contribution. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

def line (m : ℕ) : Finset (ℕ×ℕ) :=
  (range (m/2+1)).image (fun y => (0,y))

def advance (p : ℕ×ℕ) := (p.1+1,p.2)

def rows : ℕ → Finset (ℕ×ℕ)
  | 0 => line 0
  | 1 => line 1
  | 2 => line 2
  | m+3 => line (m+3) ∪ (rows m).image advance

theorem line_in : (x,y) ∈ line m ↔ x=0 ∧ 2*y≤m := by
  simp [line]
  omega

theorem line_card (m : ℕ) : (line m).card=m/2+1 := by
  rw [line,card_image_of_injective,card_range]
  intro u v h
  exact congrArg Prod.snd h

theorem advance_in {S : Finset (ℕ×ℕ)} :
    (x,y) ∈ S.image advance ↔ 0<x ∧ (x-1,y) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,z,g⟩ := mem_image.mp h
    simp only [advance,Prod.mk.injEq] at g
    rcases g with ⟨rfl,rfl⟩
    simp [z]
  rintro ⟨a,b⟩
  exact mem_image.mpr ⟨_,b,Prod.ext (by simp [advance];omega) rfl⟩

theorem rows_in (m x y : ℕ) : (x,y) ∈ rows m ↔ 3*x+2*y≤m := by
  match m with
  | 0 | 1 | 2 => rw [rows,line_in];omega
  | m+3 =>
    rw [rows,mem_union,line_in,advance_in,rows_in m]
    omega

theorem rows_add (m : ℕ) : (rows (m+3)).card=(rows m).card+(m+3)/2+1 := by
  have g : Disjoint (line (m+3)) ((rows m).image advance) := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ b c
    have := (line_in.mp b).1
    have := (advance_in.mp c).1
    omega
  have inj : Function.Injective advance := by
    rintro ⟨x,y⟩ ⟨u,v⟩ e
    simpa [advance] using e
  rw [rows,card_union_of_disjoint g,card_image_of_injective _ inj,line_card]
  omega

end Shores.Five
end Hex.Honey
