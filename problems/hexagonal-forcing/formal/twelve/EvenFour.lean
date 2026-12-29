import EvenLines
import SmallTurns

/-! At order four any colour-preserving reflection comes with a half-turn. The two one-mirror types therefore have different starting orders. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow RangeProof
set_option maxHeartbeats 9000000

theorem no_single_even_four (a : Optimal A 4) (p : SingleAxis false A) : False := by
  obtain ⟨i,v,_⟩ := (catalogue4.2.2 _).mp a
  rcases (by decide : ∀ j : Fin 8, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7) i
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p.1.1 (v.take_half ⟨⟨(14,8),3,false⟩,⟨rfl,rfl⟩,by decide +kernel⟩)
  · have m : Bounds best4_1.toFinset 2 10 2 12 10 16 := by
      unfold Bounds Ends
      decide +kernel
    exact m.no_even (by decide +kernel) (by decide +kernel) (by decide +kernel) (v.symm.take_axis p.2)
  · exact p.1.1 (v.take_half ⟨⟨(10,14),3,false⟩,⟨rfl,rfl⟩,by decide +kernel⟩)
  · exact p.1.1 (v.take_half ⟨⟨(10,14),3,false⟩,⟨rfl,rfl⟩,by decide +kernel⟩)
  · have m : Bounds best4_4.toFinset 2 9 2 12 9 16 := by
      unfold Bounds Ends
      decide +kernel
    exact m.no_even (by decide +kernel) (by decide +kernel) (by decide +kernel) (v.symm.take_axis p.2)
  · exact p.1.1 (v.take_half ⟨⟨(12,14),3,false⟩,⟨rfl,rfl⟩,by decide +kernel⟩)
  · have m : Bounds best4_6.toFinset 2 8 2 11 7 16 := by
      unfold Bounds Ends
      decide +kernel
    exact m.no_even (by decide +kernel) (by decide +kernel) (by decide +kernel) (v.symm.take_axis p.2)
  · have m : Bounds best4_7.toFinset 2 10 2 10 8 16 := by
      unfold Bounds Ends
      decide +kernel
    exact m.no_even (by decide +kernel) (by decide +kernel) (by decide +kernel) (v.symm.take_axis p.2)

end Hex.Honey
