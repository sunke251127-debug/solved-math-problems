import ShorePages

/-! Check a large panel exchange as a concatenation of independent pairs of shorter lists. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow
variable {L R M N : List Panel}

def SwapRows (g : Pose) (L R : List Panel) := mirrorSide g L R ∧ mirrorSide g R L

theorem mirrorSide.append (x : mirrorSide g L R) (y : mirrorSide g M N) :
    mirrorSide g (L++M) (R++N) := by
  intro p i
  rcases List.mem_append.mp i with v|v
  · obtain ⟨q,b,r⟩ := x p v
    exact ⟨q,List.mem_append.mpr (.inl b),r⟩
  obtain ⟨q,b,r⟩ := y p v
  exact ⟨q,List.mem_append.mpr (.inr b),r⟩

theorem SwapRows.append (x : SwapRows g L R) (y : SwapRows g M N) :
    SwapRows g (L++M) (R++N) := ⟨x.1.append y.1,x.2.append y.2⟩

end Grow

end Hex.Honey
