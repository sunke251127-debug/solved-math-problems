import CombWall0
import CombWall1
import CombWall2
import TwigReserve

/-! Five expanding combs coexist, with no empty lead-in required. The depth of each region is independent. -/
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

def siding (g : Pose) (n : ℕ) : Bay := ⟨g,wedge g 1 n⟩

open RookFive

def fiveZones (a b c d e : ℕ) :=
  [siding g0 a,siding g1 b,siding g2 c,siding g3 d,siding g4 e]

theorem five_grid (a b c d e : ℕ) : Grid base.toFinset (fiveZones a b c d e) := by
  constructor
  · intro s u
    simp only [fiveZones,List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl|rfl|rfl
    · exact wall0.clear a
    · exact wall1.clear b
    · exact wall2.clear c
    · exact wall3.clear d
    exact wall4.clear e
  simp only [fiveZones,List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,
    IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨⟨sep0_1.clear a b,sep0_2.clear a c,sep0_3.clear a d,sep0_4.clear a e⟩,
    ⟨sep1_2.clear b c,sep1_3.clear b d,sep1_4.clear b e⟩,
    ⟨sep2_3.clear c d,sep2_4.clear c e⟩,⟨sep3_4.clear d e,trivial,.nil⟩⟩

end Radial
end Hex.Honey
