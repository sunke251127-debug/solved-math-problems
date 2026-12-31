import Fit3s0v0
import Fit3s0v2
import Fit3s0v4
import Fit3s0v6
import Fit3s1v0
import Fit3s1v2
import Fit3s1v4
import Fit3s1v6
import Fit3s2v0
import Fit3s2v2
import Fit3s2v4
import Fit3s2v6
import Fit3s3v0
import Fit3s3v2
import Fit3s3v4
import Fit3s3v6
import FitWindow

/-! No optimal 22-cell system embeds as a cell subset of any optimal 31-cell system. Consequently every three-minimum window is an entire clip. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {c : Bool} {F : Chart c}


open Grow

theorem no_nest (A B : Finset Pt) (a : Optimal A 3) (b : Optimal B 4) : ¬ A ⊆ B := by
  obtain ⟨D,d,x⟩ := coverage3 remaining3 a
  obtain ⟨E,e,y⟩ := coverage4 remaining4 b
  apply NoSlot.outside _ x y
  simp only [bests3,bests4,List.mem_cons,List.not_mem_nil,or_false] at d e
  rcases d with rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_slot0in0
  · exact no_slot0in1
  · exact no_slot0in2
  · exact no_slot0in3
  · exact no_slot0in4
  · exact no_slot0in5
  · exact no_slot0in6
  · exact no_slot0in7
  · exact no_slot1in0
  · exact no_slot1in1
  · exact no_slot1in2
  · exact no_slot1in3
  · exact no_slot1in4
  · exact no_slot1in5
  · exact no_slot1in6
  · exact no_slot1in7
  · exact no_slot2in0
  · exact no_slot2in1
  · exact no_slot2in2
  · exact no_slot2in3
  · exact no_slot2in4
  · exact no_slot2in5
  · exact no_slot2in6
  · exact no_slot2in7
  · exact no_slot3in0
  · exact no_slot3in1
  · exact no_slot3in2
  · exact no_slot3in3
  · exact no_slot3in4
  · exact no_slot3in5
  · exact no_slot3in6
  · exact no_slot3in7

theorem World.three_is_clip {D E : World} {n : ℕ} (m : 0<n) (a : Optimal D.A (4*n+4))
    (b : Optimal E.A 3) (z : StateWindow E.patch D.patch) : ∃ i : D.Area, D.clip i=E.A :=
  D.exact_three m a b z no_nest

end Hex.Honey
