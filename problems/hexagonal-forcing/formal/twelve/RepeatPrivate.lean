import RepeatDual
import PollenData1

/-! Minimum fixed distance on the original directed counts. Stored pairs use zero-based row numbers. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 42000000

namespace Books.Sections.Policy.Repetition
open Pollen
variable {a : Survey} {g : ℕ → ℕ} {i j k m n d r u v : ℕ} {X Y : List ℕ} {C : List Column}

namespace Private

def ordinary : Pairs := [(2,7),(3,16),(11,25),(12,28),(11,29),(4,7),(16,22),(10,30)]
def special : Pairs := []

theorem columns : Bound (series Round1.hidden) id ordinary special 0 1 := by
  apply bound Round1.table <;> decide +kernel

theorem lower (h : Safe (series Round1.hidden) id d X) : (8*d)≤X.length := by
  have s := columns.dual h
  change 8*d+0*(0*d+(0*d)%2)≤1*X.length at s
  omega

theorem sample0 : Realized (series Round1.hidden) id 1 8 :=
  ⟨[24,37,42,55,59,68,72,81],rfl,by decide +kernel⟩

theorem exact_size (d : ℕ) : Best (series Round1.hidden) id d (8*d) := by
  refine ⟨?_,fun _ => lower⟩
  exact repeatOne sample0

end Private

end Books.Sections.Policy.Repetition
end Hex.Honey
