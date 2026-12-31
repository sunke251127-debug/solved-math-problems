import RepeatDual
import PollenData3

/-! Minimum fixed distance on the original directed counts. Stored pairs use zero-based row numbers. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 42000000

namespace Books.Sections.Policy.Repetition
open Pollen
variable {a : Survey} {g : ℕ → ℕ} {i j k m n d r u v : ℕ} {X Y : List ℕ} {C : List Column}

namespace ForkSevere

def ordinary : Pairs := [(13,26),(14,27),(26,28),(29,31)]
def special : Pairs := []

theorem columns : Bound (series Round3.hidden) category ordinary special 0 1 := by
  apply bound Round3.table <;> decide +kernel

theorem lower (h : Safe (series Round3.hidden) category d X) : (4*d)≤X.length := by
  have s := columns.dual h
  change 4*d+0*(0*d+(0*d)%2)≤1*X.length at s
  omega

theorem sample0 : Realized (series Round3.hidden) category 1 4 :=
  ⟨[24,37,51,64],rfl,by decide +kernel⟩

theorem exact_size (d : ℕ) : Best (series Round3.hidden) category d (4*d) := by
  refine ⟨?_,fun _ => lower⟩
  exact repeatOne sample0

end ForkSevere

end Books.Sections.Policy.Repetition
end Hex.Honey
