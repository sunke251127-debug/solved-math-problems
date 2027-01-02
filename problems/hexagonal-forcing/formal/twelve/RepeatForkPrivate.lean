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

namespace ForkPrivate

def ordinary : Pairs := [(11,28),(14,27),(16,31),(16,31),(20,27),(23,26),(26,28)]
def special : Pairs := []

theorem columns : Bound (series Round1.hidden) category ordinary special 0 2 := by
  apply bound Round1.table <;> decide +kernel

theorem lower (h : Safe (series Round1.hidden) category d X) : ((7*d+1)/2)≤X.length := by
  have s := columns.dual h
  change 7*d+0*(0*d+(0*d)%2)≤2*X.length at s
  omega

theorem sample0 : Realized (series Round1.hidden) category 1 4 :=
  ⟨[29,37,51,59],rfl,by decide +kernel⟩

theorem sample1 : Realized (series Round1.hidden) category 2 7 :=
  ⟨[7,29,37,51,59,72,81],rfl,by decide +kernel⟩

theorem exact_size (d : ℕ) : Best (series Round1.hidden) category d ((7*d+1)/2) := by
  refine ⟨?_,fun _ => lower⟩
  rw [show ((7*d+1)/2)=7*(d/2)+4*(d%2) by omega]
  exact repeatTwo sample0 sample1

end ForkPrivate

end Books.Sections.Policy.Repetition
end Hex.Honey
