import RepeatDual
import PollenData0

/-! Minimum fixed distance on the original directed counts. Stored pairs use zero-based row numbers. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 42000000

namespace Books.Sections.Policy.Repetition
open Pollen
variable {a : Survey} {g : ℕ → ℕ} {i j k m n d r u v : ℕ} {X Y : List ℕ} {C : List Column}

namespace Whole

def ordinary : Pairs := [(11,28),(11,28),(11,28),(11,28),(11,28),(11,28),(11,29),(14,28),(14,28),(7,15),(7,15),(13,26),(13,26),(10,30),(10,30),(10,30),(11,31),(14,27),(14,27),(20,27),(20,27),(20,27),(20,27),(24,30),(24,30),(24,30),(24,30),(26,27),(26,27)]
def special : Pairs := [(2,4),(7,15),(13,16)]

theorem columns : Bound (series Round0.hidden) id ordinary special 3 8 := by
  apply bound Round0.table <;> decide +kernel

theorem lower (h : Safe (series Round0.hidden) id d X) : price d≤X.length := by
  have s := columns.dual h
  change 29*d+3*(3*d+(3*d)%2)≤8*X.length at s
  unfold price
  split_ifs <;> omega

theorem sample0 : Realized (series Round0.hidden) id 1 6 :=
  ⟨[2,51,55,64,68,81],rfl,by decide +kernel⟩

theorem sample1 : Realized (series Round0.hidden) id 2 10 :=
  ⟨[2,29,42,51,55,59,64,68,72,81],rfl,by decide +kernel⟩

theorem sample2 : Realized (series Round0.hidden) id 3 15 :=
  ⟨[2,2,24,37,42,51,55,55,59,64,68,68,72,81,81],rfl,by decide +kernel⟩

theorem sample3 : Realized (series Round0.hidden) id 4 19 :=
  ⟨[2,2,24,29,37,42,46,51,55,55,59,59,64,68,68,72,72,81,81],rfl,by decide +kernel⟩

theorem exact_size (d : ℕ) : Best (series Round0.hidden) id d (price d) := by
  refine ⟨?_,fun _ => lower⟩
  exact repeatFour sample0 sample1 sample2 sample3

end Whole

end Books.Sections.Policy.Repetition
end Hex.Honey
