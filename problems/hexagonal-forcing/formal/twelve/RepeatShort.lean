import RepeatDual
import PollenData2

/-! Minimum fixed distance on the original directed counts. Stored pairs use zero-based row numbers. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 42000000

namespace Books.Sections.Policy.Repetition
open Pollen
variable {a : Survey} {g : ℕ → ℕ} {i j k m n d r u v : ℕ} {X Y : List ℕ} {C : List Column}

namespace Short

def ordinary : Pairs := [(11,28),(11,28),(13,26),(13,26),(16,22),(10,30),(14,27),(14,27),(24,30)]
def special : Pairs := [(2,4),(7,15),(13,16)]

theorem columns : Bound (series Round2.hidden) id ordinary special 1 2 := by
  apply bound Round2.table <;> decide +kernel

theorem lower (h : Safe (series Round2.hidden) id d X) : (6*d+d%2)≤X.length := by
  have s := columns.dual h
  change 9*d+1*(3*d+(3*d)%2)≤2*X.length at s
  rw [Nat.mul_mod 3 d 2, show 3%2=1 by decide, one_mul (d%2), Nat.mod_mod] at s
  rcases Nat.mod_two_eq_zero_or_one d with e | e <;> rw [e] at s ⊢ <;> omega

theorem sample0 : Realized (series Round2.hidden) id 1 7 :=
  ⟨[2,7,29,42,51,64,68],rfl,by decide +kernel⟩

theorem sample1 : Realized (series Round2.hidden) id 2 12 :=
  ⟨[2,7,16,24,29,33,37,42,51,51,64,68],rfl,by decide +kernel⟩

theorem exact_size (d : ℕ) : Best (series Round2.hidden) id d (6*d+d%2) := by
  refine ⟨?_,fun _ => lower⟩
  rw [show (6*d+d%2)=12*(d/2)+7*(d%2) by omega]
  exact repeatTwo sample0 sample1

end Short

end Books.Sections.Policy.Repetition
end Hex.Honey
