import AnnualWeights

/-! Arithmetic certificate for the coefficient of t^3 divided by the factors (1 - t^w) with weights 2, 2. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

def boardB (n : ℕ) : ℤ :=
  -1+(n:ℤ)+sign n-(n:ℤ)*sign n

def boardB1 (n : ℕ) : ℤ :=
  2-2*sign n

theorem boardB1_valid : FitsAt 4 3 [2] 2 boardB1 := by
  apply extend (w:=2) (by decide) (base 4 3 4 (by decide))
  · intro i b
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl <;> norm_num [ways,totals,boardB1,sign]
  intro n
  unfold boardB1
  rw [sign_move]
  ring

theorem boardB_valid : FitsAt 4 3 [2,2] 0 boardB := by
  apply extend (w:=2) (by decide) boardB1_valid
  · intro i b
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl <;> norm_num [ways,totals,boardB,sign]
  intro n
  unfold boardB boardB1
  rw [sign_move]
  push_cast
  ring

theorem boardB_formula (n : ℕ) : 4*ways 3 [2,2] n=boardB n := boardB_valid n

end Shores.Annual
end Hex.Honey
