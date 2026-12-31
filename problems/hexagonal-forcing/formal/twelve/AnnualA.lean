import AnnualWeights

/-! Arithmetic certificate for the coefficient of t^3 divided by the factors (1 - t^w) with weights 1, 1, 1, 1. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

def boardA (n : ℕ) : ℤ :=
  2*(n:ℤ)-3*(n:ℤ)^2+(n:ℤ)^3

def boardA1 (n : ℕ) : ℤ :=
  -3*(n:ℤ)+3*(n:ℤ)^2

def boardA2 (n : ℕ) : ℤ :=
  6*(n:ℤ)

def boardA3 (_n : ℕ) : ℤ :=
  6

theorem boardA3_valid : FitsAt 6 3 [1] 3 boardA3 := by
  apply extend (w:=1) (by decide) (base 6 3 4 (by decide))
  · intro i b
    have e : i=0 := by omega
    rcases e with rfl
    norm_num [ways,totals,boardA3]
  intro n
  unfold boardA3
  ring

theorem boardA2_valid : FitsAt 6 3 [1,1] 2 boardA2 := by
  apply extend (w:=1) (by decide) boardA3_valid
  · intro i b
    have e : i=0 := by omega
    rcases e with rfl
    norm_num [ways,totals,boardA2]
  intro n
  unfold boardA2 boardA3
  push_cast
  ring

theorem boardA1_valid : FitsAt 6 3 [1,1,1] 1 boardA1 := by
  apply extend (w:=1) (by decide) boardA2_valid
  · intro i b
    have e : i=0 := by omega
    rcases e with rfl
    norm_num [ways,totals,boardA1]
  intro n
  unfold boardA1 boardA2
  push_cast
  ring

theorem boardA_valid : FitsAt 6 3 [1,1,1,1] 0 boardA := by
  apply extend (w:=1) (by decide) boardA1_valid
  · intro i b
    have e : i=0 := by omega
    rcases e with rfl
    norm_num [ways,totals,boardA]
  intro n
  unfold boardA boardA1
  push_cast
  ring

theorem boardA_formula (n : ℕ) : 6*ways 3 [1,1,1,1] n=boardA n := boardA_valid n

end Shores.Annual
end Hex.Honey
