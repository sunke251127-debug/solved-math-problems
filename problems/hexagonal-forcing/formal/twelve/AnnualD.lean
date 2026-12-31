import AnnualWeights

/-! Arithmetic certificate for the coefficient of t^4 divided by the factors (1 - t^w) with weights 4, 2, 1. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

def boardD (n : ℕ) : ℤ :=
  -3-2*(n:ℤ)+2*(n:ℤ)^2-sign n+2*(n:ℤ)*sign n+4*pulse 4 0 n+4*pulse 4 1 n-4*pulse 4 2 n-4*pulse 4 3 n

def boardD1 (n : ℕ) : ℤ :=
  24+16*(n:ℤ)+8*sign n

def boardD2 (_n : ℕ) : ℤ :=
  32

theorem boardD2_valid : FitsAt 32 4 [1] 6 boardD2 := by
  apply extend (w:=1) (by decide) (base 32 4 7 (by decide))
  · intro i b
    have e : i=0 := by omega
    rcases e with rfl
    norm_num [ways,totals,boardD2]
  intro n
  unfold boardD2
  ring

theorem boardD1_valid : FitsAt 32 4 [2,1] 4 boardD1 := by
  apply extend (w:=2) (by decide) boardD2_valid
  · intro i b
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl <;> norm_num [ways,totals,boardD1,sign]
  intro n
  unfold boardD1 boardD2
  rw [sign_move]
  push_cast
  ring

theorem boardD_valid : FitsAt 32 4 [4,2,1] 0 boardD := by
  apply extend (w:=4) (by decide) boardD1_valid
  · intro i b
    have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> norm_num [ways,totals,boardD,sign,pulse]
  intro n
  unfold boardD boardD1
  rw [sign_move,
    move n 4 0 0 4 (by omega),
    move n 4 1 1 4 (by omega),
    move n 4 2 2 4 (by omega),
    move n 4 3 3 4 (by omega)]
  push_cast
  ring

theorem boardD_formula (n : ℕ) : 32*ways 4 [4,2,1] n=boardD n := boardD_valid n

end Shores.Annual
end Hex.Honey
