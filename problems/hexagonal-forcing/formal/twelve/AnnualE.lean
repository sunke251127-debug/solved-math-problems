import AnnualWeights

/-! Arithmetic certificate for the coefficient of t^7 divided by the factors (1 - t^w) with weights 5, 3, 2, 1. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

def boardE (n : ℕ) : ℤ :=
  45-12*(n:ℤ)-18*(n:ℤ)^2+4*(n:ℤ)^3-45*sign n+80*pulse 3 1 n-80*pulse 3 2 n-144*pulse 5 1 n+144*pulse 5 2 n

def boardE1 (n : ℕ) : ℤ :=
  -10+120*(n:ℤ)+60*(n:ℤ)^2+90*sign n-80*pulse 3 0 n-80*pulse 3 1 n+160*pulse 3 2 n

def boardE2 (n : ℕ) : ℤ :=
  900+360*(n:ℤ)-180*sign n

def boardE3 (_n : ℕ) : ℤ :=
  720

theorem boardE3_valid : FitsAt 720 7 [1] 10 boardE3 := by
  apply extend (w:=1) (by decide) (base 720 7 11 (by decide))
  · intro i b
    have e : i=0 := by omega
    rcases e with rfl
    norm_num [ways,totals,boardE3]
  intro n
  unfold boardE3
  ring

theorem boardE2_valid : FitsAt 720 7 [2,1] 8 boardE2 := by
  apply extend (w:=2) (by decide) boardE3_valid
  · intro i b
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl <;> norm_num [ways,totals,boardE2,sign]
  intro n
  unfold boardE2 boardE3
  rw [sign_move]
  push_cast
  ring

theorem boardE1_valid : FitsAt 720 7 [3,2,1] 5 boardE1 := by
  apply extend (w:=3) (by decide) boardE2_valid
  · intro i b
    have e : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases e with rfl|rfl|rfl <;> norm_num [ways,totals,boardE1,sign,pulse]
  intro n
  unfold boardE1 boardE2
  rw [sign_move,
    move n 3 0 0 3 (by omega),
    move n 3 1 1 3 (by omega),
    move n 3 2 2 3 (by omega)]
  push_cast
  ring

theorem boardE_valid : FitsAt 720 7 [5,3,2,1] 0 boardE := by
  apply extend (w:=5) (by decide) boardE1_valid
  · intro i b
    have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl <;> norm_num [ways,totals,boardE,sign,pulse]
  intro n
  unfold boardE boardE1
  rw [sign_move,
    move n 3 1 2 5 (by omega),
    move n 3 2 0 5 (by omega),
    move n 5 1 1 5 (by omega),
    move n 5 2 2 5 (by omega)]
  push_cast
  ring

theorem boardE_formula (n : ℕ) : 720*ways 7 [5,3,2,1] n=boardE n := boardE_valid n

end Shores.Annual
end Hex.Honey
