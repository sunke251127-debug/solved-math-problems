import AnnualWeights

/-! Arithmetic certificate for the coefficient of t^9 divided by the factors (1 - t^w) with weights 5, 4, 2, 1. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

def boardF (n : ℕ) : ℤ :=
  15+31*(n:ℤ)-18*(n:ℤ)^2+2*(n:ℤ)^3+45*sign n-15*(n:ℤ)*sign n-60*pulse 4 0 n+60*pulse 4 2 n-96*pulse 5 2 n+96*pulse 5 4 n

def boardF1 (n : ℕ) : ℤ :=
  -45-30*(n:ℤ)+30*(n:ℤ)^2-15*sign n+30*(n:ℤ)*sign n+60*pulse 4 0 n+60*pulse 4 1 n-60*pulse 4 2 n-60*pulse 4 3 n

def boardF2 (n : ℕ) : ℤ :=
  360+240*(n:ℤ)+120*sign n

def boardF3 (_n : ℕ) : ℤ :=
  480

theorem boardF3_valid : FitsAt 480 9 [1] 11 boardF3 := by
  apply extend (w:=1) (by decide) (base 480 9 12 (by decide))
  · intro i b
    have e : i=0 := by omega
    rcases e with rfl
    norm_num [ways,totals,boardF3]
  intro n
  unfold boardF3
  ring

theorem boardF2_valid : FitsAt 480 9 [2,1] 9 boardF2 := by
  apply extend (w:=2) (by decide) boardF3_valid
  · intro i b
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl <;> norm_num [ways,totals,boardF2,sign]
  intro n
  unfold boardF2 boardF3
  rw [sign_move]
  push_cast
  ring

theorem boardF1_valid : FitsAt 480 9 [4,2,1] 5 boardF1 := by
  apply extend (w:=4) (by decide) boardF2_valid
  · intro i b
    have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> norm_num [ways,totals,boardF1,sign,pulse]
  intro n
  unfold boardF1 boardF2
  rw [sign_move,
    move n 4 0 0 4 (by omega),
    move n 4 1 1 4 (by omega),
    move n 4 2 2 4 (by omega),
    move n 4 3 3 4 (by omega)]
  push_cast
  ring

theorem boardF_valid : FitsAt 480 9 [5,4,2,1] 0 boardF := by
  apply extend (w:=5) (by decide) boardF1_valid
  · intro i b
    have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl <;> norm_num [ways,totals,boardF,sign,pulse]
  intro n
  unfold boardF boardF1
  rw [sign_move,
    move n 4 0 3 5 (by omega),
    move n 4 2 1 5 (by omega),
    move n 5 2 2 5 (by omega),
    move n 5 4 4 5 (by omega)]
  push_cast
  ring

theorem boardF_formula (n : ℕ) : 480*ways 9 [5,4,2,1] n=boardF n := boardF_valid n

end Shores.Annual
end Hex.Honey
