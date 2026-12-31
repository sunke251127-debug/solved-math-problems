import AnnualWeights

/-! Arithmetic certificate for the coefficient of t^4 divided by the factors (1 - t^w) with weights 2, 2, 1, 1, 1. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

def boardC (n : ℕ) : ℤ :=
  3+10*(n:ℤ)-8*(n:ℤ)^2-4*(n:ℤ)^3+2*(n:ℤ)^4-3*sign n+6*(n:ℤ)*sign n

def boardC1 (n : ℕ) : ℤ :=
  -12-16*(n:ℤ)+24*(n:ℤ)^2+16*(n:ℤ)^3+12*sign n

def boardC2 (n : ℕ) : ℤ :=
  192+288*(n:ℤ)+96*(n:ℤ)^2

def boardC3 (n : ℕ) : ℤ :=
  384+192*(n:ℤ)

def boardC4 (_n : ℕ) : ℤ :=
  192

theorem boardC4_valid : FitsAt 192 4 [1] 6 boardC4 := by
  apply extend (w:=1) (by decide) (base 192 4 7 (by decide))
  · intro i b
    have e : i=0 := by omega
    rcases e with rfl
    norm_num [ways,totals,boardC4]
  intro n
  unfold boardC4
  ring

theorem boardC3_valid : FitsAt 192 4 [1,1] 5 boardC3 := by
  apply extend (w:=1) (by decide) boardC4_valid
  · intro i b
    have e : i=0 := by omega
    rcases e with rfl
    norm_num [ways,totals,boardC3]
  intro n
  unfold boardC3 boardC4
  push_cast
  ring

theorem boardC2_valid : FitsAt 192 4 [1,1,1] 4 boardC2 := by
  apply extend (w:=1) (by decide) boardC3_valid
  · intro i b
    have e : i=0 := by omega
    rcases e with rfl
    norm_num [ways,totals,boardC2]
  intro n
  unfold boardC2 boardC3
  push_cast
  ring

theorem boardC1_valid : FitsAt 192 4 [2,1,1,1] 2 boardC1 := by
  apply extend (w:=2) (by decide) boardC2_valid
  · intro i b
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl <;> norm_num [ways,totals,boardC1,sign]
  intro n
  unfold boardC1 boardC2
  rw [sign_move]
  push_cast
  ring

theorem boardC_valid : FitsAt 192 4 [2,2,1,1,1] 0 boardC := by
  apply extend (w:=2) (by decide) boardC1_valid
  · intro i b
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl <;> norm_num [ways,totals,boardC,sign]
  intro n
  unfold boardC boardC1
  rw [sign_move]
  push_cast
  ring

theorem boardC_formula (n : ℕ) : 192*ways 4 [2,2,1,1,1] n=boardC n := boardC_valid n

end Shores.Annual
end Hex.Honey
