import AnnualA
import AnnualB
import AnnualC
import AnnualD
import AnnualE
import AnnualF

/-! Closed polynomials for twice the number of groupings and twice the number of reduced records at k = 4n+2. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

def grouped (n : ℕ) : ℤ :=
  (n:ℤ)*(3*(n:ℤ)-1) + ways 3 [1,1,1,1] n + ways 3 [2,2] n +
    ways 4 [2,2,1,1,1] n + ways 4 [4,2,1] n

def reduced (n : ℕ) : ℤ :=
  grouped n - 2*(ways 7 [5,3,2,1] n + ways 9 [5,4,2,1] n)

def formP (n : ℕ) : ℤ :=
  2*(n:ℤ)^4+28*(n:ℤ)^3+484*(n:ℤ)^2-82*(n:ℤ)-63 +
  (39-30*(n:ℤ))*sign n + 24*(pulse 4 0 n+pulse 4 1 n-pulse 4 2 n-pulse 4 3 n)

def formR (n : ℕ) : ℤ :=
  30*(n:ℤ)^4+364*(n:ℤ)^3+7620*(n:ℤ)^2-1506*(n:ℤ)-1485 +
  (405-270*(n:ℤ))*sign n + 1080*(pulse 4 0 n-pulse 4 2 n)+360*(pulse 4 1 n-pulse 4 3 n) +
  640*(pulse 3 2 n-pulse 3 1 n) + 1152*(pulse 5 1 n-pulse 5 4 n)

theorem formP_exact (n : ℕ) : 192*grouped n=formP n := by
  have g : formP n=192*((n:ℤ)*(3*(n:ℤ)-1))+
      32*boardA n+48*boardB n+boardC n+6*boardD n := by
    unfold formP boardA boardB boardC boardD
    ring
  rw [g,← boardA_formula,← boardB_formula,← boardC_formula,← boardD_formula,grouped]
  ring

theorem formR_exact (n : ℕ) : 2880*reduced n=formR n := by
  have g : formR n=15*formP n-8*boardE n-12*boardF n := by
    unfold formR formP boardE boardF
    ring
  rw [g,← formP_exact,← boardE_formula,← boardF_formula,reduced]
  ring

end Shores.Annual
end Hex.Honey
