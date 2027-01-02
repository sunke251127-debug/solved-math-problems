import AnnualForms
import AnnualQuartic

/-! Every order is counted from k=3. The two steps for the full sequences are sixteen and two hundred and forty. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

theorem sign_even (n j : ℕ) : sign (n+2*j)=sign n := by
  rw [sign_move,pow_mul]
  norm_num

theorem pieceP : Pieces 4 grouped := by
  intro n
  refine ⟨192,2,28,484,-82-30*sign n,
    -63+39*sign n+24*(pulse 4 0 n+pulse 4 1 n-pulse 4 2 n-pulse 4 3 n),by decide,?_⟩
  intro j
  have s := sign_even n (2*j)
  rw [show 2*(2*j)=4*j by omega] at s
  rw [formP_exact,formP,s]
  unfold pulse quartic
  rw [show (n+4*j)%4=n%4 by omega]
  ring

theorem pieceR : Pieces 60 reduced := by
  intro n
  refine ⟨2880,30,364,7620,-1506-270*sign n,
    -1485+405*sign n+1080*(pulse 4 0 n-pulse 4 2 n)+360*(pulse 4 1 n-pulse 4 3 n)+
      640*(pulse 3 2 n-pulse 3 1 n)+1152*(pulse 5 1 n-pulse 5 4 n),by decide,?_⟩
  intro j
  have s := sign_even n (30*j)
  rw [show 2*(30*j)=60*j by omega] at s
  rw [formR_exact,formR,s]
  unfold pulse quartic
  rw [show (n+60*j)%4=n%4 by omega,show (n+60*j)%3=n%3 by omega,
    show (n+60*j)%5=n%5 by omega]
  ring

theorem pieceSide : Pieces 4 side := by
  intro n
  refine ⟨2,0,0,1,0,4-((n^2%4:ℕ):ℤ),by decide,?_⟩
  intro j
  have a : (n+4*j)^2=n^2+4*(2*n*j+4*j^2) := by ring
  have b : (n+4*j)^2%4=n^2%4 := by rw [a];omega
  simp only [side,quartic,zero_mul,zero_add,one_mul,add_zero,← Nat.cast_pow]
  omega

theorem totalP : Stops 16 5 (total grouped) := total_period rfl (killed pieceP) (killed pieceSide)

theorem totalR : Stops 240 5 (total reduced) :=
  total_period rfl (killed pieceR) ((killed pieceSide).multiple (by decide))

end Shores.Annual
end Hex.Honey
