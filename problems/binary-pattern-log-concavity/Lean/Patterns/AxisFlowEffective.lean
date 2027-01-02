import Patterns.AxisFlowPartialRows
import Patterns.AxisFlowCompensated

/-!
# Odd Cassini bound with the interior credit

The common row comparison uses only the budget
of the middle row. The Cassini numerator and both
neighboring rows retain the original weights.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch

variable {Z : ℝ} {p R n i j a b c s d u v h l t M r : ℕ} {X Y L U : ℝ}

theorem partial_boost (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : 2*j ≤ R) (ha : Room p R n (2*j+2) a) (hs : s ≤ R)
    (hw : a+(2*j+1)*p ≤ M) (hc : Allowance p n s M) :
    tier m p n (2*j) a s * tier m p n (2*j+2) a s ≤
    (1 + loss (2*j+1) (m.z/effective p n s M^2)) * tier m p n (2*j+1) a s ^ 2 := by
  have hp' : 1 ≤ p := by omega
  have hu := hc.pos
  have hb := ha.fewer (by omega : 2*j+1 ≤ 2*j+2)
  have hl := cassini_odd m hp hr hi ha hs
  have he := mul_le_mul_of_nonneg_left (twin_residual m hp hr hb hs)
    (pow_nonneg m.hz (2*j+1))
  have ht := twin_nn m hp' (hb.last (le_rfl : a+(2*j+1)*p ≤ a+(2*j+1)*p)) hs
  have hw := mul_self_le_mul_self (mul_nonneg (reduced_pos hu m.hz _).le ht)
    (partial_rows m hp hr hb hs hw hc)
  have hx : 0 ≤ loss (2*j+1) (m.z/effective p n s M^2) := by
    have := m.hz
    unfold loss
    positivity
  have hf := mul_le_mul_of_nonneg_left hw hx
  rw [← sq,← sq,mul_pow (reduced _ _ _) _ 2,← mul_assoc,reduced_loss hu m.hz] at hf
  rw [deltaRow] at hl
  linarith only [hl,he,hf]

theorem effective_odd (m : Model Z) (hp : 4 ≤ p)
    (ho : r%2=1) (hl : (3*r+4)*p ≤ n) (hs : s ≤ r+1) (hs' : 2 ≤ s)
    (hc : (s-1)*(p-1)*(p-3) ≤ 12*n) :
    tier m p n (r-1) 0 s*tier m p n (r+1) 0 s ≤
      (1+loss r (m.z/effective p n s (r*p)^2))*tier m p n r 0 s ^ 2 := by
  have hm : r*p+2*s ≤ n := by
    have h := Nat.mul_le_mul_left (r+1) hp
    nlinarith only [h,hl,hs,Nat.zero_le p,Nat.zero_le r,Nat.zero_le (p*r)]
  have hw := allowance hp hs' hc hm
  obtain ⟨j,rfl⟩ : ∃ j, r=2*j+1 := ⟨r/2,by omega⟩
  have hr : 1 ≤ 2*j+2 := by omega
  have ha : Room p (2*j+2) n (2*j+2) 0 := (reserve_long hl).fewer (by omega)
  rw [Nat.add_sub_cancel]
  exact partial_boost m hp hr (by omega : 2*j ≤ 2*j+2) ha hs (by omega) hw

end Patterns.Weighted.AxisFlow
