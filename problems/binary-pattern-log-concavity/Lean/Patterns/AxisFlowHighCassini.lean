import Patterns.AxisFlowHighRows

/-!
# Common-order Cassini estimate with the corrected width

Replace the middle mass in the odd Cassini
inequality. Both outer rows keep their original
weight and binomial order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRange.boost (H : HighRange p n r s) (m : Model Z) (hr : 1 ≤ R)
    (hi : 2*j ≤ R) (ha : Room p R n (2*j+2) a) (hs : s ≤ R)
    (hw : a+(2*j+1)*p ≤ r*p) :
    tier m p n (2*j) a s * tier m p n (2*j+2) a s ≤
    (1 + loss (2*j+1) (m.z/highWidth p n s^2)) * tier m p n (2*j+1) a s ^ 2 := by
  have hp := H.hp
  have hp' := H.p_pos
  have hu := H.effective
  have hb := ha.fewer (by omega : 2*j+1 ≤ 2*j+2)
  have hl := cassini_odd m hp hr hi ha hs
  have he := mul_le_mul_of_nonneg_left (twin_residual m hp hr hb hs)
    (pow_nonneg m.hz (2*j+1))
  have ht := twin_nn m hp' (hb.last (le_rfl : a+(2*j+1)*p ≤ a+(2*j+1)*p)) hs
  have hw := mul_self_le_mul_self (mul_nonneg (reduced_pos hu m.hz _).le ht)
    (H.rows m hr hb hs hw)
  have hx : 0 ≤ loss (2*j+1) (m.z/highWidth p n s^2) := by
    have := m.hz
    unfold loss
    positivity
  have hf := mul_le_mul_of_nonneg_left hw hx
  rw [← sq,← sq,mul_pow (reduced _ _ _) _ 2,← mul_assoc,reduced_loss hu m.hz] at hf
  rw [deltaRow] at hl
  linarith only [hl,he,hf]

theorem HighRange.common (h : HighRange p n r s) (m : Model Z) (ho : r%2=1) :
    tier m p n (r-1) 0 s*tier m p n (r+1) 0 s ≤
      (1+loss r (m.z/highWidth p n s^2))*tier m p n r 0 s^2 := by
  obtain ⟨j,rfl⟩ : ∃ j, r=2*j+1 := ⟨r/2,by omega⟩
  rw [Nat.add_sub_cancel]
  exact h.boost m (by omega : 1 ≤ 2*j+2) (by omega : 2*j ≤ 2*j+2)
    (h.room (by omega : 2*j+2 ≤ 2*j+1+2)) h.upper (by rw [zero_add])

end Patterns.Weighted.AxisFlow
