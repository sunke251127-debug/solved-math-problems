import Patterns.AxisFlowPayment
import Patterns.AxisFlowPropagate

/-!
# All even central slots from four on

Two ordinary slots are left in the comparison. The lower
bound counts the b additional placements of a double tile
and keeps the double tile in the residual count as well.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} {m : Model Z} {p c b k : ℕ}

theorem even_payment (hp : p=2 ∨ p=3) (hz : 1 ≤ m.z) (hc : c ≤ 1)
    (he : m.boundary=1) (hb : 1 ≤ b) (hk : k ≤ 2*b+2) (n : ℕ) :
    ((k:ℝ)+1)*(penalty m p (c+2*b) n - m.z*lastDouble p (c+2*b) n^2) ≤
      2/3*(((b:ℝ)+1)*ordinary m p (c+2*b) 1 n + m.z*lastDouble p (c+2*b) n)^2 := by
  apply pay_loss hb hk hz (ordinary_nn _ _ _ _ _) (double_nn _ _ _)
    (limited (by omega) m (c+2*b) n)
  · intro hi
    have hh := penalty_estimate (c:=c+2*b) hp he (by omega) (by omega) n
    rwa [if_pos (by omega : c+2*b ≤ 3)] at hh
  · intro hi
    have hh := penalty_estimate (c:=c+2*b) hp he (by omega) (by omega) n
    rwa [if_neg (by omega : ¬ c+2*b ≤ 3)] at hh

theorem even_bound (hp : p=2 ∨ p=3) (hz : 1 ≤ m.z)
    (hc : m.boundary=0 ∨ m.boundary=1 ∧ c ≤ 1) (hb : 1 ≤ b) (hk : k ≤ 2*b+2) (n : ℕ) :
    -(2/3*m.z*tiles m p c (1+1+2*b) n^2) ≤ ((k:ℝ)+1)*det m p c (1+2*b) n := by
  have h := regular_pairs hp m.hz
  rcases hc with he|⟨he,hl⟩
  · exact (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) m.hz)
      (sq_nonneg _))).trans (mul_nonneg (by positivity) (plain_even h he c b n))
  have ht := (mul_le_mul_of_nonneg_left (two_slots h (c+2*b) (n-b*p))
    (sq_nonneg (m.z^b))).trans (descend_many h c b 1 n)
  have hu := survive m p c b 1 n
  rw [show 1+1=(2:ℕ) by rfl,last_forward] at hu
  have hx := ordinary_nn m p (c+2*b) 1 (n-b*p)
  have hy := double_nn p (c+2*b) (n-b*p)
  have hz' := m.hz
  have hs := pow_le_pow_left₀ (by positivity) hu 2
  have hv := even_payment hp hz hl he hb hk (n-b*p)
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left hv (mul_nonneg m.hz (sq_nonneg (m.z^b))),
    mul_le_mul_of_nonneg_left hs m.hz]

end Patterns.Weighted.AxisFlow
