import Patterns.AxisFlowTiltTail

/-!
# Applying the height comparisons before the support starts

A branch can consume more than the whole available
length. Its actual count then vanishes. The moment
on the comparison side keeps the signed difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

def residual (n : ℕ) (M : ℝ) (a : ℕ) := ((n:ℝ)-a+1/2-M)^2

theorem Tilt.product (h : Tilt s q M) (n a : ℕ) :
    q^n*shifted n s a = q^a*binHeight s q (n-a) := by
  rcases le_or_gt a n with ha|ha
  · rw [shifted,if_pos ha,binHeight,mul_left_comm,← pow_add,Nat.add_sub_of_le ha,mul_comm]
  have hs := h.order
  simp [shifted,ha.not_ge,binHeight,Nat.sub_eq_zero_of_le ha.le,
    Nat.choose_eq_zero_of_lt (by omega : 0 < s)]

theorem Tilt.offset (h : Tilt s q M) (n a : ℕ) :
    squareDist M (n-a) ≤ residual n M a := by
  rw [squareDist,residual]
  rcases le_or_gt a n with ha|ha
  · rw [Nat.cast_sub ha]
  have hu : (n:ℝ) ≤ a := by exact_mod_cast ha.le
  rw [Nat.sub_eq_zero_of_le ha.le,Nat.cast_zero]
  linarith only [mul_nonneg (sub_nonneg.mpr hu)
    (by linarith only [hu,h.large] : 0 ≤ 2*M-1+(a:ℝ)-n)]

theorem Tilt.offset_floor (h : Tilt s q M) (n a : ℕ) :
    binHeight s q ⌊M⌋₊ * (M^2*q^a-5/8*s*(q^a*residual n M a)) ≤
      M^2*q^n*shifted n s a := by
  have hi := mul_le_mul_of_nonneg_left (h.offset n a)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) h.peak_pos.le)
  have hh : (M^2-5/8*s*residual n M a)*binHeight s q ⌊M⌋₊ ≤
      M^2*binHeight s q (n-a) := by linarith only [hi,h.floor_bound (n-a)]
  rw [mul_assoc (M^2) (q^n),h.product]
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg h.q_pos.le a)]

theorem Tilt.offset_transfer (h : Tilt s q M) (n a : ℕ) :
    q^n * (s*(residual n M a*shifted n s a)-M^2/2*shifted n s a) ≤
      4/5*binHeight s q ⌊M⌋₊ * (s*(q^a*residual n M a)-12/25*M^2*q^a) := by
  have hh : (s*residual n M a-M^2/2)*binHeight s q (n-a) ≤
      4/5*(s*residual n M a-12/25*M^2)*binHeight s q ⌊M⌋₊ := by
    rcases le_or_gt a n with ha|ha
    · have h₀ : residual n M a = squareDist M (n-a) := by
        rw [residual,squareDist,Nat.cast_sub ha]
      rw [h₀]
      exact h.transfer _
    have ht : binHeight s q (n-a) = 0 := by
      have hs := h.order
      simp [binHeight,Nat.sub_eq_zero_of_le ha.le,Nat.choose_eq_zero_of_lt (by omega : 0 < s)]
    have he := h.transfer (n-a)
    rw [ht] at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_left (h.offset n a)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) h.peak_pos.le)]
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg h.q_pos.le a),
    congrArg (fun u => (s*residual n M a-M^2/2)*u) (h.product n a)]

end Patterns.Weighted.AxisFlow
