import Patterns.UniformReserve

/-!
# A fixed fraction of a row survives a small shift

First take the relative difference at the end of the interval.
Moving its multiplier back to the start costs at most one more degree.
-/

noncomputable section
namespace Patterns.Weighted.Uniform

variable {f : ℕ → ℝ} {u d : ℝ}

theorem add_changes (h : ∀ a : ℕ, (u-a)*(f a - f (a+1)) ≤ d*f a)
    (hf : ∀ a, 0 ≤ f a) (ha : Antitone f) (hd : 0 ≤ d) (a t : ℕ) :
    (u-a)*(f a - f (a+t)) ≤ t*(d+1)*f a := by
  have hw : (u-a-t)*(f a - f (a+t)) ≤ t*d*f a := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hs := h (a+t)
      have ht := ha (by omega : a ≤ a+t)
      rw [Nat.cast_add] at hs
      rw [Nat.cast_succ,show a+t.succ = a+t+1 by omega]
      linarith only [ih,hs,ha (by omega : a ≤ a+t+1),mul_le_mul_of_nonneg_left ht hd]
  linarith only [hw,mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (hf (a+t))]

variable {Z : ℝ} (m : Model Z) {p q n r s a N M t : ℕ}

theorem half (hq : m.z = 0 ∨ q = p) (he : n = a + r/2*q + N)
    (hn : 0 < N) (hd : s+r+1 ≤ 2*M) (ht : t*(4*M) ≤ N) :
    row m p s n r a ≤ 2 * row m p s n r (a+t) := by
  have hr : reserve q n r - a = (N:ℝ) := by
    unfold reserve
    rw [he,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
    ring
  have hh := add_changes (row_change m hq s n r) (nonnegative m p s n r)
    (anti m p s n r) (by positivity) a t
  rw [hr] at hh
  have hs : 2*(t:ℝ)*((s:ℝ)+r+1) ≤ N := by
    have hl : 2*t*(s+r+1) ≤ N := calc
      _ ≤ 2*t*(2*M) := Nat.mul_le_mul_left _ hd
      _ = t*(4*M) := by ring
      _ ≤ _ := ht
    exact_mod_cast hl
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast hn)
  linarith only [hh,mul_le_mul_of_nonneg_right hs (nonnegative m p s n r a)]

end Patterns.Weighted.Uniform
