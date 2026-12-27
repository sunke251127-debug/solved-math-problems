import Patterns.UniformDegree

/-!
# A one-sided estimate when there is no room for another dimer

If a full extra dimer cannot fit after floor(r/2) dimer costs,
the next row grows by at most (r+2)p. Pay for a leading single
immediately and apply the induction hypothesis after a leading dimer.
-/

noncomputable section
namespace Patterns.Weighted.Uniform

variable {Z : ℝ} (m : Model Z) {p s n r a M : ℕ}

theorem short (hb : m.boundary ≤ 1) (hp : 1 ≤ p) (s r : ℕ)
    (hn : n < a+r/2*p+p) :
    row m p s n (r+1) a ≤ ((r:ℝ)+2) * p * row m p s n r a := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero =>
    have ht : m.boundary ≤ (p:ℝ) := hb.trans (by exact_mod_cast hp)
    have hh := block_le (LongPattern.shift_anti n s) p a
    unfold block at hh
    rw [row,row,Nat.cast_zero]
    linarith only [hh,mul_le_mul_of_nonneg_right ht (LongPattern.shift_nonnegative n s a)]
  | one =>
    have ht : n < a+p := by simpa using hn
    have hh := block_le (anti m p s n 1) p a
    unfold block at hh
    conv_lhs => rw [show (1:ℕ)+1 = 0+2 by decide,row]
    rw [outside m ht,mul_zero,add_zero,Nat.cast_one]
    linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (nonnegative m p s n 1 a)]
  | more r ih _ =>
    rw [show (r+2)/2 = r/2+1 by omega,Nat.succ_mul] at hn
    have hi := ih (a:=a+p) (by omega)
    have hz := mul_le_mul_of_nonneg_left hi m.hz
    have hh : m.z * row m p s n r (a+p) ≤ row m p s n (r+2) a := by
      rw [row]
      exact le_add_of_nonneg_left
        (Finset.sum_nonneg fun _ _ => nonnegative m _ _ _ _ _)
    have hu := mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ ((r:ℝ)+2)*p)
    have ht := block_le (anti m p s n (r+2)) p a
    unfold block at ht
    conv_lhs => rw [show r+2+1 = r+1+2 by omega,row]
    push_cast
    linarith only [ht,hz,hu,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (nonnegative m p s n (r+2) a)]

theorem right_short (hb : m.boundary ≤ 1) (hp : 1 ≤ p)
    (hr : r+3 ≤ M) (hn : n < a+r/2*p+p) (s : ℕ) :
    row m p (s+2) n (r+2) a ≤
      (M:ℝ)*n*p * row m p (s+1) n (r+1) a := by
  have ht : n < a+(r+1)/2*p+p := by
    have := Nat.mul_le_mul_right p (by omega : r/2 ≤ (r+1)/2)
    omega
  have hl : ((r+1:ℕ):ℝ)+2 ≤ M := by
    exact_mod_cast (by omega : r+1+2 ≤ M)
  have he := (short m hb hp (s+1) (r+1) ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg p))
      (nonnegative m p (s+1) n (r+1) a))
  refine (degree_upper m p (s+1) n (r+2) a).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)]

end Patterns.Weighted.Uniform
