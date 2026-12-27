import Patterns.UniformDifference

/-!
# Accounting for dimer shifts in every row

At most floor(r/2) dimers can occupy r cells. Reserve that much
of the available length, or reserve nothing at zero activity.
The resulting estimate also holds for rows at or beyond their support.
-/

noncomputable section
namespace Patterns.Weighted.Uniform
open Finset

variable {Z : ℝ} (m : Model Z) {p s n r a q : ℕ}

def reserve (q n r : ℕ) : ℝ := (n:ℝ) - (↑(r/2:ℕ):ℝ)*q

theorem reserve_step (q n r : ℕ) : reserve q n (r+1) ≤ reserve q n r := by
  have h : ((r/2:ℕ):ℝ) ≤ (((r+1)/2:ℕ):ℝ) := by exact_mod_cast (by omega : r/2 ≤ (r+1)/2)
  unfold reserve
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) q)]

theorem reserve_two (q n r : ℕ) :
    reserve q n (r+2) = reserve q n r - q := by
  unfold reserve
  rw [show (r+2)/2 = r/2+1 by omega,Nat.cast_add,Nat.cast_one]
  ring

theorem row_change (hq : m.z = 0 ∨ q = p) (s n r a : ℕ) :
    (reserve q n r - a)*(row m p s n r a - row m p s n r (a+1)) ≤
      ((s:ℝ)+r) * row m p s n r a := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero =>
    simpa [reserve,row] using base_change n s a
  | one =>
    have hs := block_loss (base_change n s) (LongPattern.shift_nonnegative n s)
      (LongPattern.shift_anti n s) le_rfl p a
    have he := mul_le_mul_of_nonneg_left (base_change n s a) m.hb
    have h₀ := mul_nonneg m.hb (LongPattern.shift_nonnegative n s a)
    unfold block at hs
    rw [row m p s n 1 a,row m p s n 1 (a+1),show reserve q n 1 = n by
      rw [reserve,show 1/2 = (0:ℕ) by decide,Nat.cast_zero,zero_mul,sub_zero],
      Nat.cast_one]
    linarith only [hs,he,h₀]
  | more r ih ih' =>
    have hs := block_loss ih' (nonnegative m p s n (r+1)) (anti m p s n (r+1))
      (reserve_step q n (r+1)) p a
    have hv : (reserve q n (r+2)-a) *
        (m.z * row m p s n r (a+p) - m.z * row m p s n r (a+1+p)) ≤
        ((s:ℝ)+r+2)*(m.z * row m p s n r (a+p)) := by
      rcases hq with hz|hp
      · simp [hz]
      rw [reserve_two,hp,show a+1+p = a+p+1 by omega]
      have hi := ih (a+p)
      rw [Nat.cast_add] at hi
      rw [hp] at hi
      linarith only [mul_le_mul_of_nonneg_left hi m.hz,
        mul_nonneg m.hz (nonnegative m p s n r (a+p))]
    unfold block at hs
    rw [row m p s n (r+2) a,row m p s n (r+2) (a+1)]
    push_cast at hs ⊢
    linarith only [hs,hv]

end Patterns.Weighted.Uniform
