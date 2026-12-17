import Patterns.FourSeed

/-! Transport the order on delays to arbitrary tests of those delays. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

namespace Law
variable (w : Law)

def value (r : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range (2*r+1), w.tile r i*f i

def up (f : ℕ → ℝ) (j : ℕ) := fun i => f (i+j)

theorem value_nn (r : ℕ) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ w.value r f := sum_nonneg fun i _ => mul_nonneg (w.tile_nn _ i) (hf i)

theorem widen (r n : ℕ) (f : ℕ → ℝ) (hr : 2*r ≤ n) :
    w.value r f = ∑ i ∈ range (n+1), w.tile r i * f i := by
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  simp only [mem_range] at hi
  rw [w.off (.inr (by omega)),zero_mul]

theorem extend (r n : ℕ) (f : ℕ → ℝ) (hr : r ≤ n) :
    w.value r f = ∑ i ∈ range (2*n+1), w.tile r i * f i := w.widen r _ _ (by omega)

theorem value_zero (f : ℕ → ℝ) : w.value 0 f=f 0 := by simp [value,tile]

theorem value_one (f : ℕ → ℝ) :
    w.value 1 f=f 1+f 2+w.e.toNat*f 0 := by
  norm_num [value,tile,sum_range_succ]
  ring

private theorem shift_sum (a : Length.Coeffs) (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), shift a i*f i = ∑ i ∈ range n, a i*up f 1 i := by
  rw [sum_range_succ']
  simp [shift,up]

theorem value_step (r : ℕ) (f : ℕ → ℝ) :
    w.value (r+2) f=w.value (r+1) (up f 1)+w.value (r+1) (up f 2)+w.z*w.value r (up f 2) := by
  rw [w.widen (r+1) (2*r+3) (up f 1) (by omega),
    w.widen r (2*r+2) (up f 2) (by omega),value,tile,advance_full,
    show 2*(r+2)+1=2*r+3+1+1 by omega]
  simp only [blend,Pi.add_apply,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  rw [shift_sum,shift_sum,shift_sum,shift_sum,shift_sum]
  rw [show up (up f 1) 1=up f 2 by ext i; simp [up,Nat.add_assoc]]
  rw [value,show 2*(r+1)=2*r+2 by omega]
  ring

theorem value_minor (r : ℕ) (f g : ℕ → ℝ)
    (h : ∀ i j : ℕ, i ≤ j → f i*g j ≤ g i*f j) :
    w.value r f * w.value (r+1) g ≤ w.value r g * w.value (r+1) f := by
  let a := w.tile r
  let b := w.tile (r+1)
  have ordered (i j : ℕ) (hij : i ≤ j) :
      a i*f i*(b j*g j) + b i*g i*(a j*f j) ≤
        a i*g i*(b j*f j) + b i*f i*(a j*g j) := by
    have ht : b i*a j ≤ a i*b j := by rw [mul_comm (b i)]; exact w.tile_minor _ _ _ hij
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (h i j hij))]
  have pair (i j : ℕ) :
      a i*f i*(b j*g j) + b i*g i*(a j*f j) ≤
        a i*g i*(b j*f j) + b i*f i*(a j*g j) := by
    rcases le_total i j with h | h
    · exact ordered i j h
    · nlinarith only [ordered j i h]
  let S := range (2*(r+1)+1)
  have hsum := sum_le_sum (s := S) fun i _ => sum_le_sum (s := S) fun j _ => pair i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hsum
  rw [w.extend r (r+1) f (by omega), w.extend r (r+1) g (by omega)]
  change (∑ i ∈ S, a i*f i)*(∑ i ∈ S, b i*g i) ≤ (∑ i ∈ S, a i*g i)*(∑ i ∈ S, b i*f i)
  nlinarith only [hsum]

end Law

end Patterns.Four
