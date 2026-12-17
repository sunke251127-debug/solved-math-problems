import Patterns.PathWeights

/-! Transfer of the adjacent minor to a general test sequence. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable {relaxed : Bool} (w : Law relaxed)


/-- Evaluate a row against an arbitrary test sequence, including its endpoints. -/
def value (r : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (r+1), w.tile r i * f i

theorem value_nn (r : ℕ) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ w.value r f :=
  sum_nonneg fun i _ => mul_nonneg (w.tile_nn r i) (hf i)

theorem extend (r n : ℕ) (f : ℕ → ℝ) (hr : r ≤ n) :
    w.value r f = ∑ i ∈ range (n+1), w.tile r i * f i := by
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  simp only [mem_range] at hi
  rw [w.tile_zero r i (by omega), zero_mul]

theorem value_zero (f : ℕ → ℝ) : w.value 0 f = f 0 := by simp [value]

theorem value_one (f : ℕ → ℝ) : w.value 1 f = f 1 := by
  simp [value, sum_range_succ]

theorem value_two (f : ℕ → ℝ) : w.value 2 f = f 2 + w.c*f 1 := by
  have h : w.tile 2 1 = w.c := by
    rw [show 1 = 0+1 by rfl, tile_two]
    simp
  simp [value, sum_range_succ,h,add_comm]

theorem value_step (r : ℕ) (f : ℕ → ℝ) :
    w.value (r+3) f = w.value (r+2) (fun i => f (i+1)) +
      w.z * w.value (r+1) (fun i => f (i+1)) := by
  rw [w.extend (r+1) (r+2) _ (by omega), value, sum_range_succ',
    value, Finset.mul_sum, ← sum_add_distrib]
  simp only [tile_start, zero_mul, add_zero]
  apply sum_congr rfl
  intro i _
  rw [tile_step]; ring

theorem value_minor (r : ℕ) (f g : ℕ → ℝ)
    (h : ∀ i j : ℕ, i ≤ j → f i*g j ≤ g i*f j) :
    w.value r f * w.value (r+1) g ≤ w.value r g * w.value (r+1) f := by
  let a := w.tile r
  let b := w.tile (r+1)
  have ordered (i j : ℕ) (hij : i ≤ j) :
      a i*f i*(b j*g j) + b i*g i*(a j*f j) ≤
        a i*g i*(b j*f j) + b i*f i*(a j*g j) := by
    have ht : b i*a j ≤ a i*b j := w.tile_minor _ _ _ hij
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (h i j hij))]
  have pair (i j : ℕ) :
      a i*f i*(b j*g j) + b i*g i*(a j*f j) ≤
        a i*g i*(b j*f j) + b i*f i*(a j*g j) := by
    rcases le_total i j with h | h
    · exact ordered i j h
    · nlinarith only [ordered j i h]
  let S := range (r+1+1)
  have hsum := sum_le_sum (s := S) fun i _ => sum_le_sum (s := S) fun j _ => pair i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hsum
  rw [w.extend r (r+1) f (by omega), w.extend r (r+1) g (by omega)]
  change (∑ i ∈ S, a i*f i)*(∑ i ∈ S, b i*g i) ≤ (∑ i ∈ S, a i*g i)*(∑ i ∈ S, b i*f i)
  nlinarith only [hsum]

/-- The sum of all edge weights over tilings of a given length. -/
def total (r : ℕ) : ℝ := w.value r (fun _ => 1)

theorem total_pos (r : ℕ) : 0 < w.total r := by
  refine sum_pos' (fun i _ => mul_nonneg (w.tile_nn _ i) zero_le_one)
    ⟨r, mem_range.mpr (by omega), ?_⟩
  simp

@[simp] theorem total_zero : w.total 0 = 1 := w.value_zero _
@[simp] theorem total_one : w.total 1 = 1 := w.value_one _
@[simp] theorem total_two : w.total 2 = 1+w.c := by simp [total, value_two]

theorem total_step (r : ℕ) :
    w.total (r+3) = w.total (r+2) + w.z*w.total (r+1) := w.value_step r _

theorem total_mono : Monotone w.total := by
  apply monotone_nat_of_le_succ
  intro r
  match r with
  | 0 => simp
  | 1 => simp [w.c_nn]
  | k+2 =>
    rw [total_step]
    exact le_add_of_nonneg_right (mul_nonneg w.hz (w.total_pos _).le)

end Law
end Patterns.EdgePath
