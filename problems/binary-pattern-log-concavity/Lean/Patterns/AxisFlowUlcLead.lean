import Patterns.AxisFlowUlcShift
import Patterns.ConvBatch

/-!
# Including the first marked boundary in the input

The array (x,1,...,1) is a permissible starting row for every
0 < x ≤ 1. Its support includes the case of a single nonzero entry.
This also supplies the unmarked gate by taking x = 1.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitLead (p : ℕ) (x : ℝ) : Coeffs
  | 0 => x
  | i+1 => gate p i

theorem lead_range (p : ℕ) (hx : 0 < x) (i : ℕ) :
    0 < prior (hitLead p x) i ↔ 1 ≤ i ∧ i ≤ p+1 := by
  match i with
  | 0 => simp [prior]
  | 1 => simp [prior,hitLead,hx]
  | j+2 =>
    simp only [prior,hitLead,gate]
    split <;> simp <;> omega

theorem lead_base (p : ℕ) (hx : 0 < x) (hu : x ≤ 1) : HitBase (hitLead p x) := by
  have hn (i : ℕ) : 0 ≤ prior (hitLead p x) i := by
    match i with
    | 0 => exact le_rfl
    | 1 => exact hx.le
    | j+2 => exact gate_nn p j
  have he (i : ℕ) : prior (hitLead p x) i ≤ 1 := by
    match i with
    | 0 => exact zero_le_one
    | 1 => exact hu
    | j+2 => change gate p j ≤ 1; unfold gate; split <;> norm_num
  refine ⟨hx,kernel_of_adjacent rfl hn ?_ ?_⟩
  · intro i j k hl hr hi hk
    rw [lead_range p hx] at hi hk ⊢
    omega
  intro i
  by_cases hp : 0 < prior (hitLead p x) i * prior (hitLead p x) (i+2)
  · have h0 := (lead_range p hx i).mp (pos_of_mul_pos_left hp (hn _))
    have h2 := (lead_range p hx (i+2)).mp (pos_of_mul_pos_right hp (hn _))
    have hh : prior (hitLead p x) (i+1) = 1 := by
      cases i with
      | zero => omega
      | succ j => simp [prior,hitLead,gate,show j < p by omega]
    rw [hh,sq]
    exact mul_le_mul (he _) (he _) (hn _) zero_le_one
  exact (le_of_not_gt hp).trans (sq_nonneg _)

theorem gate_base (hp : 1 ≤ p) : HitBase (gate p) := by
  have he : gate p = hitLead (p-1) 1 := by
    funext i
    cases i with
    | zero => simp [gate,hitLead,show 0 < p by omega]
    | succ i =>
      simp only [hitLead,gate,show i+1 < p ↔ i < p-1 by omega]
  rw [he]
  exact lead_base _ zero_lt_one le_rfl

end Patterns.Weighted.AxisFlow
