import Patterns.ChampionCompare

/-!
# The constant term from three shifted binomials

Move two units of length between consecutive columns. After
clearing the two exact ratios, the middle binomial cancels.
The three integers used by the comparison then have a common
positive denominator.
-/

noncomputable section
namespace Patterns.Weighted.Champion
open Permanent Recovery

variable {T w : ℕ}

theorem cross (ht : 2 ≤ T) (hw : 2 ≤ w) :
    ways (T-2) (w+2)*ways (T+2) (w-2)*four T w = lost T w*(ways T w)^2 := by
  have h := right_shift (T-2) (by omega : 2 ≤ w+2)
  rw [show T-2+1=T-1 by omega,show T-2+2=T by omega,
    show w+2-2=w by omega,show w+2-1=w+1 by omega] at h
  calc
    _ = ((w+2)*(w+1)*ways (T-2) (w+2))*((T+1)*(T+2)*ways (T+2) (w-2)) := by
      unfold four
      ring
    _ = _ := by rw [← h,right_shift T hw]; unfold lost; ring

theorem four_pos (T w : ℕ) : 0 < four T w := by unfold four; positivity

theorem loss (ht : 2 ≤ T) (hw : 2 ≤ w) :
    (ways (T-2) (w+2):ℝ)*ways (T+2) (w-2)/(ways T w:ℝ)^2 = (lost T w:ℝ)/four T w := by
  have hm : 0 < (ways T w:ℝ) := by exact_mod_cast ways_pos _ _
  have hd : 0 < (four T w:ℝ) := by exact_mod_cast four_pos _ _
  rw [div_eq_div_iff (by positivity) hd.ne']
  exact_mod_cast cross ht hw

theorem denominator (p k : ℕ) (u : Bool) :
    d p k u = four (size k u) (p-3)*rising (size k u) (p-3) := by
  simp only [d,den,four]
  ring

def initial (p k : ℕ) (u : Bool) : ℝ :=
  ((k:ℝ)+1)*(1-(lost (size k u) (p-3):ℝ)/four (size k u) (p-3))

theorem initial_eq (p k : ℕ) (u : Bool) : (a p k u:ℝ) / d p k u = initial p k u := by
  let T := size k u
  let w := p-3
  have hd : 0 < (four T w:ℝ) := by exact_mod_cast four_pos T w
  have hr : 0 < (rising T w:ℝ) := by
    exact_mod_cast (show 0 < rising T w by
      rw [← clear_ways]; exact Nat.mul_pos (ways_pos _ _) (Nat.factorial_pos _))
  rw [denominator]
  change (((k+1)*(four T w-lost T w)*rising T w:ℕ):ℝ) /
      ((four T w*rising T w:ℕ):ℝ) =
    ((k:ℝ)+1)*(1-(lost T w:ℝ)/four T w)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (lost_le T w),
    Nat.cast_mul]
  field_simp

theorem rate_eq (p k : ℕ) (u v : Bool) : (b p k u v:ℝ) / d p k u = (num p k u v:ℝ) / den p k u := by
  have hf : 0 < (((p-3+1)*(p-3+2):ℕ):ℝ) := by positivity
  rw [b,d,Nat.cast_mul,Nat.cast_mul (den p k u)]
  exact mul_div_mul_right _ _ hf.ne'

theorem value_eq (p k : ℕ) (u v : Bool) (z : ℝ) :
    value p k u v z = initial p k u - (num p k u v:ℝ)/den p k u*z := by
  rw [value,sub_div,initial_eq,← div_mul_eq_mul_div,rate_eq]

end Patterns.Weighted.Champion
