import Patterns.FourDet

/-! The untested delay mass and its exact Cassini determinant. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

namespace Law
variable (w : Law)

def total (r : ℕ) := w.value r (fun _ => 1)

@[simp] theorem total_zero : w.total 0=1 := w.value_zero _

theorem total_one : w.total 1=2+w.e.toNat := by
  simp only [total,value_one]
  ring

theorem total_step (r : ℕ) : w.total (r+2)=2*w.total (r+1)+w.z*w.total r := by
  unfold total
  rw [value_step,two_mul]
  rfl

theorem total_nn (r : ℕ) : 0 ≤ w.total r := w.value_nn _ fun _ => zero_le_one

theorem total_large (r : ℕ) : 2*(r:ℝ) ≤ w.total r := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp [total_one]
    | succ r =>
      rw [total_step]
      push_cast at *
      linarith only [ih,mul_nonneg w.hz (w.total_nn r),Nat.cast_nonneg (α:=ℝ) r]

theorem total_pos (r : ℕ) : 0 < w.total r := by
  cases r with
  | zero => simp
  | succ r => exact lt_of_lt_of_le (by positivity) (w.total_large _)

theorem total_det (j : ℕ) (hr : 1 ≤ j+w.e.toNat) :
    w.total (j+w.e.toNat)^2-w.total (j+w.e.toNat-1)*w.total (j+w.e.toNat+1) =
      (-w.z)^j*(if w.e then 3-w.z else 1) := by
  induction j with
  | zero =>
    cases he : w.e <;> simp [he] at hr ⊢
    norm_num [w.total_step 0,total_one,he]
    ring
  | succ j ih =>
    rw [show j+1+w.e.toNat=j+w.e.toNat+1 by omega,Nat.add_sub_cancel]
    by_cases h : 1 ≤ j+w.e.toNat
    · have ho := w.total_step (j+w.e.toNat-1)
      rw [Nat.sub_add_cancel h,show j+w.e.toNat-1+2=j+w.e.toNat+1 by omega] at ho
      rw [pow_succ (-w.z),mul_right_comm,← ih h,w.total_step (j+w.e.toNat)]
      linarith only [congrArg (fun x => x*w.total (j+w.e.toNat+1)) ho]
    · have he : w.e=false := by cases hg : w.e <;> simp [hg] at *
      have hj : j=0 := by omega
      subst j
      norm_num [he,w.total_step 0,total_one]

theorem total_even (j : ℕ) (hj : Even j) (hr : 1 ≤ j+w.e.toNat) :
    w.total (j+w.e.toNat)^2-w.total (j+w.e.toNat-1)*w.total (j+w.e.toNat+1) =
      w.charge j := by rw [total_det _ _ hr,hj.neg_pow,charge]

theorem total_odd (j : ℕ) (hj : Odd j) (hr : 1 ≤ j+w.e.toNat) :
    w.total (j+w.e.toNat)^2-w.total (j+w.e.toNat-1)*w.total (j+w.e.toNat+1) =
      -w.charge j := by rw [total_det _ _ hr,hj.neg_pow,neg_mul,charge]

theorem value_upper {f : ℕ → ℝ} (hd : Antitone f) (j : ℕ) :
    w.value (j+w.e.toNat) f ≤ w.total (j+w.e.toNat)*f j := by
  rw [total,value,value,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_one]
  rcases lt_or_ge i j with h|h
  · rw [w.off (j:=j+w.e.toNat) (.inl (by omega)),zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hd h) (w.tile_nn _ _)

end Law

end Patterns.Four
