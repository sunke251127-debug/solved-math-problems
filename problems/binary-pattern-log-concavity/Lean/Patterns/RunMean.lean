import Patterns.RunProcess

/-! First moments of the coupled walk. The degree can differ from the
number of preceding increments by one in either direction. -/

noncomputable section
namespace Patterns.Weighted.RunProcess
variable (w : RunProcess)

def inc (j : ℕ) : ℝ := w.E j fun _ d => (d : ℝ)

def total (j : ℕ) : ℝ := w.E j fun x _ => (x : ℝ)

def loss (j : ℕ) : ℝ := ((w.p : ℝ)+1)/2 - w.inc j

theorem total_zero : w.total 0 = 0 := by
  simp [total, E]

theorem total_next (j : ℕ) :
    w.total (j+1) = w.total j + w.inc j := by
  unfold total inc
  rw [before_next]
  simp only [Nat.cast_add, w.E_add]

private theorem tri (p : ℕ) :
    (∑ i ∈ Finset.range p, ((i+1 : ℕ) : ℝ)) = (p : ℝ) * (p+1) / 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem inc_given (j : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    w.E (j+1) (fun x d => ((d : ℝ)-a)*f x) =
      w.E j (fun x d => ((1-w.q j)*((w.p:ℝ)+1)/2 + w.q j*(w.p-d)-a)*f (x+d)) := by
  rw [E]
  apply w.E_congr
  intro x d _ hd
  simp only [avg, ← Finset.sum_mul, Finset.sum_sub_distrib, tri, Nat.cast_sub hd,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hp := w.p_pos.ne'
  field_simp
  ring

theorem inc_next (j : ℕ) :
    w.inc (j+1) = (1-w.q j)*((w.p:ℝ)+1)/2 + w.q j*(w.p-w.inc j) := by
  have h := w.inc_given j 0 fun _ => 1
  simp only [sub_zero, mul_one] at h
  unfold inc
  rw [h, w.E_add, w.E_const, w.E_mul, w.E_sub, w.E_const]

theorem loss_next (j : ℕ) : w.loss (j+1) = w.q j * (1-w.loss j) := by
  unfold loss
  rw [w.inc_next]
  ring

theorem loss_zero : 0 ≤ w.loss 0 ∧ w.loss 0 ≤ 1/2 := by
  have hp := w.p_pos
  have hb := w.m.hb
  have hr := w.hb
  have hd : 0 < (w.p:ℝ)+w.m.boundary := by positivity
  simp only [loss, inc, E, Nat.cast_zero, mul_zero, add_zero, tri]
  constructor
  · rw [sub_nonneg, div_le_iff₀ hd]
    nlinarith only [hb,hp]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hd]
    nlinarith only [hr,hp]

theorem loss_range (j : ℕ) :
    0 ≤ w.loss j ∧ w.loss j ≤ 1/2 ∧ (0 < j → w.loss j ≤ 1/5) := by
  induction j with
  | zero => exact ⟨w.loss_zero.1, w.loss_zero.2, by omega⟩
  | succ j ih =>
    rw [loss_next]
    have hh : w.q j * (1-w.loss j) ≤ 1/5 :=
      (mul_le_of_le_one_right (w.q_nonneg j) (by linarith [ih.1])).trans (w.q_le j)
    exact ⟨mul_nonneg (w.q_nonneg j) (by linarith [ih.2.1]), by linarith, fun _ => hh⟩

theorem total_bound (j : ℕ) : w.total j ≤ j*((w.p:ℝ)+1)/2 := by
  induction j with
  | zero => simp [w.total_zero]
  | succ j ih =>
    have hh := (w.loss_range j).1
    unfold loss at hh
    rw [w.total_next, Nat.cast_succ]
    linarith only [hh,ih]

theorem center_cond (j : ℕ) (f : ℕ → ℝ) :
    w.E (j+1) (fun x d => ((d : ℝ)-w.inc (j+1))*f x) =
    -w.q j * w.E j (fun x d => ((d : ℝ)-w.inc j)*f (x+d)) := by
  rw [w.inc_given, ← w.E_mul, w.inc_next]
  apply w.E_congr
  intro x d _ _
  ring

end Patterns.Weighted.RunProcess
