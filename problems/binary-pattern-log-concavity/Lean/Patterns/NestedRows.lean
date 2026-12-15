import Patterns.NestedTransfer
import Mathlib.Tactic.Linarith

/-! Two first-bit counts, evaluated at any common hit weight.
Here n is the length before appending the last one. -/

noncomputable section
namespace Patterns.Nested.Chain
open TwoRun Weighted

variable (p : Chain)

def A (u : Bool) (l : ℕ) (z : ℝ) (n k : ℕ) := p.side u u l n (mark z k)
def B (u : Bool) (l : ℕ) (z : ℝ) (n k : ℕ) := p.side u (!u) l n (mark z k)

private theorem side_zero_mark (u v : Bool) (l n : ℕ) :
    p.side u v l n (fun _ _ => 0) = 0 := by
  simp [side, pref, marked, sw_zero]

private theorem side_scale (u v : Bool) (l n : ℕ) (f : ℕ → ℕ → ℝ) (c : ℝ) :
    p.side u v l n (fun a b => c * f a b) = c * p.side u v l n f := by
  unfold side pref
  rw [← sw_mul]
  congr 1
  funext w
  split <;> simp [marked]

private theorem side_sub (u v : Bool) (l n : ℕ) (f g : ℕ → ℕ → ℝ) :
    p.side u v l n (fun a b => f a b - g a b) = p.side u v l n f - p.side u v l n g := by
  rw [eq_sub_iff_add_eq]
  unfold side pref
  rw [← sw_add]
  congr 1
  funext w
  split <;> simp [marked]

private theorem base_shift (u v : Bool) (l n k : ℕ) (z : ℝ) :
    p.side u v l n (fun a b => mark z k (1+a) b) =
      if k = 0 then 0 else p.side u v l n (mark z (k-1)) := by
  cases k with
  | zero =>
    have h : (fun a b => mark z 0 (1+a) b) = (fun _ _ => 0) := by
      funext a b
      simp [mark]
    rw [h, p.side_zero_mark, if_pos rfl]
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
    congr 1
    funext a b
    simp [mark, show 1+a+b=a+b+1 by omega]

theorem B_succ (u : Bool) (l n k : ℕ) (z : ℝ) :
    p.B u l z (n+1) (k+1) = p.A u l z n k + p.B u l z n (k+1) := by
  simp only [B, opposite_step, base_shift, Nat.succ_ne_zero, if_false,
    Nat.add_one_sub_one, A]

theorem B_zero (u : Bool) (l n : ℕ) (z : ℝ) :
    p.B u l z n 0 = if u then 0 else 1 := by
  induction n with
  | zero => cases u <;> simp [B, side_zero, mark]
  | succ n ih =>
    unfold B at *
    rw [opposite_step, p.base_shift, if_pos rfl, zero_add, ih]

/-- Shift of a column by j hits after the i-th prefix has been removed. -/
def band (u : Bool) (l : ℕ) (z : ℝ) (n k i j : ℕ) : ℝ :=
  if p.width i ≤ n ∧ j ≤ k then z^j * p.B u l z (n-p.width i) (k-j) else 0

private theorem extra_shift (u : Bool) (l : ℕ) (z : ℝ) (n k j : ℕ) :
    p.side u (!u) l n (fun a b => mark z k a (b+j)) =
      if j ≤ k then z^j * p.B u l z n (k-j) else 0 := by
  split
  next h =>
    rw [B, ← side_scale]
    congr 1
    funext a b
    simp [mark, ← add_assoc, show (a+b+j=k) = (a+b=k-j) from propext (by omega),
      pow_add, mul_comm]
  next h =>
    have h' : (fun a b => mark z k a (b+j)) = (fun _ _ => 0) := by
      funext a b
      rw [mark, if_neg (by omega)]
    rw [h', side_zero_mark]

private theorem increment_mark (u : Bool) (l : ℕ) (z : ℝ) (n k i : ℕ) :
    p.increment u l n i (mark z k) =
    p.band u l z n k i (i+1) - p.band u l z n k i i := by
  unfold increment band
  by_cases hi : p.width i ≤ n
  · simp only [hi, if_true, true_and, side_sub, Nat.add_assoc, extra_shift]
  · simp [hi]

theorem A_succ (u : Bool) (l n k : ℕ) (z : ℝ) :
    p.A u l z (n+1) k - p.A u l z n k = p.B u l z n k +
      ∑ i ∈ Finset.range l, (p.band u l z n k i (i+1) - p.band u l z n k i i) := by
  simp only [A, B, start_step, increment_mark]
  ring

theorem A_zero (u : Bool) (l n : ℕ) (z : ℝ) :
    p.A u (l+1) z n 0 = if u then 1 else (min n (p.width 0) : ℕ) := by
  induction n with
  | zero => cases u <;> simp [A, side_zero, mark]
  | succ n ih =>
    have h := p.A_succ u (l+1) n 0 z
    rw [Finset.sum_range_succ', B_zero, ih] at h
    simp [band, B_zero] at h
    cases u
    · by_cases hn : p.width 0 ≤ n
      · simp [hn, sub_eq_zero] at h
        simpa [min_eq_right (by omega : p.width 0 ≤ n+1)] using h
      · have hn' : (n : ℝ) ≤ (p.width 0 : ℝ) := by exact_mod_cast (by omega : n ≤ p.width 0)
        simp [hn, min_eq_left hn'] at h
        simp [min_eq_left (by omega : n+1 ≤ p.width 0)]
        linarith
    · simp [sub_eq_zero] at h
      simpa using h

theorem count_opposite (u : Bool) (l n k : ℕ) (z : ℝ) :
    p.count (!u) u l z (n+1) k = p.A u l z n k + p.B u l z n k := by
  simp [count, joint_succ, recode, A, B]

theorem count_up (l n k : ℕ) (z : ℝ) :
    p.count false false l z (n+1) k =
    (if k = 0 then 0 else p.A false l z n (k-1)) + p.B false l z n k := by
  rw [count, joint_succ]
  have h : (fun a b => mark z k (recode false false false a) b) =
      (fun a b => mark z k (1+a) b) := by
    funext a b
    simp [recode, Nat.add_comm]
  rw [h, base_shift]
  simp [recode, A, B]

theorem count_down (l n k : ℕ) (z : ℝ) :
    p.count true true l z (n+1) k = p.A true l z n k + p.B true l z n (k+1) := by
  rw [count, joint_succ]
  simp only [recode, Bool.not_true, Bool.true_eq_false, if_false, if_true,
    Nat.sub_zero, A, B]
  congr 1
  unfold side pref
  congr 1
  funext w
  split
  next hw =>
    have h := balance w
    rw [hw, if_pos rfl] at h
    simp only [marked, Bool.not_true, h, mark]
    simp [show ∀ a b : ℕ, a+1+b=a+b+1 by intros; omega]
  next => rfl

end Patterns.Nested.Chain
