import Patterns.LowRoot

/-!
# The even and odd polynomials at reciprocal activity

Remove the constant terms of both reversed polynomials and divide
by the inverse activity. The resulting pair still obeys an addition
recursion and needs no division, even at the origin.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Switch

variable {x t : ℝ}

def rest (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | l+1 =>
    let r := rest x l
    let e := r.1 + ((l:ℝ)+1 + x*r.2)
    (e,r.2+e)

def even (x : ℝ) (l : ℕ) := 1 + x*(rest x l).1
def odd (x : ℝ) (l : ℕ) := (l:ℝ)+1 + x*(rest x l).2

theorem left_step (x : ℝ) (l : ℕ) :
    (rest x (l+1)).1 = (rest x l).1 + odd x l := rfl

theorem right_step (x : ℝ) (l : ℕ) :
    (rest x (l+1)).2 = (rest x l).2 + (rest x (l+1)).1 := rfl

theorem even_step (x : ℝ) (l : ℕ) :
    even x (l+1) = even x l + x*odd x l := by
  unfold even
  rw [left_step]
  ring

theorem odd_step (x : ℝ) (l : ℕ) :
    odd x (l+1) = odd x l + even x (l+1) := by
  unfold odd even
  rw [right_step,Nat.cast_succ]
  ring

theorem rest_nonneg (hx : 0 ≤ x) (l : ℕ) :
    0 ≤ (rest x l).1 ∧ 0 ≤ (rest x l).2 := by
  induction l with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ l ih =>
    have hh : 0 ≤ odd x l := add_nonneg (by positivity) (mul_nonneg hx ih.2)
    have he := add_nonneg ih.1 hh
    exact ⟨he,add_nonneg ih.2 he⟩

theorem odd_pos (hx : 0 ≤ x) (l : ℕ) : 0 < odd x l :=
  add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hx (rest_nonneg hx l).2)

theorem at_zero (l : ℕ) : odd 0 l = (l:ℝ)+1 := by simp [odd]

theorem rest_zero (l : ℕ) :
    (rest 0 l).1 = (l:ℝ)*(l+1)/2 ∧ (rest 0 l).2 = (l:ℝ)*(l+1)*(l+2)/6 := by
  induction l with
  | zero => norm_num [rest]
  | succ l ih =>
    rw [right_step,left_step,ih.1,ih.2,at_zero,Nat.cast_succ]
    constructor <;> ring

theorem reverse_pair (ht : 0 < t) (l : ℕ) :
    pol t (2*l) = t^l * even (1/t) l ∧ pol t (2*l+1) = t^l * odd (1/t) l := by
  induction l with
  | zero => simp [pol,even,odd,rest]
  | succ l ih =>
    have hh : pol t (2*l+2) = t^(l+1) * even (1/t) (l+1) := by
      rw [pol,ih.2,ih.1,even_step,pow_succ]
      field_simp
      ring
    rw [Nat.mul_succ]
    refine ⟨hh,?_⟩
    rw [show 2*l+2+1 = 2*l+1+2 by omega,pol,hh,ih.2,odd_step,pow_succ]
    ring

end Patterns.Weighted.Slope
