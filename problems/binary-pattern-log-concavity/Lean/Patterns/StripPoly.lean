import Patterns.StripWindow
import Patterns.GridValues

/-! Integer polynomials with low coefficients first. The lower
bound only needs the input interval [0,1]. Evaluation and the sign
recursion are proved over the reals. -/

noncomputable section
namespace Patterns.Weighted.Strip.Cert
open Finset LongRow

abbrev P := List ℤ

def value (z : ℝ) : P → ℝ
  | [] => 0
  | a::l => (a:ℝ)+z*value z l

def lower : P → ℤ
  | [] => 0
  | a::l => a+min 0 (lower l)

def plus : P → P → P
  | [], b => b
  | a, [] => a
  | a::l, b::r => (a+b)::plus l r

def scale (k : ℤ) : P → P
  | [] => []
  | a::l => (k*a)::scale k l

def times : P → P → P
  | [], _ => []
  | a::l, b => plus (scale a b) (0::times l b)

def mono : ℕ → ℤ → P
  | 0, a => [a]
  | d+1, a => 0::mono d a

def accum (f : ℕ → P) : ℕ → P
  | 0 => []
  | n+1 => plus (accum f n) (f n)

variable (z : ℝ)

theorem lower_le (hz : 0 ≤ z) (hu : z ≤ 1) (l : P) : (lower l:ℝ) ≤ value z l := by
  induction l with
  | nil => simp [lower,value]
  | cons a l ih =>
    rw [lower,value,Int.cast_add,Int.cast_min,Int.cast_zero]
    apply add_le_add le_rfl
    rcases le_total (0:ℝ) (lower l) with h|h
    · rw [min_eq_left h]
      exact mul_nonneg hz (h.trans ih)
    rw [min_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left ih hz,
      mul_le_mul_of_nonpos_right hu h]

theorem value_plus (a b : P) : value z (plus a b)=value z a+value z b := by
  induction a generalizing b with
  | nil => simp [plus,value]
  | cons a l ih =>
    cases b with
    | nil => simp [plus,value]
    | cons b r => simp only [plus,value,ih,Int.cast_add]; ring

theorem value_scale (k : ℤ) (a : P) : value z (scale k a)=(k:ℝ)*value z a := by
  induction a with
  | nil => simp [scale,value]
  | cons a l ih => simp only [scale,value,ih,Int.cast_mul]; ring

theorem value_times (a b : P) : value z (times a b)=value z a*value z b := by
  induction a with
  | nil => simp [times,value]
  | cons a l ih => simp only [times,value_plus,value_scale,value,ih,Int.cast_zero]; ring

theorem value_mono (d : ℕ) (a : ℤ) : value z (mono d a)=(a:ℝ)*z^d := by
  induction d with
  | zero => simp [mono,value]
  | succ d ih => rw [mono,value,ih,Int.cast_zero,pow_succ]; ring

theorem value_accum (f : ℕ → P) (n : ℕ) :
    value z (accum f n)=∑ i ∈ range n, value z (f i) := by
  induction n with
  | zero => simp [accum,value]
  | succ n ih => rw [accum,value_plus,ih,sum_range_succ]

end Patterns.Weighted.Strip.Cert
