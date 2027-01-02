import Patterns.AxisFlowFloor
import Patterns.SpaceCore

/-!
# Counting bounded and unrestricted coordinates

A composition has s+1 unrestricted nonnegative coordinates
and q coordinates in the half-open interval from 0 to p.
All subsequent length arguments for a fixed dimer count
are expressed in terms of this one coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p q s t u v n i j k a b d : ℕ} {f g : Coeffs} {L U : ℝ}

local infixr:67 " ⊛ " => convolve

def gate (p : ℕ) (t : ℕ) : ℝ := if t < p then 1 else 0

def boxes (p s : ℕ) : ℕ → Coeffs
  | 0 => fun t => ((s+t).choose s:ℝ)
  | q+1 => gate p ⊛ boxes p s q

theorem gate_nn (p t : ℕ) : 0 ≤ gate p t := by
  unfold gate
  split <;> norm_num

theorem gate_upper (p : ℕ) : Ceiling 1 (gate p) := by
  intro n
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold gate
  split_ifs <;> first | omega | norm_num

theorem boxes_nn (p s q t : ℕ) : 0 ≤ boxes p s q t := by
  induction q generalizing t with
  | zero => rw [boxes]; positivity
  | succ q ih => exact convolve_nn (gate_nn p) ih t

theorem boxes_pos (hp : 1 ≤ p) (s q t : ℕ) : 0 < boxes p s q t := by
  induction q with
  | zero =>
    change (0:ℝ) < ((s+t).choose s:ℝ)
    exact_mod_cast Nat.choose_pos (Nat.le_add_right s t)
  | succ q ih =>
    rw [boxes,convolve]
    apply sum_pos' (fun i _ => mul_nonneg (gate_nn p i) (boxes_nn _ _ _ _))
    exact ⟨0,mem_range.mpr (by omega),by simpa [gate,show 0 < p from hp] using ih⟩

theorem boxes_free (s t : ℕ) :
    ((t:ℝ)+1)*boxes p s 0 (t+1) = ((t:ℝ)+1+s)*boxes p s 0 t := by
  have h := Nat.choose_mul_succ_eq (s+t) s
  rw [show s+t+1-s=t+1 by omega] at h
  simp only [boxes,← Nat.add_assoc]
  have he := congrArg (Nat.cast (R:=ℝ)) h
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he
  linarith only [he]

theorem boxes_top (p s q : ℕ) : Ceiling ((s:ℝ)+1+q) (boxes p s q) := by
  induction q with
  | zero =>
    intro t
    rw [boxes_free]
    push_cast
    exact le_of_eq (by ring)
  | succ q ih =>
    rw [boxes,Nat.cast_succ,show (s:ℝ)+1+(q+1)=1+(s+1+q) by ring]
    exact (gate_upper p).combine ih (gate_nn p) (boxes_nn _ _ _)

theorem boxes_bottom (p s q : ℕ) : Floor (s:ℝ) (boxes p s q) := by
  induction q with
  | zero => exact fun t => (boxes_free s t).ge
  | succ q ih => exact ih.delay (by positivity) (boxes_nn _ _ _) (gate_nn p)

theorem boxes_increasing (p s q : ℕ) : Monotone (boxes p s q) :=
  (boxes_bottom p s q).mono (by positivity) (boxes_nn p s q)

end Patterns.Weighted.AxisFlow
