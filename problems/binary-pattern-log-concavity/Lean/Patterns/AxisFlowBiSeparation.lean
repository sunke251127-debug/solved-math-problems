import Patterns.AxisFlowBiInitial

/-!
# Separation two for every width-four score row

The weights of both the domino and the boundary are nonnegative.
Induction on score now needs only the weak sign condition. With
zero boundary weight the same induction gives the full condition.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {Z z w b : ℝ} {v : Model Z} {i j n p : ℕ} {A B F G S : Series}
  {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem weak_minor (v : Model Z) (i : ℕ) : Weak (scoreMinor v i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact (good_zero v).weak
    | 1 => exact (good_one v).weak
    | i+2 =>
      rw [score_step]
      exact (weak_contribution v _).add (Weak.left (stable_twice v.hz) (ih i (by omega)))

theorem good_bare (hb : v.boundary=0) (i : ℕ) : Good (scoreMinor v i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact good_zero v
    | 1 => exact good_one v
    | i+2 =>
      rw [score_step,contribution_split,both,hb,map_zero]
      simp only [zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
      exact (good_ordinary v.hz _).add (Good.left (stable_twice v.hz) (ih i (by omega)))

theorem apart_four (v : Model Z) : ApartRows v 4 :=
  apart_rows (fun i => weak_minor v i)

theorem all_four (v : Model Z) (c i u t : ℕ) (h : u+2 ≤ t) :
    tiles v 4 c i t*tiles v 4 c (i+1) u ≤ tiles v 4 c i u*tiles v 4 c (i+1) t :=
  apart_four v c i u t h

end Bi

end Patterns.Weighted.AxisFlow
