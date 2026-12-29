import Patterns.AxisFlowUlcOneSupport

/-!
# The width-one coefficient after removing a free binomial

A boundary at width one costs either a free slot or a marked
position. The weight after factoring out the common binomial is
the sum of two simple fractions, with zero divided by zero set to zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def oneFree (s : ℕ) : Coeffs := boxes 1 s 0

def oneFrac (s t : ℕ) : ℝ := (t:ℝ)/((s:ℝ)+t)

def onePay (b s q m t : ℕ) : ℝ :=
  if b=0 then 1 else oneFrac s t + markRate q m

theorem one_free_eval (s t : ℕ) :
    oneFree s t = ((s+t).choose t:ℝ) := by
  change ((s+t).choose s:ℝ) = _
  rw [Nat.choose_symm_add]

theorem one_free_prior (s t : ℕ) : prior (oneFree s) t = oneFree s t * oneFrac s t := by
  cases t with
  | zero => simp [prior,oneFrac]
  | succ t =>
    rw [prior,one_free_eval,one_free_eval,oneFrac,Nat.cast_succ,← mul_div_assoc,
      eq_div_iff (by positivity)]
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq (s+t) t)
    rw [show s+(t+1)=s+t+1 by omega]
    push_cast at he
    linarith only [he]

theorem one_core_mark (hn : n+i=s+r+t) :
    Space.core 1 s n r i 1 = ((r-i).choose i:ℝ)*(oneFree s t * oneFrac s t) := by
  rw [← one_free_prior]
  cases t with
  | zero =>
    rw [prior,mul_zero]
    exact unary_before (by omega)
  | succ t =>
    rw [prior,one_free_eval]
    exact unary_core (by omega : n+i=1+s+r+t)

theorem one_count_zero (hn : n+i=s+r+t) :
    hitLine 1 0 s n r i = ((r-i).choose i:ℝ)*oneFree s t := by
  have he : hitLine 1 0 s n r i = Space.core 1 s n r i 0 := by
    cases r <;> simp [hitLine,Space.term]
  rw [he,one_free_eval]
  exact unary_core (by omega : n+i=0+s+r+t)

end Patterns.Weighted.AxisFlow
