import Patterns.RayTop
import Patterns.JointRate

/-!
# The gap divided by the activity

Normalize the three row polynomials before taking their ratio.
One factorial factor remains. At even row index the adjacent product
has two fewer powers of the reciprocal activity in its denominator.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint Polynomial

variable (c : Center) {t u : ℝ}

def entryForm (i : ℕ) :=
  revTable c.p (boundary c) (i+degreeShift c) (i+rowShift c) (offset c)

def entryAt (t u : ℝ) (i : ℕ) := atPair t u (entryForm c i)

theorem entry_eval (ht : 0 < t) (u : ℝ) (i : ℕ) :
    entryAt c t u i =
      t^((i+rowShift c)/2) * atPair (1/t) u (countForm c i) :=
  rev_eval ht u _ _ _ _ _

theorem entry_origin (i : ℕ) :
    entryAt c 0 0 i = lead c.p (boundary c) (i+rowShift c) :=
  origin _ _ _ _ _

theorem entry_positive (i : ℕ) : 0 < entryAt c 0 0 i := by
  rw [entry_origin]
  exact lead_pos c.hp _ _

def pref : ℝ :=
  ((c.k:ℝ)+1) * ((c.k:ℝ)+degreeShift c) / ((c.k:ℝ)+degreeShift c+1)

def prefQ : ℚ :=
  ((c.k:ℚ)+1) * ((c.k:ℚ)+degreeShift c) / ((c.k:ℚ)+degreeShift c+1)

def parityFactor : Form :=
  if (c.k+rowShift c)%2 = 0 then (C X)^2 else 1

def factor (t : ℝ) : ℝ := if (c.k+rowShift c)%2 = 0 then t^2 else 1

def compactGap : Fraction :=
  ⟨((c.k:Form)+1) * C X * entryForm c c.k ^ 2 -
      C (C (prefQ c)) * parityFactor c * entryForm c (c.k-1) * entryForm c (c.k+1),
    entryForm c c.k ^ 2⟩

theorem regular (h : entryAt c t u c.k ≠ 0) :
    atPair t u (compactGap c).bot ≠ 0 := by
  change atPair t u (entryForm c c.k ^ 2) ≠ 0
  rw [map_pow]
  exact pow_ne_zero _ h

theorem regular_zero : atPair 0 0 (compactGap c).bot ≠ 0 :=
  regular c (entry_positive c _).ne'

theorem pref_eval (t u : ℝ) : atPair t u (C (C (prefQ c))) = pref c := by
  rw [pair_C,aeval_C]
  simp only [prefQ,pref,map_div₀,map_mul,map_add,map_natCast,map_one]

theorem factor_eval (t u : ℝ) : atPair t u (parityFactor c) = factor c t := by
  unfold parityFactor factor
  split <;> simp

theorem gap_value (h : entryAt c t u c.k ≠ 0) :
    (compactGap c).val t u = ((c.k:ℝ)+1)*t -
      pref c * factor c t * entryAt c t u (c.k-1) * entryAt c t u (c.k+1) /
        entryAt c t u c.k ^ 2 := by
  unfold entryAt at h ⊢
  simp only [Fraction.val,compactGap,map_sub,map_mul,map_add,map_one,map_natCast,
    map_pow,pref_eval,factor_eval,show atPair t u (C X) = t by simp]
  rw [sub_div,mul_div_cancel_right₀ _ (pow_ne_zero 2 h)]

end Patterns.Weighted.Ray
