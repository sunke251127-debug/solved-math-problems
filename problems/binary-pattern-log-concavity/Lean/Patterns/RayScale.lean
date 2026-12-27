import Patterns.RayGap

/-!
# Canceling the factorials and the powers of t

The three factorials are taken at s, s+1 and s+2.
For the activity exponent, a central even index has one more
pair of dimers than its neighbors combined, and an odd one has one less.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint

variable {t u z : ℝ}

theorem factorials (s : ℕ) (a b d k : ℝ) (hb : b ≠ 0) :
    k*((b/((s+1).factorial:ℝ))^2 -
      a/(s.factorial:ℝ)*(d/((s+2).factorial:ℝ))) / (b/((s+1).factorial:ℝ))^2 =
      k - k*((s:ℝ)+1)/((s:ℝ)+1+1) * a*d/b^2 := by
  have hf : 0 < (s.factorial:ℝ) := by positivity
  rw [Nat.factorial_succ (s+1),Nat.factorial_succ s]
  push_cast
  field_simp <;> ring

variable (c : Center)

theorem old_value (h : atPair z u (countForm c c.k) ≠ 0) :
    (quotient c).val z u = ((c.k:ℝ)+1) -
      pref c * atPair z u (countForm c (c.k-1)) * atPair z u (countForm c (c.k+1)) /
        atPair z u (countForm c c.k) ^ 2 := by
  have hk := c.hk
  simp only [Fraction.val,quotient,map_mul,map_sub,map_pow,map_add,map_natCast,map_one,
    normalized_eval]
  rw [show c.k+degreeShift c = c.k-1+degreeShift c+1 by omega,
    show c.k+1+degreeShift c = c.k-1+degreeShift c+2 by omega,factorials _ _ _ _ _ h]
  rw [show ((c.k-1+degreeShift c:ℕ):ℝ)+1 = (c.k:ℝ)+degreeShift c by
    exact_mod_cast (by omega : c.k-1+degreeShift c+1 = c.k+degreeShift c)]
  rfl

theorem balance (t : ℝ) :
    factor c t * t^((c.k-1+rowShift c)/2) * t^((c.k+1+rowShift c)/2) =
      t * (t^((c.k+rowShift c)/2))^2 := by
  have hk := c.hk
  rw [factor,← pow_mul,← pow_succ']
  split
  · rw [← pow_add,← pow_add]
    congr 1 <;> omega
  rw [one_mul,← pow_add]
  congr 1 <;> omega

theorem cancel_power {l h r f : ℝ} (q a b d k : ℝ)
    (hh : h ≠ 0) (hb : b ≠ 0) (he : f*l*r = t*h^2) :
    k*t - q*f*(l*a)*(r*d)/(h*b)^2 = t*(k-q*a*d/b^2) := by
  rw [show q*f*(l*a)*(r*d) = (q*a*d)*(f*l*r) by ring,he]
  field_simp
  ring

theorem rescaled (ht : 0 < t) (h : atPair (1/t) u (countForm c c.k) ≠ 0) :
    (compactGap c).val t u = t*(quotient c).val (1/t) u := by
  have hb : entryAt c t u c.k ≠ 0 := by rw [entry_eval c ht]; positivity
  rw [gap_value c hb,old_value c h,entry_eval c ht,entry_eval c ht,entry_eval c ht]
  exact cancel_power _ _ _ _ _ (by positivity) h (balance c t)

end Patterns.Weighted.Ray
