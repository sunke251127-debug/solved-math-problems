import Patterns.AxisFlowRow

/-!
# Derivatives at consecutive block lengths

Subtract the derivative at length n from the derivative at
length n+p. The ordinary score at n has exactly one fewer
unit. Every summand that survives is nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {n : ℕ} {z : ℝ}

theorem shift_mark (e : ℝ) (p n s r a : ℕ) (z : ℝ) :
    mix marked e p (n+p) s r (a+p) z = mix marked e p n s r a z := by
  simp only [mix,front,move_mark]

theorem shift_single (e : ℝ) (p n s r a : ℕ) (z : ℝ) :
    mix singles e p (n+p) s r (a+p) z = mix singles e p n s r a z := by
  simp only [mix,front,move_singles]

theorem difference (c : Center) (n i : ℕ) (z : ℝ) :
    atLength marked c (n+c.p) (i+1) z - atLength marked c n (i+1) z =
      atLength singles c n i z := by
  have hh := mix_shorten (boundary c) c.p (n+c.p)
    (i+degreeShift c) (i+rowShift c) (offset c) z
  rw [shift_mark,shift_single] at hh
  unfold atLength
  rw [show i+1+degreeShift c=i+degreeShift c+1 by omega,
    show i+1+rowShift c=i+rowShift c+1 by omega]
  exact hh

theorem nonneg (c : Center) (n i : ℕ) (hz : 0 ≤ z) :
    0 ≤ atLength singles c n i z := by
  unfold atLength mix front
  exact add_nonneg (singles_nn _ _ _ _ _ hz)
    (by split
        · exact le_rfl
        exact mul_nonneg (Nat.cast_nonneg _) (singles_nn _ _ _ _ _ hz))

theorem increase (c : Center) (n i : ℕ) (hz : 0 ≤ z) :
    atLength marked c n (i+1) z ≤ atLength marked c (n+c.p) (i+1) z := by
  rw [← sub_nonneg,difference]
  exact nonneg c n i hz

theorem start (c : Center) (hn : n ≤ c.p) (i : ℕ) (z : ℝ) :
    atLength marked c n (i+1) z = 0 := by
  have he r : marked c.p n (i+1+degreeShift c) r (offset c) z = 0 :=
    short_mark _ _ _ _ _ _ (by omega) (by omega)
  simp [atLength,mix,front,he]

end Patterns.Weighted.AxisFlow
