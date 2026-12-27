import Patterns.PermanentCounts

/-!
# Clearing the integer slope of a fixed center

The denominator is positive at every listed length. Multiply
by the square of the middle count to compare the exact rational
function with the limiting rate in the strip argument.
-/

noncomputable section
namespace Patterns.Weighted.Permanent
open Axis Recovery

variable {c : Center} {P K k : ℕ} {u v : Bool}

theorem clear_rate (p k : ℕ) (u v : Bool) (hp : 5 ≤ p) :
    (k+1)*left k u v*ways (size k u+2) (p-3-2)*den p k u =
      num p k u v*(ways (size k u) (p-3))^2 := by
  let T := size k u
  let b := p-3
  have hb : 2 ≤ b := by unfold b; omega
  change (k+1)*left k u v*ways (T+2) (b-2)*((T+1)*(T+2)*rising T b) =
    (k+1)*left k u v*b*(b-1)*b.factorial*(ways T b)^2
  rw [← clear_ways]
  calc
    _ = (k+1)*left k u v*((T+1)*(T+2)*ways (T+2) (b-2))*(ways T b*b.factorial) := by ring
    _ = _ := by rw [right_shift T hb]; ring

def rate (p k : ℕ) (u v : Bool) : ℝ := num p k u v / (den p k u : ℝ)

theorem speed (h : Space.Strip c 0 1) (hk : 4 ≤ c.k) :
    Space.speed c 1 0 0 = rate c.p c.k c.base c.start := by
  have hm : 0 < (Space.center c 0 1 : ℝ) := h.center.2 ▸ h.center.1.pos
  have hd : 0 < (den c.p c.k c.base : ℝ) := by exact_mod_cast den_pos c.p c.k c.base
  rw [Space.speed,rate,h.left.2,h.right.2,h.center.2,
    div_eq_div_iff (by positivity) hd.ne',left_eq hk,middle_eq h.wide,right_eq h.wide]
  exact_mod_cast clear_rate c.p c.k c.base c.start h.wide

theorem above (hp : 1 ≤ P) (he : verify (sign P K (firstOddAtLeast K)) = true)
    (hK : K ≤ k) (hk : k < 15) (hm : marked P K k u v = true) :
    Ray.rate P (firstOddAtLeast K) < rate P k u v := by
  have hd : 0 < (den P k u : ℝ) := by exact_mod_cast den_pos P k u
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hp
  rw [Ray.rate,rate,div_lt_div_iff₀ (by positivity) hd]
  exact_mod_cast marked_rate he hK hk hm

theorem below (hp : 1 ≤ P) (he : verify (sign P K (firstOddAtLeast K)) = true)
    (hK : K ≤ k) (hk : k < 15) (hm : ¬marked P K k u v = true) :
    rate P k u v < Ray.rate P (firstOddAtLeast K) := by
  have hd : 0 < (den P k u : ℝ) := by exact_mod_cast den_pos P k u
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hp
  rw [Ray.rate,rate,div_lt_div_iff₀ hd (by positivity)]
  exact_mod_cast unmarked_rate he hK hk hm

end Patterns.Weighted.Permanent
