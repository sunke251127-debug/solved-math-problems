import Patterns.ThirdBox

/-!
# Four coefficient tests for the adjacent quintic

The lower powers give a strict remainder. A shift of the activity
shows that division by its fifth power gives a decreasing function.
One more test bounds the lower powers for large activities. Finally
we compare neighboring quintics after normalization by the leading
coefficient.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Adjacent
open CoefficientBox CoefficientBox.B

def rest (d : Track) := diff d X Z - front d X * fifth Z

def scaled (d : Track) :=
  diff d X Z * fifth (Z+Y) - diff d X (Z+Y) * fifth Z - Z*Z*Z*Z*Y

def upper (d : Track) :=
  (diff d X 1 + Z*front d X) * ((1+Z)*(1+Z)*(1+Z)*(1+Z)) - diff d X (1+Z)

def move (d : Track) :=
  diff d (X+1) (1+Z) * front d X - diff d X (1+Z) * front d (X+1)

variable {d : Track} {x z t : ℝ}

theorem nonneg (a : B) (hc : ops.nn a.coeff = true) (hx : 0 ≤ x)
    (ht : 0 ≤ t) (hz : 0 ≤ z) : 0 ≤ value x t z a := by
  have hh := (((base_pos.lift hz).lift ht).lift hx).bounds a.coeff hc
  exact (Int.cast_nonneg hh.1).trans hh.2

theorem rest_sound (hd : d.base = true) (hc : check (rest d) = true)
    (hx : 0 ≤ x) (hz : 0 ≤ z) : 0 < d.delta x z - d.leading x*z^5 := by
  have h := B.sound _ _ _ _ hc hx (le_refl 0) hz
  simp only [rest,value_sub,value_mul,diff_eval hd,front_eval hd,fifth_eval,value_X,value_Z] at h
  rw [mul_assoc,← mul_sub] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem scaled_sound (hd : d.base = true) (hc : ops.nn (scaled d).coeff = true)
    (hx : 0 ≤ x) (hz : 0 < z) (ht : 0 < t) :
    0 < d.delta x z*(z+t)^5 - d.delta x (z+t)*z^5 := by
  have h := nonneg _ hc hx ht.le hz.le
  simp only [scaled,value_sub,value_mul,value_add,diff_eval hd,fifth_eval,value_X,
    value_Z,value_Y] at h
  have hg := (show 0 < z*z*z*z*t by positivity).trans_le (sub_nonneg.mp h)
  rw [mul_assoc,mul_assoc (362880^4:ℝ),← mul_sub] at hg
  exact pos_of_mul_pos_right hg (by positivity)

theorem upper_sound (hd : d.base = true) (hc : ops.nn (upper d).coeff = true)
    (hx : 0 ≤ x) (ht : 0 ≤ t) :
    d.delta x (1+t) ≤ (d.delta x 1 + t*d.leading x)*(1+t)^4 := by
  have h := nonneg _ hc hx (le_refl 0) ht
  simp only [upper,value_sub,value_mul,value_add,diff_eval hd,front_eval hd,value_X,value_Z] at h
  rw [value_num] at h
  norm_num at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 362880^4 by norm_num)
  convert h using 1 <;> ring

theorem move_sound (hd : d.base = true) (hc : check (move d) = true)
    (hx : 0 ≤ x) (hz : 1 ≤ z) :
    0 < d.delta (x+1) z*d.leading x - d.delta x z*d.leading (x+1) := by
  have h := B.sound _ _ _ _ hc hx (le_refl 0) (sub_nonneg.mpr hz)
  simp only [move,value_sub,value_mul,value_add,diff_eval hd,front_eval hd,value_X,value_Z] at h
  rw [value_num,Nat.cast_one,show 1+(z-1) = z by ring] at h
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 362880^4*362880^4 by norm_num)
  convert h using 1
  ring

end Patterns.Weighted.ScoreThree.Adjacent
