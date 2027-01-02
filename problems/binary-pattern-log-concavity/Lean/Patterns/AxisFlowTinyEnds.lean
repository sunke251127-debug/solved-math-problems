import Patterns.AxisFlowTinyRotate

/-!
# Estimating the two possible ends separately

At most two extra free steps precede an ordinary end.
At the other end a clock cancels part of the rotation
from the free steps. Both displacements are at most 2t
before the small geometric and root corrections.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_ordinary (hx : 0 < x) (hu : x ≤ 1/1000000000) (ht : 0 ≤ t) (hn : n ≤ 2)
    (ha : ‖A-1‖ ≤ 1/1000000) :
    ‖phaseFree x t^n*A-1‖ ≤ 2001/1000*t+1/1000000 := by
  have hh : x < 1 := by linarith only [hu]
  have hs : (n:ℝ) ≤ 2 := by exact_mod_cast hn
  have hl := phase_unit_le ((n:ℝ)*t)
  rw [abs_of_nonneg (by positivity)] at hl
  have hf : ‖phaseFree x t^n‖ ≤ 1 := by
    rw [norm_pow,phase_free_norm hx hh]
    exact pow_le_one₀ (wave_decay hh (arc_norm hx.le t)).1.le (wave_decay hh (arc_norm hx.le t)).2
  apply (tiny_triangle _ (phaseFree x t^n) _).trans
  rw [show phaseFree x t^n*A-phaseFree x t^n=phaseFree x t^n*(A-1) by ring,norm_mul]
  linarith only [mul_le_of_le_one_left (norm_nonneg (A-1)) hf,ha,
    tiny_triangle (phaseFree x t^n) (phaseUnit ((n:ℝ)*t)) 1,tiny_rotations hx hu ht n,
    hl,mul_le_mul_of_nonneg_right hs ht,ht]

theorem tiny_special (hx : 0 < x) (hu : x ≤ 1/1000000000) (ht : 0 ≤ t)
    (hn : 1 ≤ n) (hw : n ≤ 3) (hl : 1 ≤ y) (hy : y ≤ 3) :
    ‖phaseFree x t^n*phaseUnit (-y*t)-1‖ ≤ 2001/1000*t+1/1000000 := by
  have hs : (n:ℝ) ≤ 3 := by exact_mod_cast hw
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : |(n:ℝ)+ -y| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [hl,hy,hh,hs]
  apply (tiny_triangle _ (phaseUnit ((n:ℝ)*t)*phaseUnit (-y*t)) _).trans
  rw [← sub_mul,norm_mul,phase_norm_one,mul_one,phase_shift]
  have hm := phase_unit_le (((n:ℝ)+ -y)*t)
  rw [abs_mul,abs_of_nonneg ht] at hm
  linarith only [hm,tiny_rotations hx hu ht n,mul_le_mul_of_nonneg_right hd ht,
    mul_le_mul_of_nonneg_right hs ht,ht]

end Patterns.Weighted.AxisFlow
