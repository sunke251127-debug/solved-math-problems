import Patterns.AxisFlowSixWindowPace

/-!
# The retained position after all four-position shifts

Take the common pace step at the last position. Use the stronger accumulated gain only in the short range.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixWindow

theorem lead (hw : q+2*d ≤ u) (hv : v+1 ≤ t+4*d)
    (hx : 0 < X) (hy : 0 < Y)
    (hr : Y*(((t:ℝ)+1)*(t+2)*scoreRate 6 s q t) ≤
      X*((((t+4*d:ℕ):ℝ)+1)*(((t+4*d:ℕ):ℝ)+2)*scoreRate 6 s (q+2*d) (t+4*d))) :
    scoreRate 6 s q t ≤
      ((((t:ℝ)+4*d)*(t+4*d+1)*fivePace s*X)/(((t:ℝ)+1)*(t+2)*Y))*scoreRate 6 s u v := by
  have hp : 1 ≤ 6 := by decide
  obtain ⟨b,hb⟩ : ∃ b, t+4*d=b+1 := ⟨t+4*d-1,by omega⟩
  rw [hb,Nat.cast_succ] at hr
  have hh := rate_step (by decide : 5 ≤ 6) s (q+2*d) b
  have ha := score_rate_gates hp s (q+2*d) (u-(q+2*d)) b
  rw [Nat.add_sub_of_le hw] at ha
  have hf := ha.trans (score_rate_falls hp s u (by omega : v ≤ b))
  have hp' := five_pace_pos s
  rw [show (t:ℝ)+4*d = (b:ℝ)+1 by exact_mod_cast hb]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hr,mul_le_mul_of_nonneg_left hh hx.le,
    mul_le_mul_of_nonneg_left hf (show 0 ≤ X*fivePace s*((b:ℝ)+1)*(b+2) by positivity)]

theorem compare_rate (early : Bool) (hs : 4 ≤ s) (hq : q+2*d ≤ s)
    (hw : q+2*d ≤ u) (hv : v+1 ≤ t+4*d) (ht : early → t+4*d ≤ s+q+1) :
    scoreRate 6 s q t ≤
      (SixCheck.factor early s ((q:ℝ)+1) d t*((q:ℝ)+1+d)/((q:ℝ)+1))*scoreRate 6 s u v := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  cases early
  · have h := WindowSlope.iterate (by decide : 5 ≤ 6) hs hq t
    rw [show (6:ℕ)-2=4 by decide] at h
    have hh := lead (q:=q) (s:=s) (d:=d) hw hv (X:=1) (Y:=1) one_pos one_pos (by simpa using h)
    refine hh.trans_eq ?_
    simp only [SixCheck.factor,SixCheck.up,SixCheck.down,Bool.false_eq_true,if_false,fivePace]
    field_simp
  have hh := lead (q:=q) (s:=s) (d:=d) hw hv (by positivity : 0 < (s:ℝ)+q+2*d)
    (by positivity : 0 < (s:ℝ)+q+2*d+d) (repeat_delay hs hq (ht rfl))
  refine hh.trans_eq ?_
  simp only [SixCheck.factor,SixCheck.up,SixCheck.down,if_true,fivePace,
    show (s:ℝ)+(q+1)-1 = (s:ℝ)+q by ring,
    show (s:ℝ)+q+3*d=(s:ℝ)+q+2*d+d by ring]
  field_simp

end SixWindow

end Patterns.Weighted.AxisFlow
