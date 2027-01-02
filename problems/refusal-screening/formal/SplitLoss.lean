import SplitScale

/-! If a minimum cover has fewer than 80 points, packing with price
m+1 absorbs the support term once the prescribed size reaches 97. -/
namespace Screening.Split
open Screening.Plane

theorem headroom {t s r : ℚ} (ht : 97 ≤ t) (hs : t ≤ 2*s)
    (hr : 0 ≤ r) (small : r ≤ 79) :
    r*(2*(t+s)+5-r)^2+8*t < t*(2*s+t+2)^2 := by
  let X := 2*(t+s)+5-79
  have xmin : 217 ≤ X := by unfold X;linarith
  have q : r*(2*X+79-r) ≤ X^2 := by
    nlinarith [sq_nonneg (X-217),mul_le_mul_of_nonneg_right small
      (by linarith : 0 ≤ 2*X+79-r)]
  have p : r*(2*(t+s)+5-r)^2 ≤ 79*X^2 := by
    have a := mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr q)
    rw [show 2*(t+s)+5-r = X+79-r by unfold X;ring]
    nlinarith only [a]
  let u := t-97
  let v := 2*s-t
  have up : 0 ≤ u := by unfold u;linarith
  have vp : 0 ≤ v := by unfold v;linarith
  have k : t*(2*s+t+2)^2-79*X^2-8*t =
      5545+11598*u+3738*v+461*u^2+306*u*v+18*v^2+u*(2*u+v)^2 := by
    unfold X u v
    ring
  have z : 0 < t*(2*s+t+2)^2-79*X^2-8*t := by rw [k];positivity
  linarith only [p,z]

theorem weighted_headroom {r t s a b : ℕ} (ht : 97 ≤ t) (hs : t ≤ 2*s)
    (rp : 0 < r) (small : r ≤ 79) (lim : r ≤ b+1) (bud : b+a ≤ t+s) :
    (a+1)*capacity r b < target t s-t := by
  have cap : 2*(capacity r b:ℚ)+(r:ℚ)*r=r*(2*(b:ℚ)+3) := by
    exact_mod_cast capacity_formula rp lim
  have r0 : (0:ℚ) ≤ r := by positivity
  have tp : (0:ℚ) < t := by exact_mod_cast (by omega : 0 < t)
  have l : (r:ℚ) ≤ b+1 := by exact_mod_cast lim
  have k : (b:ℚ)+a ≤ t+s := by exact_mod_cast bud
  have h := headroom (t:=t) (s:=s) (r:=r) (by exact_mod_cast ht) (by exact_mod_cast hs)
     r0 (by exact_mod_cast small)
  have goal := scale_lower (by omega : 3 ≤ t) hs
  unfold scale at goal
  rw [lt_div_iff₀ (by positivity : 0 < 2*(t:ℚ))] at goal
  have gap : 4*(2*((a:ℚ)+1))*(2*(b:ℚ)+3-r) ≤ (2*(t+(s:ℚ))+5-r)^2 := by
    nlinarith [sq_nonneg (2*((a:ℚ)+1)-(2*(b:ℚ)+3-r)),
      mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ 2*(t+(s:ℚ))+5-r+
        (2*((a:ℚ)+1)+(2*(b:ℚ)+3-r)) by linarith)]
  have room : 16*((a:ℚ)+1)*capacity r b ≤ r*(2*(t+(s:ℚ))+5-r)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left gap r0,
      congrArg (fun z : ℚ => ((a:ℚ)+1)*z) cap]
  have eq : ((a:ℚ)+1)*capacity r b+t < target t s := by linarith only [goal,h,room]
  have v : (a+1)*capacity r b+t < target t s := by exact_mod_cast eq
  omega

end Screening.Split
