import SplitHighSlope

/-! Reusable strict lower bounds in units of A(h-1). -/
namespace Screening.Split.High
variable {A h B η d D a k L U r R X Y Z t c w : ℚ}


def fund (A h : ℚ) := A*(h-1)

theorem Scale.fpos (g : Scale A h B η) : 0 < fund A h :=
  mul_pos g.Apos (by linarith only [g.low])

theorem Scale.estimate (g : Scale A h B η) (dd : 0 ≤ d)
    (aa : 0 ≤ a) (ab : a ≤ B)
    (n : k*(d+(a+1))*(B+a)^3 ≤ 2*η*B^3*(a+1)) :
    k < fund A h * rateAt h d a := by
  have b := g.Bpos
  have p := cube_pos (show 2 < h+a by linarith only [g.low,aa])
  have u := g.compare aa ab
  rw [rateAt,bonus,div_mul_div_comm,← mul_div_assoc,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (B+a)^3 by positivity)
  unfold fund
  have z := mul_le_mul_of_nonneg_right n p.le
  have t := mul_lt_mul_of_pos_right u (show 0 < 2*(a+1) by positivity)
  linarith only [z,t]

theorem Scale.wind (g : Scale A h B η) :
    η/2 < fund A h * High.wind h B := by
  have b := g.Bpos
  have p := cube_pos (show 2 < h+B by linarith only [g.low,b])
  have z := g.compare b.le le_rfl
  rw [High.wind,← mul_div_assoc,lt_div_iff₀ p]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ B^3 by positivity)
  unfold fund
  linarith only [z]

theorem Scale.simple (g : Scale A h B η) (dd : 0 ≤ d)
    (aa : 0 ≤ a) (ar : a ≤ r*B) (ru : r ≤ 1) (pp : 0 ≤ k)
    (test : k*(d+(a+1))*(1+r)^3 ≤ 2*η*(a+1)) :
    k < fund A h * rateAt h d a := by
  have b := g.Bpos
  have ab := ar.trans (mul_le_of_le_one_left b.le ru)
  apply g.estimate dd aa ab
  have y : B+a ≤ (1+r)*B := by linarith only [ar]
  have z := pow_le_pow_left₀ (by positivity) y 3
  have x := mul_le_mul_of_nonneg_left z (show 0 ≤ k*(d+(a+1)) by positivity)
  linarith only [x,mul_le_mul_of_nonneg_right test (show 0 ≤ B^3 by positivity)]

theorem Scale.from_low (g : Scale A h B η) (dd : 0 ≤ d)
    (kk : 0 ≤ k) (kn : k*(d+1) ≤ 2*η) :
    k < fund A h * rateAt h d 0 := by
  apply g.simple (r:=0) dd le_rfl (by simp) (by norm_num) kk
  simpa using kn

theorem Scale.endpoint (g : Scale A h B η) (dd : 0 ≤ d)
    (aa : 0 ≤ a) (ar : a ≤ r*B) (ru : r ≤ 1) (pp : 0 ≤ k)
    (lb : L ≤ a) (test : k*(d+(L+1))*(1+r)^3 ≤ 2*η*(L+1))
    (slope : k*(1+r)^3 ≤ 2*η) :
    k < fund A h * rateAt h d a := by
  apply g.simple dd aa ar ru pp
  linarith only [test,mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr lb)]

theorem Scale.interpolate (g : Scale A h B η) (dd : 0 ≤ d)
    (ll : 0 ≤ L) (lr : L ≤ R) (ru : R ≤ U)
    (p : k < fund A h * rateAt h d L) (q : k < fund A h * rateAt h d U) :
    k < fund A h * rateAt h d R := by
  have v := mul_le_mul_of_nonneg_left
    (ends (show 2 < h by linarith only [g.low]) dd ll lr ru) g.fpos.le
  rw [mul_min_of_nonneg _ _ g.fpos.le] at v
  exact lt_of_lt_of_le (lt_min p q) v

end Screening.Split.High
