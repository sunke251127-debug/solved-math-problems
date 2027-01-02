import SplitArc

/-! Combining the product bound with the internal charge. -/
namespace Screening.Split.Wide
variable {t h u v r R I B D L p A X Y : ℚ}

theorem both (ht : 4 ≤ t) (v0 : 0 ≤ v) (ord : v ≤ u)
    (r0 : 0 < r) (R0 : 0 < R)
    (il : 2*I ≤ r+R-2) (iu : 2*I ≤ 2*t-2-r-R)
    (a : v ≤ r) (b : u ≤ R) :
    (u+v)/t + gain u v r + gain v u R + I ≤ (t-2)/2 + envelope t (u-v) := by
  have pt : 0 < t := by linarith
  have l : 0 < r+R := by positivity
  have p := one_div_le_one_div_of_le (by norm_num) ht
  have q : 0 ≤ 1/t := by positivity
  have lp : (1+1/t)^2/4 ≤ 1/2 := by nlinarith
  have i : I ≤ (t-2)/2 := by linarith
  have iz : I+((1+1/t)^2/4)*(r+R) ≤ (t-2)/2+((1+1/t)^2/4)*t := by
    rcases le_total (r+R) t with le|ge
    · linarith only [i,mul_le_mul_of_nonneg_left le (show 0 ≤ (1+1/t)^2/4 by positivity)]
    · nlinarith only [iu,mul_le_mul_of_nonneg_right lp (sub_nonneg.mpr ge)]
  have aa : 0 ≤ 1-v/r := sub_nonneg.mpr ((div_le_one r0).mpr a)
  have bb : 0 ≤ 1-u/R := sub_nonneg.mpr ((div_le_one R0).mpr b)
  have hyp : 4/(r+R) ≤ 1/r+1/R := by
    field_simp
    nlinarith [sq_nonneg (r-R)]
  have prod := mul_le_mul_of_nonneg_left hyp (mul_nonneg (v0.trans ord) v0)
  have e : (u+v)/t + gain u v r + gain v u R ≤
      (1+1/t)*(u-v)+2*(1+1/t)*v-4*v*(v+(u-v))/(r+R) := by
    unfold gain
    rw [max_eq_right aa,max_eq_right bb]
    linear_combination prod
  have bd := e.trans (cap (sub_nonneg.mpr ord) v0 l)
  rcases le_max_iff.mp bd with c|c
  · linarith only [compare_line ht (u-v),i,c]
  · linarith only [compare_arc ht (u-v),iz,c]

theorem adjust (ht : 4 ≤ t) (v0 : 0 ≤ v) (ord : v ≤ u)
    (r0 : 0 < r) (R0 : 0 < R) (rt : r ≤ t-1) (Rt : R ≤ t-1)
    (il : 2*I ≤ r+R-2) (iu : 2*I ≤ 2*t-2-r-R)
    (pos : 0 < gain u v r + gain v u R) :
    (u+v)/t + gain u v r + gain v u R + I ≤ (t-2)/2 + envelope t (u-v) := by
  have i : I ≤ (t-2)/2 := by linarith
  have u0 := v0.trans ord
  by_cases a : v ≤ r
  · by_cases b : u ≤ R
    · exact both ht v0 ord r0 R0 il iu a b
    · refine (add_le_add (first_term ht (u:=u) (v:=v) (r:=r) (R:=R) ?_) i).trans_eq (add_comm _ _)
      unfold gain
      rw [max_eq_right (sub_nonneg.mpr ((div_le_one r0).mpr a)),
        max_eq_left (sub_nonpos.mpr ((one_le_div R0).mpr (le_of_not_ge b)))]
      have q := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left v0 r0 rt) u0
      linear_combination q
  · have z : max 0 (1-v/r) = 0 :=
      max_eq_left (sub_nonpos.mpr ((one_le_div r0).mpr (le_of_not_ge a)))
    by_cases b : u ≤ R
    · refine (add_le_add (first_term ht (u:=u) (v:=v) (r:=r) (R:=R) ?_) i).trans_eq (add_comm _ _)
      unfold gain
      rw [z,max_eq_right (sub_nonneg.mpr ((div_le_one R0).mpr b))]
      have q := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left u0 R0 Rt) v0
      linear_combination q + ord
    · unfold gain at pos
      rw [z,max_eq_left (sub_nonpos.mpr ((one_le_div R0).mpr (le_of_not_ge b)))] at pos
      linarith

def centre (t A : ℚ) := (A-(t-1)/2+1/t)/2
def curve (t A X : ℚ) := X*(A-X)+X/t+(t-1)/2*(A-X)

theorem narrow (ht : 4 ≤ t) (ha : 7*t ≤ 4*A) :
    -A + 2*(1/2+1/t)*centre t A + (t-1)*(1/2+1/t)^2/2 + (t-2)/2 +
      1/(2*(t-1)) < 0 := by
  have pt : 0 < t := by linarith
  have p := one_div_le_one_div_of_le (by norm_num) ht
  have p0 : 0 ≤ 1/t := by positivity
  have h : 1/(2*(t-1)) ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e : -A + 2*(1/2+1/t)*centre t A + (t-1)*(1/2+1/t)^2/2 + (t-2)/2 =
      -t/2+7/8+1/t+(1/t)^2/2-(A-7*t/4)*(1/2-1/t) := by
    unfold centre
    field_simp
    ring
  rw [e]
  nlinarith [mul_nonneg (show 0 ≤ A-7*t/4 by linarith) (show 0 ≤ 1/2-1/t by linarith)]

theorem broad (ht : 4 ≤ t) (ha : 7*t ≤ 4*A) :
    -A + centre t A + 3*(t-1)/8 + (t-2)/2 + (t-1)*(1/2+1/t)^2 +
      1/(2*(t-1)) < 0 := by
  have pt : 0 < t := by linarith
  have p := one_div_le_one_div_of_le (by norm_num) ht
  have h : 1/(2*(t-1)) ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e : -A + centre t A + 3*(t-1)/8 + (t-2)/2 + (t-1)*(1/2+1/t)^2 =
      -3/8+(1/t)/2-(1/t)^2-(A-7*t/4)/2 := by
    unfold centre
    field_simp
    ring
  rw [e]
  nlinarith [sq_nonneg (1/t)]

end Screening.Split.Wide
