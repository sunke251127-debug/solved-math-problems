import SplitHighLeafPrices

/-! The unit scale uses six rational tangents. There is no limiting or
floating-point step in any interval. -/
namespace Screening.Split.High
variable {A h B η d D a k L U r R X Y Z t c w : ℚ}


theorem tangent (p : Room B h D L Z) (g : Scale A h B 1) (q : ℚ) :
    32/33*(q^2*(L-1)-(q-1)^2*B) ≤ (L-1)*(A/(h*(h-L))) := by
  have w := mul_le_mul_of_nonneg_left (p.head g) (sub_nonneg.mpr p.leaf)
  apply le_trans _ w
  rw [← mul_div_assoc,le_div_iff₀ (by linarith only [p.upper,p.many] : 0 < B-(L-1))]
  linarith only [sq_nonneg (q*(B-(L-1))-B)]

theorem line_test (p : Room B h D L Z) (g : Scale A h B 1)
    (lr : 1 ≤ B-D) (q : ℚ) (v : Interval 1 r k)
    (rr : B-D ≤ r*B)
    (test : 0 < (32/33*q^2-k)*(L-1)+(k-1)*(D-1)-32/33*(q-1)^2*B-11/20*Z) :
    0 < leafPay A h B D L Z := by
  have x := tangent p g q
  have y := mul_le_mul_of_nonneg_left (v.last g p lr rr).le (sub_nonneg.mpr p.many)
  have z := mul_le_mul_of_nonneg_left g.wind.le p.z
  have u := mul_le_mul_of_nonneg_left p.recip p.z
  unfold leafPay
  linarith only [x,y,z,u,test]

theorem light_leaf (p : Room B h D L Z) (g : Scale A h B 1) (lr : 1 ≤ B-D)
    (hi : 3*(B-D) ≤ B+2) (many : 2*(B-D-1) ≤ L-1) :
    0 < leafPay A h B D L Z := by
  rcases le_total (B-D) (150/1000*B) with r1|l1
  · refine line_test p g lr (1080/1000) (k:=1120/1000) (r:=150/1000)
      (by constructor <;> norm_num) r1 ?_
    linarith only [p.big,p.leaf,p.slack g,many,r1]
  rcases le_total (B-D) (170/1000*B) with r2|l2
  · refine line_test p g lr (1320/1000) (k:=1080/1000) (r:=170/1000)
      (by constructor <;> norm_num) r2 ?_
    linarith only [p.big,p.leaf,p.slack g,many,r2,l1]
  rcases le_total (B-D) (190/1000*B) with r3|l3
  · refine line_test p g lr (1390/1000) (k:=1035/1000) (r:=190/1000)
      (by constructor <;> norm_num) r3 ?_
    linarith only [p.big,p.leaf,p.slack g,many,r3,l2]
  rcases le_total (B-D) (215/1000*B) with r4|l4
  · refine line_test p g lr (1480/1000) (k:=985/1000) (r:=215/1000)
      (by constructor <;> norm_num) r4 ?_
    linarith only [p.big,p.leaf,p.slack g,many,r4,l3]
  rcases le_total (B-D) (260/1000*B) with r5|l5
  · refine line_test p g lr (1580/1000) (k:=900/1000) (r:=260/1000)
      (by constructor <;> norm_num) r5 ?_
    linarith only [p.big,p.leaf,p.slack g,many,r5,l4]
  have r6 : B-D ≤ 360/1000*B := by linarith only [hi,p.big]
  refine line_test p g lr (1840/1000) (k:=730/1000) (r:=360/1000)
    (by constructor <;> norm_num) r6 ?_
  linarith only [p.big,p.leaf,p.slack g,many,r6,l5]

end Screening.Split.High
