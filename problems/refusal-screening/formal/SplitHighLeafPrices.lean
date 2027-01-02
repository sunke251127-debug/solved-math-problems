import SplitHighEstimates

/-! The extra payment at a leaf. Only a bound on B-D is needed for the
interval calculation. -/
namespace Screening.Split.High
variable {A h B η d D a k L U r R X Y Z t c w : ℚ}


def leafPay (A h B D L Z : ℚ) :=
  (L-1)*(A/(h*(h-L))-1) + (D-L)*(fund A h*heavy h (B-D)-1) +
    Z*(fund A h*wind h B-(1+1/D))

theorem leaf_identity (hh : 2 < h) (pD : 0 < D) (ld : L ≤ D)
    (zz : 0 ≤ Z) (z : Z+D+1=h) (A B w : ℚ) :
    (h-1)*(A*oneCost B h D L Z-(w+1+1/D)) =
      2*A/h-(w*(h-1)+2)+leafPay A h B D L Z := by
  have hp : 0 < h := by linarith
  have hl : 0 < h-L := by linarith
  have hw : 0 < h-1 := by linarith
  have pay : (h-1)*A*(headPay h L+headPay h 1) =
      2*A/h+(L-1)*(A/(h*(h-L))) := by
    unfold headPay
    field_simp
    ring
  have a : Z/D=(h-1)/D-1 := by field_simp;linarith
  unfold oneCost leafPay fund
  simp only [div_eq_mul_inv] at pay a ⊢
  linarith only [pay,a,z]

structure Room (B h D L Z : ℚ) : Prop where
  big : 32 ≤ B
  degree : 20 ≤ D
  upper : D ≤ B
  leaf : 1 ≤ L
  many : L ≤ D
  z : 0 ≤ Z
  size : Z + D + 1 = h
  right : B-D=0 ∨ 1 ≤ B-D

theorem Room.slack (p : Room B h D L Z) (g : Scale A h B η) : Z ≤ B-D := by
  linarith only [p.size,g.max]

theorem Room.recip (p : Room B h D L Z) : 1/D ≤ 1/20 := by
  rw [div_le_iff₀ (by linarith only [p.degree] : 0 < D)]
  linarith only [p.degree]

theorem Room.head (p : Room B h D L Z) (g : Scale A h B η) :
    η*(32/33)*B/(B-(L-1)) ≤ A/(h*(h-L)) := by
  have bp := g.Bpos
  have v := g.Apos
  have q := g.pos
  have u : 0 < B-(L-1) := by linarith only [p.upper,p.many]
  have hx : 0 < h := by linarith only [g.low]
  have hl : 0 < h-L := by linarith only [p.size,p.z,p.many]
  have x : h ≤ 33/32*B := by linarith only [g.max,p.big]
  have y : h-L ≤ B-(L-1) := by linarith only [g.max]
  have z := mul_le_mul x y hl.le (by positivity)
  have a := mul_le_mul_of_nonneg_left z (show 0 ≤ η*(32/33)*B by positivity)
  have b := mul_le_mul_of_nonneg_right g.size u.le
  rw [div_le_div_iff₀ u (by positivity)]
  linarith only [a,b]

structure Interval (η r k : ℚ) : Prop where
  lo : 1/32 ≤ r
  hi : r ≤ 1
  pos : 0 ≤ k
  low : k*3*(1+1/32)^3 ≤ 4*η
  top : k*(1+(r*32+1))*(1+r)^3 ≤ 2*η*(r*32+1)
  slope : k*(1+r)^3 ≤ 2*η

theorem Interval.first (u : Interval η r k) (g : Scale A h B η) (bb : 32 ≤ B) :
    k < fund A h * rateAt h 1 1 := by
  apply g.simple (r:=1/32) (by norm_num) (by norm_num) (by linarith only [bb])
    (by norm_num) u.pos
  linarith only [u.low]

theorem Interval.last (u : Interval η r k) (g : Scale A h B η)
    (p : Room B h D L Z) (lr : 1 ≤ B-D) (rr : B-D ≤ r*B) :
    k < fund A h * heavy h (B-D) := by
  have rpos : 0 ≤ r := by linarith only [u.lo]
  have v := u.first g p.big
  have z := g.endpoint (d:=1) (k:=k) (L:=r*32) (a:=r*B)
    (by norm_num) (by linarith only [lr,rr]) le_rfl u.hi u.pos
    (mul_le_mul_of_nonneg_left p.big rpos) u.top u.slope
  rw [heavy,mul_min_of_nonneg _ _ g.fpos.le]
  exact lt_min v (g.interpolate (by norm_num) (by norm_num) lr rr v z)

end Screening.Split.High
