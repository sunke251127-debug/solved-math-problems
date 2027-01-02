import SplitHighLeafPrices

/-! When c is at least three one interval suffices. At the endpoint B=D
we also record the comparison with the unit scale. -/
namespace Screening.Split.High
variable {A h B η d D a k L U r R X Y Z t c w : ℚ}


theorem last_neighbour (p : Room B h D L Z) (g : Scale A h B 1) (r : B-D=0)
    (gap : L=1 ∨ 2 ≤ L) :
    0 < leafPay A h B D L Z := by
  have z : Z=0 := by linarith only [p.slack g,r,p.z]
  have cost : 1 < fund A h*heavy h (B-D) := by
    rw [heavy,r,mul_min_of_nonneg _ _ g.fpos.le]
    refine lt_min ?_ (g.from_low (by norm_num) (by norm_num) (by norm_num))
    apply g.simple (r:=1/32) (by norm_num) (by norm_num) (by linarith only [p.big])
      (by norm_num) (by norm_num) (by norm_num)
  have le := sub_nonneg.mpr p.many
  unfold leafPay
  rw [z,zero_mul,add_zero]
  rcases p.leaf.eq_or_lt with e|e
  · rw [← e,sub_self,zero_mul,zero_add]
    exact mul_pos (by linarith only [p.degree]) (sub_pos.mpr cost)
  have lh : 0 < h-L := by linarith only [p.many,p.size,p.z]
  have hx : 0 < h := by linarith only [g.low]
  have n : 0 ≤ B-1 := by linarith only [p.big]
  have large := gap.resolve_left e.ne.symm
  have a : h*(h-L) ≤ (B+1)*(B-1) :=
      mul_le_mul g.max (by linarith only [g.max,large]) lh.le (by linarith)
  have v : 1 < A/(h*(h-L)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [a,g.size]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) (sub_pos.mpr v))
    (mul_nonneg le (sub_pos.mpr cost).le)

theorem strong_leaf (p : Room B h D L Z) (g : Scale A h B η)
    (v : Interval η r (7/6)) (rr : B-D ≤ r*B) (e : 7/6 ≤ η*32/33)
    (rest : Z*(21/20-η/2) < (D-1)/6) :
    0 < leafPay A h B D L Z := by
  have rate : 7/6 < fund A h * heavy h (B-D) := by
    rcases p.right with eq|l
    · rw [heavy,eq,mul_min_of_nonneg _ _ g.fpos.le]
      exact lt_min (v.first g p.big)
        (g.from_low (by norm_num) (by norm_num) (by linarith only [e]))
    · exact v.last g p l rr
  have a : 7/6 ≤ A/(h*(h-L)) := by
    refine le_trans ?_ (p.head g)
    rw [le_div_iff₀ (by linarith only [p.many,p.upper] : 0 < B-(L-1))]
    linarith only [mul_le_mul_of_nonneg_right e g.Bpos.le,p.leaf]
  have x := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr p.leaf)
  have y := mul_le_mul_of_nonneg_left rate.le (sub_nonneg.mpr p.many)
  have z := mul_le_mul_of_nonneg_left g.wind.le p.z
  have u := mul_le_mul_of_nonneg_left p.recip p.z
  unfold leafPay
  linarith only [x,y,z,u,rest]

theorem third_leaf (p : Room B h D L Z) (g : Scale A h B (25/18))
    (r : 4*(B-D) ≤ B+5) : 0 < leafPay A h B D L Z := by
  have rr : B-D ≤ 29/100*B := by linarith only [p.big,r]
  refine strong_leaf p g (r:=29/100) (by constructor <;> norm_num) rr (by norm_num) ?_
  linarith only [p.big,p.slack g,rr]

theorem big_leaf (p : Room B h D L Z) (g : Scale A h B (5/3))
    (r : 3*(B-D) ≤ B+2) : 0 < leafPay A h B D L Z := by
  have rr : B-D ≤ 36/100*B := by linarith only [p.big,r]
  refine strong_leaf p g (r:=36/100) (by constructor <;> norm_num) rr (by norm_num) ?_
  linarith only [p.big,p.slack g,rr]

end Screening.Split.High
