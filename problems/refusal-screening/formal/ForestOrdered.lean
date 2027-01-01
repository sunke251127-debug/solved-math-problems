import ForestPair

/-! A common linear term controls either direction of the reciprocal charge. -/
namespace Screening.Forest

theorem one_bound {S D w d : ℝ} (p : 0 ≤ D) (q : D ≤ 1)
    (s : D ≤ S) (v : S+D ≤ 2) (dw : |d| ≤ w) :
    one S D w d ≤ target D w d := by
  rcases le_total w 1 with h|h
  · exact one_small p q dw h
  apply le_trans _ ((coarse_adjusted S D w d).trans (adjusted_large p q h))
  unfold one
  linarith only [mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr v)]

theorem two_base (S w d : ℝ) :
    S-S^2+w*(1-S)/2-(w^2+d^2)/8 ≤ 1/4+w/4 := by
  linarith only [sq_nonneg (4*S-2+w),sq_nonneg w,sq_nonneg d]

theorem extend_bound {S D w d L : ℝ} (h : D ≤ L) (pos : 0 ≤ D+d/2)
    (inc : 0 ≤ D-(D+d/2)/4-1/2)
    (ep : both S L w d ≤ target L w d) :
    both S D w d ≤ target D w d := by
  have a : 0 ≤ L+d/2 := by linarith only [pos,h]
  have e := mul_le_mul (show D+d/2 ≤ L+d/2 by linarith only [h])
    (show D-(D+d/2)/4-1/2 ≤ L-(L+d/2)/4-1/2 by linarith only [h]) inc a
  unfold both adj target at *
  rw [abs_of_nonneg a] at ep
  rw [abs_of_nonneg pos]
  linarith only [ep,e]

theorem two_bound {S D w d : ℝ} (p : 0 ≤ D) (q : D ≤ 1)
    (s : D ≤ S) (dw : |d| ≤ w) (small : w ≤ 1) :
    both S D w d ≤ target D w d := by
  rcases le_total (D+d/2) 0 with h|h
  · unfold both adj target
    linarith only [two_base S w d,mul_nonpos_of_nonneg_of_nonpos p h,
      sq_nonneg (D+d/2),abs_nonneg (D+d/2)]
  rcases le_total (D-(D+d/2)/4-1/2) 0 with k|k
  · unfold both adj target
    linarith only [two_base S w d,mul_nonpos_of_nonneg_of_nonpos h k,le_abs_self (D+d/2)]
  rcases le_total S 1 with j|j
  · apply extend_bound s h k
    apply le_trans _ (one_small (S := S) (p.trans s) j dw small)
    unfold both one
    linarith only
  apply extend_bound q h k
  apply le_trans _ (one_small (S := S) zero_le_one (le_refl 1) dw small)
  unfold both one
  linarith only [mul_nonneg (sub_nonneg.mpr j) (show 0 ≤ 3*S+1 by linarith only [j])]

theorem ordered_local {S D w d : ℝ} (p : 0 ≤ D) (q : D ≤ 1)
    (s : D ≤ S) (v : S+D ≤ 2) (dw : |d| ≤ w) :
    max (both S D w d) (one S D w d) ≤ target D w d := by
  refine max_le ?_ (one_bound p q s v dw)
  rcases le_total w 1 with h|h
  · exact two_bound p q s dw h
  apply le_trans _ ((coarse_adjusted S D w d).trans (adjusted_large p q h))
  unfold both
  linarith only [mul_nonneg (sub_nonneg.mpr s) (add_nonneg (p.trans s) p)]

end Screening.Forest
