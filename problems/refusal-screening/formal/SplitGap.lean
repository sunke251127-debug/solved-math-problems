import SplitEnvelope
import SplitScale

/-! Strict price for a missing pair, including integer rounding. -/
namespace Screening.Split.Wide
variable {t h u v r R I B D L p A X Y : ℚ}

theorem square (h0 : 0 < h) (p B : ℚ) :
    p*B-B^2/h ≤ h*p^2/4 := by
  rw [sub_le_iff_le_add,← sub_le_iff_le_add', le_div_iff₀ h0]
  nlinarith [sq_nonneg (2*B-h*p)]

theorem gap (ht : 4 ≤ t) (ha : 7*t ≤ 4*A)
    (v0 : 0 ≤ v) (ord : v ≤ u)
    (r0 : 0 < r) (R0 : 0 < R) (rt : r ≤ t-1) (Rt : R ≤ t-1)
    (il : 2*I ≤ r+R-2) (iu : 2*I ≤ 2*t-2-r-R)
    (eq : u-v=X-Y) (sub : u+v ≤ X+Y) :
    -A+(X+Y)/2+(u+v)/t+gain u v r+gain v u R+I <
       ((X-centre t A)^2+(Y-centre t A)^2-1/2)/(t-1) := by
  have hp : 0 < t-1 := by linarith
  rcases lt_or_ge 0 (gain u v r+gain v u R) with pos|zero
  · have z := adjust ht v0 ord r0 R0 rt Rt il iu pos
    rw [eq] at z
    unfold envelope at z
    have f := square hp (1/2) (((X+Y)/2)-centre t A)
    have k := square hp 1 ((X-Y)/2)
    have a := broad ht ha
    rw [← div_div] at z a
    linear_combination z + a + 2*f + k
  · have z : I ≤ (t-2)/2 := by linarith
    have g := div_le_div_of_nonneg_right sub (show 0 ≤ t by linarith)
    have f := square hp (1/2+1/t) (X-centre t A)
    have k := square hp (1/2+1/t) (Y-centre t A)
    have a := narrow ht ha
    rw [← div_div] at a
    linear_combination zero + z + g + a + f + k

theorem symmetric_gap (ht : 4 ≤ t) (ha : 7*t ≤ 4*A)
    (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (r0 : 0 < r) (R0 : 0 < R) (rt : r ≤ t-1) (Rt : R ≤ t-1)
    (il : 2*I ≤ r+R-2) (iu : 2*I ≤ 2*t-2-r-R)
    (eq : u-v=X-Y) (sub : u+v ≤ X+Y) :
    -A+(X+Y)/2+(u+v)/t+gain u v r+gain v u R+I <
       ((X-centre t A)^2+(Y-centre t A)^2-1/2)/(t-1) := by
  rcases le_total v u with a|b
  · exact gap ht ha v0 a r0 R0 rt Rt il iu eq sub
  · have p := gap (X:=Y) (Y:=X) ht ha u0 b R0 r0 Rt rt (by linarith)
      (by linarith) (by linarith) (by linarith) (I:=I)
    rw [add_comm v u,add_comm Y X,add_comm ((Y-centre t A)^2)] at p
    linarith

theorem curve_eq (t A X Y : ℚ) :
    curve t A X - curve t A Y =
      (Y-centre t A)^2-(X-centre t A)^2 := by
  unfold centre curve
  ring

theorem rounding {t s : ℕ} (ht : 4 ≤ t) (ha : t ≤ 2*s) :
    ((best t s:ℚ)-centre t (s+2))^2 ≤ 1/4 := by
  have l : 2*s+4 ≤ 4*best t s+t := by unfold best;omega
  have h : 4*best t s+t ≤ 2*s+7 := by unfold best;omega
  have tl : 2*(s:ℚ)+4 ≤ 4*best t s+t := by exact_mod_cast l
  have th : 4*(best t s:ℚ)+t ≤ 2*s+7 := by exact_mod_cast h
  have tq : (4:ℚ) ≤ t := by exact_mod_cast ht
  have ip : 0 < 1/(t:ℚ) := by positivity
  have p := one_div_le_one_div_of_le (by norm_num) tq
  have a : -1/2 ≤ (best t s:ℚ)-centre t (s+2) := by unfold centre; linarith
  have b : (best t s:ℚ)-centre t (s+2) ≤ 1/2 := by unfold centre; linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]

theorem maximum {t s : ℕ} (ht : 4 ≤ t) (ha : t ≤ 2*s) (b : ℕ) :
    curve t (s+2) b ≤ curve t (s+2) (best t s) := by
  have l : 2*s+4 ≤ 4*best t s+t := by unfold best;omega
  have h : 4*best t s+t ≤ 2*s+7 := by unfold best;omega
  have tl : 2*(s:ℚ)+4 ≤ 4*best t s+t := by exact_mod_cast l
  have th : 4*(best t s:ℚ)+t ≤ 2*s+7 := by exact_mod_cast h
  have tq : (4:ℚ) ≤ t := by exact_mod_cast ht
  have ip : 0 < 1/(t:ℚ) := by positivity
  have p := one_div_le_one_div_of_le (by norm_num) tq
  have a : -1/2 ≤ (best t s:ℚ)-centre t (s+2) := by unfold centre; linarith
  have d : (best t s:ℚ)-centre t (s+2) ≤ 1/2 := by unfold centre; linarith
  rw [← sub_nonneg,curve_eq]
  rcases lt_trichotomy b (best t s) with lt|eq|gt
  · have g : (b:ℚ)+1 ≤ best t s := by exact_mod_cast lt
    nlinarith [mul_nonneg (show 0 ≤ (best t s:ℚ)-b by linarith)
      (show 0 ≤ 2*centre t (s+2)-best t s-b by linarith)]
  · simp [eq]
  · have g : (best t s:ℚ)+1 ≤ b := by exact_mod_cast gt
    nlinarith [mul_nonneg (show 0 ≤ (b:ℚ)-best t s by linarith)
      (show 0 ≤ (b:ℚ)+best t s-2*centre t (s+2) by linarith)]

theorem total_max {t s : ℕ} (ht : 3 ≤ t) (hs : 1 ≤ s) :
    (t:ℚ)+t*curve t (s+2) (best t s) = target t s := by
  have h := factorization ht ((best_range ht hs).2.trans (Nat.le_succ s))
  have tq : (3:ℚ) ≤ t := by exact_mod_cast ht
  have tp : 0 < (t:ℚ) := by linarith
  unfold target curve
  field_simp at h ⊢
  linarith

end Screening.Split.Wide
