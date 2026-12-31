import RectRec

namespace Screening.Rect
open scoped Classical
variable {P : Zone} {i h t j y n c m : ℕ}

theorem branch (P : Zone) (i h : ℕ) :
    heavy P (i+2) (h+1) = (if P (i+2) (h+1) then 0 else 1) +
       heavy P (i+1) (h+1) + heavy P (i+2) h := by rw [heavy]

theorem rankChoice (low : Lower P)
    (cnt : c = y + n + m)
    (hz : t+1 ≤ h+1) (lim : t ≤ cap P (i+2) (h+1))
    (budget : j + c ≤ width P (i+2) (t+1) + heavy P (i+2) (h+1)) :
    t+1+y ≤ cap P (i+2) h + heavy P (i+2) h ∨
    j+n ≤ width P (i+1) (t+1) + heavy P (i+1) (h+1) ∨
    (m=0 ∧ t+y ≤ cap P (i+2) h + heavy P (i+2) h ∧
      j+n ≤ width P (i+1) (t+1) + heavy P (i+1) (h+1) + 1) := by
  have top := cap_le P (i+2) h
  have w : width P (i+2) (t+1) = if P (i+2) (t+1) then i+2 else width P (i+1) (t+1) :=
    width_step _ _ _
  rw [w,branch] at budget
  by_cases f : P (i+2) (t+1)
  · rw [if_pos f] at budget
    have z : width P (i+1) (t+1) = i+1 := Nat.findGreatest_eq (low.prev (i+1) _ f)
    by_cases x : P (i+2) (h+1)
    · have eq : cap P (i+2) h = h := Nat.findGreatest_eq (low.down _ _ x)
      rw [if_pos x] at budget; omega
    · have e : t+1 ≤ h := by
        by_contra g; have : t=h := by omega
        subst t; contradiction
      have b : t+1 ≤ cap P (i+2) h := Nat.le_findGreatest e f
      rw [if_neg x] at budget; omega
  · rw [if_neg f] at budget
    have x : ¬P (i+2) (h+1) := fun w =>
      f ((cap_iff low hz).mp (by rw [cap_step,if_pos w]; omega))
    rw [if_neg x] at budget
    rw [cap_step,if_neg x] at lim
    omega

theorem positiveChoice (low : Lower P)
    (cnt : c = y + n + m) (yl : heavy P (i+2) h ≤ y)
    (nl : heavy P (i+1) (h+1) ≤ n)
    (nn : heavy P (i+2) (h+1) ≤ c)
    (budget : t+1+c ≤ cap P (i+2) (h+1) + heavy P (i+2) (h+1)) :
    t+1+y ≤ cap P (i+2) h + heavy P (i+2) h ∨
    (m=0 ∧ t+y ≤ cap P (i+2) h + heavy P (i+2) h ∧
      t+1+n ≤ cap P (i+1) (h+1) + heavy P (i+1) (h+1)) := by
  have rank : cap P (i+2) (h+1) ≤ cap P (i+1) (h+1) := cap_mono low (i+1) (h+1)
  rw [branch] at nn budget
  rw [cap_step] at rank budget
  by_cases x : P (i+2) (h+1) <;> simp only [x,if_true,if_false] at rank budget nn
  · have e : cap P (i+2) h = h := Nat.findGreatest_eq (low.down _ _ x)
    omega
  · omega

end Screening.Rect
