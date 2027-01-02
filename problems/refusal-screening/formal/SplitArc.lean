import SplitOpt

/-! Keeping the product of the two directed exterior differences. -/
namespace Screening.Split.Wide
variable {t h u v r R I B D L p A X Y : ℚ}

def gain (u v r : ℚ) := u * max 0 (1-v/r)
def envelope (t D : ℚ) :=
  (t-1)*(1/2+1/t)^2 + D/2 + D^2/(4*(t-1))

theorem first_term (ht : 4 ≤ t)
    (first : gain u v r + gain v u R ≤ u-u*v/(t-1)) :
    (u+v)/t + gain u v r + gain v u R ≤ envelope t (u-v) := by
  have pos : 0 < t-1 := by linarith
  have pt : 0 < t := by linarith
  have e : envelope t (u-v)-((u+v)/t+u-u*v/(t-1)) =
      (2*(t-1)*(1/2+1/t)-(u+v))^2/(4*(t-1)) := by
    unfold envelope
    field_simp
    ring
  have z : 0 ≤ (2*(t-1)*(1/2+1/t)-(u+v))^2/(4*(t-1)) := by positivity
  linarith only [z,e,first]

theorem compare_line (ht : 4 ≤ t) (D : ℚ) :
    (1+1/t)*D ≤ envelope t D :=
  by
    have ph : 0 < t-1 := by linarith
    have pt : 0 < t := by linarith
    have e : envelope t D-(1+1/t)*D =
        (2*(t-1)*(1/2+1/t)-D)^2/(4*(t-1)) := by
      unfold envelope
      field_simp
      ring
    rw [← sub_nonneg,e]
    positivity

theorem compare_arc (ht : 4 ≤ t) (D : ℚ) :
    ((1+1/t)^2/4)*t+(1+1/t)*D/2 ≤ envelope t D := by
  have ph : 0 < t-1 := by linarith
  have pt : 0 < t := by linarith
  have p3 : 0 < t-3 := by linarith
  have e : envelope t D-(((1+1/t)^2/4)*t+(1+1/t)*D/2) =
      (D-(t-1)/t)^2/(4*(t-1))+(t-3)*(t+1)/(4*t^2) := by
    unfold envelope
    field_simp
    ring
  rw [← sub_nonneg,e]
  positivity

theorem cap (d : 0 ≤ D) (v0 : 0 ≤ v) (l : 0 < L) :
    p*D+2*p*v-4*v*(v+D)/L ≤ max (p*D) ((p^2/4)*L+p*D/2) := by
  by_cases b : p*L ≤ 2*D
  · apply le_max_of_le_left
    rw [sub_le_iff_le_add,← sub_le_iff_le_add', le_div_iff₀ l]
    nlinarith [mul_le_mul_of_nonneg_right b v0]
  · apply le_max_of_le_right
    have e : p*D+2*p*v-4*v*(v+D)/L =
        p*D+(p*L-2*D)^2/(4*L)-(4*v-p*L+2*D)^2/(4*L) := by
      field_simp
      ring
    have q : (p*L-2*D)^2/(4*L) ≤ p*(p*L-2*D)/4 := by
      rw [div_le_iff₀ (by positivity : 0 < 4*L)]
      nlinarith [mul_nonneg d (show 0 ≤ p*L-2*D by linarith)]
    have z : 0 ≤ (4*v-p*L+2*D)^2/(4*L) := by positivity
    linarith

end Screening.Split.Wide
