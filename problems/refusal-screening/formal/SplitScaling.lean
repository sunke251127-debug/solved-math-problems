import SplitTariffs

/-! Clearing the positive denominators of the gap. -/
namespace Screening.Split.Packet

open Wide Direct

def unitCost (t r g z j q a u v h : ℚ) :=
  g/(24*t*a) - j/(24*t*q)*u - (2-z/(24*t*r))*gain u v h

def partCost (t d e x a u v h : ℚ) (k : Row) :=
  let z := tax rat k x (t-1) d t
  unitCost t (den rat k x) (loss rat x d t e z) z (fee rat k z (t-1)) (t-1) a u v h

def comp (t d e x y u v h : ℚ) (k j : Row) :=
  h+d+2-x-y + (t-1)*(t-1-h)*v/(t*h) +
  partCost t d e x h u v h k + partCost t d e y (t-1) v u h j

theorem Side.value {m : Bool} {v h : ℚ} (s : Side m (h-v)) (hp : 0 < h)
    (L u q r : ℚ) :
    (if m then L*u*q*r*(h-v) else rat 0) = L*q*r*h*gain u v h := by
  unfold gain
  cases m
  · rw [max_eq_left (sub_nonpos.mpr ((one_le_div hp).mpr
      (show h ≤ v from sub_nonpos.mp s)))]
    simp [rat]
  · rw [max_eq_right (sub_nonneg.mpr ((div_le_one hp).mpr
      (show v ≤ h from sub_nonneg.mp s)))]
    simp only [ite_true]
    field_simp

set_option maxHeartbeats 800000 in
theorem scaling {t q h r s : ℚ}
    (tp : 0 < t) (qp : 0 < q) (hp : 0 < h) (rp : 0 < r) (sp : 0 < s)
    (A J K u v g l Z W : ℚ) :
    ((h*(24*t*q*A-J*u-K*v)+g*q+l*h+24*q*q*(q-h)*v)*r*s
      -(48*t*r-Z)*q*s*h*gain u v h-(48*t*s-W)*q*r*h*gain v u h) =
    24*t*q*h*r*s*(A + q*(q-h)*v/(t*h) +
      unitCost t r g Z J q h u v h + unitCost t s l W K q q v u h) := by
  unfold unitCost
  field_simp
  ring

theorem gap_to_comp {r : Data ℚ} {b : Band} {t : ℚ} {k j : Row} {m n : Bool}
    (ht : 4 ≤ t) (hp : 0 < r.h) (qe : r.h+r.n=t-1)
    (rp : 0 < den rat k r.x) (sp : 0 < den rat j r.y)
    (mp : Side m (r.h-r.v)) (np : Side n (r.h-r.u))
    (pos : 0 < gap rat b k j m n r) :
    0 < comp t r.d (eta rat b r.d t) r.x r.y r.u r.v r.h k j := by
  have tp : 0 < t := by linarith
  have qp : 0 < t-1 := by linarith
  simp only [gap,qe,show t-1+rat 1=t by simp [rat],mp.value hp,np.value hp] at pos
  rw [show rat 24 = 24 from rfl,show rat 48 = 48 from rfl,show rat 2 = 2 from rfl,
      show r.n=t-1-r.h by linarith] at pos
  rw [scaling tp qp hp rp sp] at pos
  exact pos_of_mul_pos_right pos (by positivity)

end Screening.Split.Packet
