import Patterns.FixedRateStrip

/-!
# The half bound and its two refinements

At least three unused steps give an additional inverse-height
factor. If the left remainder vanishes we gain another factor
even when the central slack is exactly two.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis Recovery

variable {c : Center} {T b m v J a w : ℕ}

theorem compare_speed (h : Space.Strip c m v) (hb : b=c.p-4+v)
    (hv : ways (height c m-4) v*J ≤ height c m-3)
    (ha : a*(FixedRate.cost (height c m)*b*(b-1)) < w*Recovery.mass (height c m) b) :
    8*((c.k:ℝ)+2)*Space.speed c (m+1) m m*J*a < w := by
  let T := height c m
  let M := Space.center c m v
  let L := Space.left c m v
  let U := Space.right c m v
  have hm : 0 < (M:ℝ) := h.center.2 ▸ h.center.1.pos
  have hm' : 0 < M := by exact_mod_cast hm
  have he : 8*(c.k+1)*(c.k+2)*L*U*J*a < w*M^2 := by
    apply cancel_right (d:=Recovery.mass T b)
    calc
      _ = (8*(c.k+1)*(c.k+2)*L*U*J*Recovery.mass T b)*a := by ring
      _ ≤ FixedRate.cost T*b*(b-1)*M^2*a :=
        Nat.mul_le_mul_right _ (literal_short h hb hv)
      _ = a*(FixedRate.cost T*b*(b-1))*M^2 := by ring
      _ < w*Recovery.mass T b*M^2 := Nat.mul_lt_mul_of_pos_right ha (by positivity)
      _ = _ := by ring
  have he' : 8*((c.k:ℝ)+1)*(c.k+2)*L*U*J*a < (w:ℝ)*M^2 := by exact_mod_cast he
  rw [Space.speed,h.left.2,h.center.2,h.right.2]
  change 8*((c.k:ℝ)+2)*(((c.k:ℝ)+1)*L*U/(M:ℝ)^2)*J*a < w
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [he']

theorem left_step (ht : 5 ≤ T) (hv : v ≤ 1) :
    ways (T-4) v*1 ≤ T-3 := by
  rcases (by omega : v=0 ∨ v=1) with rfl|rfl
  · rw [ways,Nat.add_zero,Nat.choose_self,mul_one]
    omega
  rw [ways,Nat.choose_succ_self_right,mul_one]
  omega

theorem half (h : Space.Strip c m v) :
    ((c.k:ℝ)+2)*Space.speed c (m+1) m m < 1/2 := by
  have ht := height_min h
  have he := compare_speed (a:=1) (w:=4) h rfl (left_step ht h.side)
    (by rw [one_mul]; exact mass_bound ht h.room)
  push_cast at he
  linarith only [he]

theorem thick (h : Space.Strip c m v) (hb : 3 ≤ c.p-4+v) :
    ((c.k:ℝ)+2)*Space.speed c (m+1) m m < 9/(2*((height c m:ℝ)+3)) := by
  have ht := height_min h
  have he := compare_speed (a:=height c m+3) (w:=36) h rfl (left_step ht h.side)
    (by rw [← Nat.mul_assoc,← Nat.mul_assoc]; exact mass_decay ht hb)
  push_cast at he
  rw [lt_div_iff₀ (by positivity)]
  linarith only [he]

theorem thin (h : Space.Strip c m 0) :
    ((c.k:ℝ)+2)*Space.speed c (m+1) m m < 1/(2*((height c m:ℝ)-3)) := by
  have ht := height_min h
  have he := compare_speed (a:=1) (w:=4) (J:=height c m-3) h rfl
    (by rw [ways,Nat.add_zero,Nat.choose_self,one_mul])
    (by rw [one_mul]; exact mass_bound ht h.room)
  rw [Nat.cast_sub (show 3 ≤ height c m by omega)] at he
  push_cast at he
  have hx : 5 ≤ (height c m:ℝ) := by exact_mod_cast ht
  rw [lt_div_iff₀ (by linarith)]
  linarith only [he]

end Patterns.Weighted.FixedRate
