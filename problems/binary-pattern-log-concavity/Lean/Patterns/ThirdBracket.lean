import Patterns.ThirdInterlaceForms

/-!
# The two sign certificates around a failure threshold

In both columns the activity exceeds four. The first comparison
cancels the fifth powers. In the second one subtract (x+1)^12
times the failure polynomial as well. This vanishes at the point
of interest and makes the coefficients positive after the shift.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Interlace
open Track Adjacent CoefficientBox

variable {d : Track} {z : ℝ}

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

theorem certificates (hd : d.base = true) :
    B.check (first d B.X (4+B.Z)) = true ∧ B.check (last d B.X (4+B.Z)) = true := by
  cases d with
  | asc => contradiction
  | desc | longer => constructor <;> decide +kernel

theorem bracket (hd : d.base = true) (i : ℕ) (hz : 4 ≤ z)
    (he : d.poly ↑(d.offset+i) z = 0) :
    0 < d.delta ↑(d.start+d.position i) z ∧ d.delta ↑(d.start+(d.position i+1)) z < 0 := by
  have hf := (d.lead_iff (d.offset+i)).mpr (all_allowed hd i)
  have hn : (0:ℝ) ≤ i := by positivity
  have ht := sub_nonneg.mpr hz
  have hu : B.value i 0 (z-4) (4+B.Z) = z := by
    rw [B.value_add,B.value_num,B.value_Z]
    norm_num
  have hx : B.value i 0 (z-4) (test d B.X (4+B.Z)) = 0 := by
    rw [test_eval hd,B.value_X,hu,← Nat.cast_add,he,mul_zero]
  have hl : B.value i 0 (z-4) (highest d B.X) < 0 := by
    rw [highest_eval hd,B.value_X,← Nat.cast_add]
    exact mul_neg_of_pos_of_neg (by norm_num) hf
  obtain ⟨ha,hb⟩ := certificates hd
  constructor
  · have h := B.sound _ _ _ _ ha hn (le_refl 0) ht
    rw [first,B.value_sub,B.value_mul,B.value_mul,hx,zero_mul,sub_pos,
      diff_eval hd,index_eval,hu] at h
    exact pos_of_mul_pos_right (pos_of_mul_neg_left h hl.le) (by positivity)
  have h := B.sound _ _ _ _ hb hn (le_refl 0) ht
  rw [last,B.value_sub,B.value_mul,B.value_mul,hx,zero_mul,sub_zero,diff_eval hd,
      B.value_add,index_eval,B.value_num,Nat.cast_one,hu] at h
  rw [← Nat.add_assoc,Nat.cast_add _ 1,Nat.cast_one]
  exact neg_of_mul_neg_right (neg_of_mul_pos_left h hl.le) (by positivity)

end Patterns.Weighted.ScoreThree.Interlace
