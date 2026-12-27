import Patterns.RatioLeading

/-!
# The slope for a three-bit extra pattern

Write d for the slack above the first length at which the right
neighbor has its full degree. Thus x=d+2 in the binomial formula.
For fixed d the slope in orientation IV decreases with the odd
row index. In the other orientations the actual score is at most
that index and the degree shift is zero.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit

def slope (r d : ℕ) : ℝ :=
  4*((d:ℝ)+1)*((d:ℝ)+r+3)/(((d:ℝ)+2)*(d+3)*((r:ℝ)+2))

def plain (k m d : ℕ) : ℝ :=
  (k:ℝ)*(d+1)*((d:ℝ)+k+2)/(((m:ℝ)+1)^2*(d+2)*(d+3))

theorem positive (r d : ℕ) : 0 < slope r d := by unfold slope; positivity

theorem lower_index {i r : ℕ} (hi : i < r) (d : ℕ) : slope r d < slope i d := by
  have h : (0:ℝ) < (r:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
  unfold slope
  rw [div_lt_div_iff₀ (by positivity) (by positivity),← sub_pos]
  convert mul_pos (show 0 < (4:ℝ)*(d+1)^2*(d+2)*(d+3) by positivity) h using 1
  ring

theorem plain_lt {k m : ℕ} (hk : k ≤ 2*m+1) (d : ℕ) :
    plain k m d < slope (2*m+1) d := by
  apply lt_of_le_of_lt (b:=plain (2*m+1) m d)
  · unfold plain
    gcongr
  unfold plain slope
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity),← sub_pos]
  ring_nf
  positivity

theorem one (s d : ℕ) : Ratio.A 1 (s+1) (d+1+1) =
    4*((d:ℝ)+1)*((d:ℝ)+s+2)/(((d:ℝ)+2)*(d+3)*((s:ℝ)+1)) := by
  unfold Ratio.A
  dsimp only
  rw [show d+1+1-1=d+1 by omega,show d+1+1+(s+1)-1=d+s+2 by omega,
    Nat.choose_one_right,Nat.choose_one_right]
  push_cast
  rw [show (d:ℝ)+s+2-(d+1) = s+1 by ring]
  field_simp <;> ring

theorem with_shift {k m : ℕ} (h : k = 2*m+1) (d : ℕ) :
    ((k:ℝ)+1)*((k+1:ℕ):ℝ)/(4*((m:ℝ)+1)^2)*Ratio.A 1 (k+1+1) (d+1+1) =
      slope k d := by
  subst k
  rw [one,slope]
  push_cast
  field_simp <;> ring

theorem without_shift {k m : ℕ} (h : k ≤ 2*m+1) (d : ℕ) :
    ((k:ℝ)+1)*k/(4*((m:ℝ)+1)^2)*Ratio.A 1 (k+1) (d+1+1) < slope (2*m+1) d := by
  apply lt_of_eq_of_lt _ (plain_lt h d)
  rw [one,plain]
  field_simp <;> ring

end Patterns.Weighted.ThreeBit
