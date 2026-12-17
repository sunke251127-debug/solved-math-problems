import Patterns

/-! Critical length, explicit dip and logarithmic derivatives. -/

open Patterns.Density

example (z x : ℝ) (hz : 0 < z) (hx : 0 < x) (h : x < 1) :
    1 < curvature 13 z x :=
  (curvature_iff (by decide : 0 < 13)).mpr (by decide) z x hz hx h

example :
    ¬ (∀ z x : ℝ, 0 < z → 0 < x → x < 1 → 1 < curvature 14 z x) := by
  rw [curvature_iff (by decide : 0 < 14)]
  decide

example :
    ∃ z : ℝ, 0 < z ∧ share 14 (1/101) z = 5/6 ∧ curvature 14 z (1/101) < 1 := by
  have hp : 0 < 14 := by decide
  have hx : (0:ℝ) < 1/101 := by norm_num
  have h : (1:ℝ)/101 < 1 := by norm_num
  have hz := witness_pos hp hx h
  refine ⟨_, hz, witness_share hp hx h, ?_⟩
  rw [curvature_eq hp hx h hz]
  exact long_profile le_rfl hx le_rfl

example (p : ℕ) (hp : 0 < p) (x z : ℝ) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    0 < euler (euler (pressure p z)) x := by
  rw [spread_eq hp hx h hz]
  exact spread_pos hp hx h (share_bounds hp hx h hz).1 (share_bounds hp hx h hz).2

private def lastShort : Patterns.Weighted.Family 8 :=
  ⟨true,false,1,12,by decide,8,by norm_num,le_rfl⟩
private def firstLong : Patterns.Weighted.Family 8 :=
  ⟨true,false,1,13,by decide,8,by norm_num,le_rfl⟩

example : 1 < wordProfile lastShort (1/2) :=
  short_words lastShort (by decide) (by norm_num) (by norm_num) (by change (0:ℝ) < 8; norm_num)

example : ∃ (z : ℝ) (hz : 0 < z), wordProfile (reweight firstLong z hz) (1/101) < 1 :=
  long_words firstLong (by decide) (by norm_num) le_rfl
