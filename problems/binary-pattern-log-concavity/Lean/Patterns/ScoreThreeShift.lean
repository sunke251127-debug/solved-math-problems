import Patterns.ScoreThreeTrack

/-!
# Consecutive lengths in direction IV

Compare the quintics after dividing by the negative of the leading
coefficient. At activity at least one the difference has strictly
positive coefficients after the shift. Both columns start at their
first eligible length.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track
open First ScoreTwo
open Patterns.Weighted.ScoreThree

variable {x z : ℝ} {d : Track}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def stepCompare (d : Track) (x z : ℝ) :=
  d.poly (x+1) z * d.lead x - d.poly x z * d.lead (x+1)

theorem shorter (hx : 0 ≤ x) (hz : 0 ≤ z) : 0 < desc.stepCompare (1+x) (1+z) := by
  simp only [stepCompare,poly,lead,dirIV,difference,pairUp,tripUp,quartUp,b9,b8,b7,b6,b3,b5]
  ring_nf
  positivity

theorem longer_pos (hx : 0 ≤ x) (hz : 0 ≤ z) : 0 < longer.stepCompare (9+x) z := by
  simp only [stepCompare,poly,lead,dirIV,difference,pairUp,tripUp,quartUp,b9,b8,b7,b6,b3,b5]
  ring_nf
  positivity

theorem step_pos {u : ℕ} (hd : d.base = true) (hu : d.allowed (d.origin+u))
    (hz : 1 ≤ z) : 0 < d.stepCompare u z := by
  cases d with
  | asc => contradiction
  | desc =>
    simp only [allowed,origin] at hu
    have h : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
    have hn := shorter (sub_nonneg.mpr h) (sub_nonneg.mpr hz)
    simpa only [show (1:ℝ)+(u-1) = (u:ℝ) by ring,show 1+(z-1)=z by ring] using hn
  | longer =>
    simp only [allowed,origin] at hu
    have h : (9:ℝ) ≤ u := by exact_mod_cast (show 9 ≤ u by omega)
    have hn := longer_pos (sub_nonneg.mpr h) (zero_le_one.trans hz)
    simpa only [show (9:ℝ)+(u-9) = (u:ℝ) by ring] using hn

theorem next_allowed {u : ℕ} (hd : d.base = true) (hu : d.allowed (d.origin+u)) :
    d.allowed (d.origin+(u+1)) := by
  cases d <;> simp only [base,allowed,origin] at hd hu ⊢ <;> first | contradiction | omega

theorem next_neg {u : ℕ} (hd : d.base = true) (hu : d.allowed (d.origin+u))
    (hz : 1 ≤ z) (hs : d.poly u z ≤ 0) : d.poly (↑(u+1:ℕ)) z < 0 := by
  have h₁ := (d.lead_iff u).mpr hu
  have h₂ := (d.lead_iff (u+1)).mpr (next_allowed hd hu)
  have ht := step_pos hd hu hz
  rw [stepCompare,sub_pos] at ht
  push_cast at h₂ ⊢
  exact neg_of_mul_pos_left ((mul_nonneg_of_nonpos_of_nonpos hs h₂.le).trans_lt ht) h₁.le

end Patterns.Weighted.ScoreThree.Track
