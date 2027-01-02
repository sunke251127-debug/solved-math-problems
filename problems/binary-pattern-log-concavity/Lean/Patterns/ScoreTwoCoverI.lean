import Patterns.ScoreTwoEarly
import Patterns.ScoreTwoLater

/-!
# Length regions for direction I

Here n has already been reduced by the orientation offset.
The lower cut comes from support of the upper neighbor.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo

variable {p n : ℕ} {z : ℝ}

theorem coverI (hp : 1 ≤ p) (hn : p < n) (hm : (if p = 1 then 5 else 6) ≤ n)
    (hz : 0 ≤ z) :
    0 < dirI p n (n-p:ℕ) (n-2*p:ℕ) (n-3*p:ℕ) (n-4*p:ℕ) z := by
  by_cases hp1 : p = 1
  · subst p
    norm_num at hm
    convert I_three (x:=(n-5:ℕ)) (by positivity) hz using 2 <;> norm_cast <;> omega
  rw [if_neg hp1] at hm
  by_cases h₂ : n < 2*p
  · by_cases h₁ : n = p+1
    · convert I_edge (y:=(p-5:ℕ)) (by positivity) hz using 2 <;> norm_cast <;> omega
    by_cases ha : 2*p-n-1 ≤ n-p-2
    · convert I_near (x:=(n-p-2-(2*p-n-1):ℕ)) (y:=(2*p-n-1:ℕ))
        (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
    convert I_deep (x:=(n-p-2:ℕ)) (y:=(2*p-n-1-(n-p-2):ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  by_cases h₃ : n ≤ 3*p
  · by_cases he : n = 2*p
    · convert I_seam (y:=(p-3:ℕ)) (by positivity) hz using 2 <;> norm_cast <;> omega
    by_cases hu : n = 2*p+1
    · convert I_unit (y:=(p-3:ℕ)) (by positivity) hz using 2 <;> norm_cast <;> omega
    convert I_body (x:=(n-2*p-2:ℕ)) (y:=(3*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  by_cases h₄ : n ≤ 4*p
  · convert I_late (x:=(n-3*p-1:ℕ)) (y:=(4*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  convert I_tail (x:=(n-4*p:ℕ)) (y:=(p-2:ℕ))
    (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega

end Patterns.Weighted.ScoreTwo
