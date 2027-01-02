import Patterns.ScoreTwoDirTwo
import Patterns.ScoreTwoDirThree
import Patterns.ScoreTwoDirFour

/-!
# Length regions for directions II, III and IV

Here n has already been reduced by the orientation offset.
The lower cut comes from support of the upper neighbor.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo

variable {p n : ℕ} {z : ℝ}

theorem coverII (hp : 1 ≤ p) (hn : p < n) (hm : (if p = 1 then 4 else 5) ≤ n)
    (hz : 0 ≤ z) :
    0 < dirII n (n-p:ℕ) (n-2*p:ℕ) (n-3*p:ℕ) z := by
  by_cases hp1 : p = 1
  · subst p
    norm_num at hm
    convert II_three (x:=(n-4:ℕ)) (by positivity) hz using 2 <;> norm_cast <;> omega
  rw [if_neg hp1] at hm
  by_cases h₂ : n ≤ 2*p
  · by_cases h₁ : n = p+1
    · convert II_edge (x:=(p-2:ℕ)) (by positivity) z using 2 <;> norm_cast <;> omega
    convert II_short (x:=(n-p-2:ℕ)) (y:=(2*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  by_cases h₃ : n ≤ 3*p
  · convert II_body (x:=(n-2*p-1:ℕ)) (y:=(3*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  convert II_tail (x:=(n-3*p:ℕ)) (y:=(p-2:ℕ))
    (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega

theorem coverIII (hp : 1 ≤ p) (hn : p+2 ≤ n) (hm : (if p = 1 then 5 else 6) ≤ n)
    (hz : 0 ≤ z) :
    0 < dirIII n (n-p:ℕ) (n-2*p:ℕ) (n-3*p:ℕ) z := by
  by_cases hp1 : p = 1
  · subst p
    norm_num at hm
    convert III_three (x:=(n-5:ℕ)) (by positivity) hz using 2 <;> norm_cast <;> omega
  rw [if_neg hp1] at hm
  by_cases h₂ : n ≤ 2*p
  · convert III_short (x:=(n-p-2:ℕ)) (y:=(2*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  by_cases h₃ : n ≤ 3*p
  · by_cases hu : n = 2*p+1
    · convert III_unit (y:=(p-3:ℕ)) (by positivity) hz using 2 <;> norm_cast <;> omega
    convert III_body (x:=(n-2*p-2:ℕ)) (y:=(3*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  convert III_tail (x:=(n-3*p:ℕ)) (y:=(p-2:ℕ))
    (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega

theorem coverIV (hp : 1 ≤ p) (hn : p+2 ≤ n) (hm : (if p = 1 then 6 else 7) ≤ n)
    (hz : 0 ≤ z) :
    0 < dirIV n (n-p:ℕ) (n-2*p:ℕ) (n-3*p:ℕ) z := by
  by_cases hp1 : p = 1
  · subst p
    norm_num at hm
    convert IV_three (x:=(n-6:ℕ)) (by positivity) hz using 2 <;> norm_cast <;> omega
  rw [if_neg hp1] at hm
  by_cases h₂ : n ≤ 2*p
  · by_cases h₁ : n = p+2
    · convert IV_edge (y:=(p-5:ℕ)) (by positivity) z using 2 <;> norm_cast <;> omega
    convert IV_short (x:=(n-p-3:ℕ)) (y:=(2*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  by_cases h₃ : n ≤ 3*p
  · by_cases hu : n = 2*p+1
    · convert IV_unit (y:=(p-3:ℕ)) (by positivity) hz using 2 <;> norm_cast <;> omega
    convert IV_body (x:=(n-2*p-2:ℕ)) (y:=(3*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  convert IV_tail (x:=(n-3*p:ℕ)) (y:=(p-2:ℕ))
    (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega

end Patterns.Weighted.ScoreTwo
