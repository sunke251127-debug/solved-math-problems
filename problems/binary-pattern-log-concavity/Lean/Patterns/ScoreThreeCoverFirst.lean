import Patterns.ScoreThreeNearI
import Patterns.ScoreThreeFarI
import Patterns.ScoreThreeNearII
import Patterns.ScoreThreeFarII

/-!
# The length bands cover directions I and II

Here n is the word length after the offset. The lower bounds
come from visibility of the pattern and support of score four.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree

variable {p n : ℕ} {z : ℝ}

theorem regularI (hp : 2 ≤ p) (hn : p < n) (hm : 8 ≤ n) (hz : 0 ≤ z) :
    0 < dirI p n (n-p:ℕ) (n-2*p:ℕ) (n-3*p:ℕ) (n-4*p:ℕ) (n-5*p:ℕ) z := by
  by_cases h2 : n ≤ 2*p
  · by_cases ha11 : n = p+1
    · convert I_band1_1 (y:=(p-7:ℕ))
        (by positivity) hz using 2 <;> norm_cast <;> omega
    by_cases ha12 : n = p+2
    · convert I_band1_2 (y:=(p-6:ℕ))
        (by positivity) hz using 2 <;> norm_cast <;> omega
    by_cases ha13 : n = p+3
    · convert I_band1_3 (y:=(p-5:ℕ))
        (by positivity) hz using 2 <;> norm_cast <;> omega
    convert I_band1 (x:=(n-p-4:ℕ)) (y:=(2*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  by_cases h3 : n ≤ 3*p
  · by_cases ha21 : n = 2*p+1
    · convert I_band2_1 (y:=(p-4:ℕ))
        (by positivity) hz using 2 <;> norm_cast <;> omega
    convert I_band2 (x:=(n-2*p-2:ℕ)) (y:=(3*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  by_cases h4 : n ≤ 4*p
  · by_cases ha31 : n = 3*p+1
    · convert I_band3_1 (y:=(p-3:ℕ))
        (by positivity) hz using 2 <;> norm_cast <;> omega
    convert I_band3 (x:=(n-3*p-2:ℕ)) (y:=(4*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  by_cases h5 : n ≤ 5*p
  · by_cases ha41 : n = 4*p+1
    · convert I_band4_1 (y:=(p-2:ℕ))
        (by positivity) hz using 2 <;> norm_cast <;> omega
    convert I_band4 (x:=(n-4*p-2:ℕ)) (y:=(5*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  convert I_tail (x:=(n-5*p:ℕ)) (y:=(p-2:ℕ))
    (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega

theorem regularII (hp : 2 ≤ p) (hn : p < n) (hm : 7 ≤ n) (hz : 0 ≤ z) :
    0 < dirII p n (n-p:ℕ) (n-2*p:ℕ) (n-3*p:ℕ) (n-4*p:ℕ) z := by
  by_cases h2 : n ≤ 2*p
  · by_cases ha11 : n = p+1
    · convert II_band1_1 (y:=(p-6:ℕ))
        (by positivity) hz using 2 <;> norm_cast <;> omega
    by_cases ha12 : n = p+2
    · convert II_band1_2 (y:=(p-5:ℕ))
        (by positivity) hz using 2 <;> norm_cast <;> omega
    convert II_band1 (x:=(n-p-3:ℕ)) (y:=(2*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  by_cases h3 : n ≤ 3*p
  · by_cases ha21 : n = 2*p+1
    · convert II_band2_1 (y:=(p-3:ℕ))
        (by positivity) hz using 2 <;> norm_cast <;> omega
    convert II_band2 (x:=(n-2*p-2:ℕ)) (y:=(3*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  by_cases h4 : n ≤ 4*p
  · by_cases ha31 : n = 3*p+1
    · convert II_band3_1 (y:=(p-2:ℕ))
        (by positivity) hz using 2 <;> norm_cast <;> omega
    convert II_band3 (x:=(n-3*p-2:ℕ)) (y:=(4*p-n:ℕ))
      (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega
  convert II_tail (x:=(n-4*p:ℕ)) (y:=(p-2:ℕ))
    (by positivity) (by positivity) hz using 2 <;> norm_cast <;> omega

end Patterns.Weighted.ScoreThree
