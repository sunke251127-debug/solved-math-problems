import Patterns.ScoreThreeEnclosures
import Patterns.ScoreThreeReduced

/-!
# Exact first failures by two evaluations

Even near the limiting threshold the proof needs no scan through
shorter words. All four bounds below are for center scores through
three. Larger scores are not tested here.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis Track First ScoreTwo

variable {d : Track} {K : ℕ} {z : ℝ}

theorem located (hd : d.base = true) (hk : K = 2 ∨ K = 3) (hz : 0 ≤ z) (i : ℕ)
    (hl : 0 ≤ d.poly ↑(d.offset+i) z) (hr : d.poly ↑(d.offset+(i+1)) z < 0) (n : ℕ) :
    failureAt d.param K n z ↔ (d.word (i+1)).n ≤ n := by
  have h₁ : 1 ≤ K := by omega
  constructor
  · intro h
    by_contra hn
    have hn' : n ≤ (d.word i).n := by simp only [word,center] at hn ⊢; omega
    exact hl.not_gt ((polynomial_test hd hk hz).mp (length_tail d.param_pos h₁ hz hn' h))
  exact fun hn => length_tail d.param_pos h₁ hz hn ((polynomial_test hd hk hz).mpr hr)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

theorem at_five (hk : K = 2 ∨ K = 3) (n : ℕ) :
    failureAt 1 K n (5) ↔ 27 ≤ n := by
  apply located (d := desc) rfl hk (by norm_num : (0:ℝ) ≤ 5) 18
  all_goals norm_num [Track.offset,poly,ScoreThree.dirIV,difference,pairUp,tripUp,quartUp,
    b9,b8,b7,b6,b5,b3]

theorem at_fifty (hk : K = 2 ∨ K = 3) (n : ℕ) :
    failureAt 2 K n (50) ↔ 157 ≤ n := by
  apply located (d := longer) rfl hk (by norm_num : (0:ℝ) ≤ 50) 138
  all_goals norm_num [Track.offset,poly,ScoreThree.dirIV,difference,pairUp,tripUp,quartUp,
    b9,b8,b7,b6,b5,b3]

theorem just_above_one (hk : K = 2 ∨ K = 3) (n : ℕ) :
    failureAt 1 K n (4413436023838113249/10^18) ↔ 19766416387819171188 ≤ n := by
  apply located (d := desc) rfl hk (by norm_num : (0:ℝ) ≤ 4413436023838113249/10^18) 19766416387819171179
  all_goals norm_num [Track.offset,poly,ScoreThree.dirIV,difference,pairUp,tripUp,quartUp,
    b9,b8,b7,b6,b5,b3]

theorem just_above_two (hk : K = 2 ∨ K = 3) (n : ℕ) :
    failureAt 2 K n (45695533723655195862/10^18) ↔ 9788372796582397401210 ≤ n := by
  apply located (d := longer) rfl hk (by norm_num : (0:ℝ) ≤ 45695533723655195862/10^18) 9788372796582397401191
  all_goals norm_num [Track.offset,poly,ScoreThree.dirIV,difference,pairUp,tripUp,quartUp,
    b9,b8,b7,b6,b5,b3]

end Patterns.Weighted.ScoreThree
