import Patterns.ScoreTwoCompare
import Patterns.ScoreTwoCover
import Patterns.ScoreTwoCoverI

/-!
# Every supported finite observation of score two is strictly above the reference

The reference can come from any smaller allowed cutoffs. Combining
this with score one eliminates both scores from the search for
finite contacts as well as from the search for strict failures.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo
open Axis FiniteAxis

variable {Z : ℝ} (w : Family Z) {P K : ℕ} {z : ℝ} {c : Center}

theorem comparison_pos (n : ℕ) (hn : w.a+w.b+2 ≤ n) (hm : least w.base (w.a+w.b) ≤ n) :
    0 < comparison w n := by
  unfold least at hm
  cases hb : w.base <;> cases hu : w.start
  · rw [formula_III w n (by omega) hb hu]
    simp only [hb,Bool.false_eq_true,if_false,add_zero] at hm
    exact coverIII w.hp hn hm w.hz
  · rw [formula_II w n (by omega) hb hu]
    simp only [hb,Bool.false_eq_true,if_false,add_zero] at hm
    exact coverII w.hp (by omega) (by split_ifs at * <;> omega) w.hz
  · rw [formula_I w n (by omega) hb hu]
    simp only [hb,if_true] at hm
    exact coverI w.hp (by omega) (by omega) w.hz
  rw [formula_IV w n (by omega) hb hu]
  simp only [hb,if_true] at hm
  exact coverIV w.hp hn (by split_ifs at * <;> omega) w.hz

theorem strict (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (he : c.k = 2) : reference P K z < c.gap z := by
  by_contra! hh
  have hn := Joint.visible c hp hk hc hi hh
  have ht := upper_row hz hh
  rw [he] at hi ht
  have h := comparison_pos (c.atWeight z hz) c.n hn (length_le hz ht)
  have hg := below_gap (c.atWeight z hz) hp hk hc.1 (hc.2.trans he.le) c.n hi h
  have h₁ : (c.atWeight z hz).gap false c.n 2 = c.gap z := by
    unfold Center.gap
    rw [he]
    rfl
  rw [h₁] at hg
  exact hh.not_gt hg

theorem score_ge_three (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (h : c.gap z ≤ reference P K z) : 3 ≤ c.k := by
  by_contra! hl
  have := SingleScore.score_ge_two hp hk hz hc hi h
  exact h.not_gt (strict hp hk hz hc hi (by omega))

end Patterns.Weighted.ScoreTwo
