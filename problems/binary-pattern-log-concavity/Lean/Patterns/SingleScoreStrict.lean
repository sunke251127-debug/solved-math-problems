import Patterns.SingleScoreCover
import Patterns.SingleScoreRows
import Patterns.FiniteAxisOrder

/-!
# No finite failure or contact at score one

Use direction IV at the actual pattern parameter as a common reference,
even in the orientation where comparison with the observation's own
column would require a separate weight restriction.
-/

noncomputable section
namespace Patterns.Weighted.SingleScore
open Axis FiniteAxis Low

variable {Z : ℝ} (w : Family Z) {P K : ℕ} {z : ℝ} {c : Center}

theorem determinant_pos (n : ℕ) (hn : w.a+w.b+2 ≤ n) :
    0 < determinant w n := by
  cases hb : w.base with
  | false =>
    rw [asc_eq w n (by omega) hb]
    have he : w.offset ≤ 1 := by unfold Family.offset; split <;> omega
    exact asc w.hp (by omega) w.hz (by simp only [Family.model]; split <;> simp)
  | true =>
    cases hu : w.start
    · rw [opp_eq w n (by omega) hb hu]
      exact opp w.hp (by omega) w.hz
    rw [desc_eq w n (by omega) hb hu]
    exact desc w.hp hn w.hz

theorem below_gap (n : ℕ) (hn : w.a+w.b+2 ≤ n) (hi : 0 < w.words n 1) :
    oddGap 1 (w.z / (↑(w.a+w.b):ℝ)^2) < w.gap false n 1 := by
  have hh := determinant_pos w n hn
  have hp : (0:ℝ) < ↑(w.a+w.b) := by exact_mod_cast w.hp
  unfold determinant detOne at hh
  push_cast at hh hp
  norm_num [oddGap,Switch.loss,Switch.pol,scale,Family.gap]
  field_simp
  linarith only [hh]

theorem strict (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (he : c.k = 1) : reference P K z < c.gap z := by
  by_contra! hh
  have hn := Joint.visible c hp hk hc hi hh
  have h₀ := le_odd hp hk hz hc.1 (hc.2.trans he.le) (by decide)
  rw [he] at hi
  have hg := below_gap (c.atWeight z hz) c.n hn hi
  have h₁ : (c.atWeight z hz).gap false c.n 1 = c.gap z := by
    unfold Center.gap
    rw [he]
    rfl
  rw [h₁] at hg
  exact hh.not_gt (h₀.trans_lt hg)

theorem score_ge_two (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (h : c.gap z ≤ reference P K z) : 2 ≤ c.k := by
  by_contra! hl
  have := c.hk
  exact h.not_gt (strict hp hk hz hc hi (by omega))

end Patterns.Weighted.SingleScore
