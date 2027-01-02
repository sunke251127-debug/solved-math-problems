import Patterns.ScoreThreeTrack
import Patterns.ScoreThreeStrict

/-!
# Matching an exceptional column to a finite observation

The parameter u is an integer distance from the first possible
support of the upper neighbor. No pattern split is fixed.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis FiniteAxis Joint

structure Placed (d : Track) (P : ℕ) (c : Center) (u : ℕ) : Prop where
  cutoff : P = d.param
  actual : c.p = d.param
  base : c.base = d.base
  start : c.start = d.base
  length : c.n = d.origin+u
  score : c.k = 3

variable {d : Track} {P K u : ℕ} {c : Center} {z : ℝ}

theorem placement (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (he : c.k = 3) (h : c.gap z ≤ reference P K z) :
    ∃ d u, Placed d P c u := by
  have ht := upper_row hz h
  rw [he] at ht
  have hn := length_le hz ht
  obtain ⟨⟨hl,hd⟩,_⟩ := forced hp hk hz hc hi he h
  rcases hd with ⟨hm,hb,hu⟩|⟨hm,hb,hu⟩
  · norm_num [least,hb,hu,hm] at hn
    exact ⟨.asc,c.n-6,hl.symm.trans hm,hm,hb,hu,
      show c.n = 6+(c.n-6) by omega,he⟩
  rcases show c.p = 1 ∨ c.p = 2 by omega with hw|hw
  · norm_num [least,hb,hw] at hn
    exact ⟨.desc,c.n-7,hl.symm.trans hw,hw,hb,hu,
      show c.n = 7+(c.n-7) by omega,he⟩
  norm_num [least,hb,hw] at hn
  exact ⟨.longer,c.n-9,hl.symm.trans hw,hw,hb,hu,
    show c.n = 9+(c.n-9) by omega,he⟩

def Track.center (d : Track) (u : ℕ) : Center :=
  ⟨d.base,d.base,d.param,0,d.origin+u,3,by simpa using d.param_pos,
    by cases d <;> simp only [Track.origin] <;> omega,by decide⟩

theorem Track.placed (d : Track) (u : ℕ) : Placed d d.param (d.center u) u :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

namespace Placed

variable (h : Placed d P c u)
include h

theorem hp : 1 ≤ P := h.cutoff.symm ▸ d.param_pos

theorem fits (hk : K ≤ 3) : c.fits P K :=
  ⟨(h.cutoff.trans h.actual.symm).le,hk.trans h.score.ge⟩

theorem supported (hz : 0 < z) : 0 < c.row z c.k := by
  have ha := h.actual
  have hb := h.base
  have hu := h.start
  have hn := h.length
  rw [h.score]
  by_cases hh : c.p = 1
  · let w := c.atWeight 1 zero_le_one
    apply (c.row_transfer 3 (show (0:ℝ) ≤ 1 by norm_num) hz).2
    apply (w.weighted_three_support hh c.n 3 c.hn (by decide)).mpr
    cases d <;>
      norm_num [w,Center.atWeight,Family.index,Family.model,Family.offset,hb,hu,
        Track.base,Track.origin] at hn ⊢ <;> omega
  have hp := d.param_pos
  apply (c.support_fixed hz.le (by omega) 3).mpr
  cases d <;> norm_num [Track.param,Track.origin,Track.base,hb] at ha hn ⊢ <;> omega

theorem counts (hz : 0 ≤ z) : comparison (c.atWeight z hz) P c.n = d.poly u z := by
  let w := c.atWeight z hz
  have hp : w.a+w.b = d.param := h.actual
  have hb : w.base = d.base := h.base
  have hu : w.start = d.base := h.start
  have hn := h.length
  rw [h.cutoff]
  cases d with
  | asc =>
    rw [formula_III w _ c.n c.hn hb hu,Track.poly]
    dsimp only
    rw [hp]
    norm_num [Track.origin,Track.param] at hn ⊢
    congr 1 <;> norm_cast <;> omega
  | desc =>
    rw [formula_IV w _ c.n c.hn hb hu,Track.poly]
    dsimp only
    rw [hp]
    norm_num [Track.origin,Track.param] at hn ⊢
    congr 1 <;> norm_cast <;> omega
  | longer =>
    rw [formula_IV w _ c.n c.hn hb hu,Track.poly]
    dsimp only
    rw [hp]
    norm_num [Track.origin,Track.param] at hn ⊢
    congr 1 <;> norm_cast <;> omega

end Placed
end Patterns.Weighted.ScoreThree
