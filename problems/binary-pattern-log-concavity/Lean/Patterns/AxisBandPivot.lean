import Patterns.AxisBandBridge
import Patterns.AxisBandNeighbors

/-!
# Two contacts compared at one intervening success

Resize only the center of the second return. This preserves its
actual pattern and its score even if a different pattern was the
first to fail after the intervening success.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis Low

variable {P K J : ℕ} {s : Side} {z u b v d : ℝ} {c i m : Center}

theorem Point.fall_at (h : Point P K s z c) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    fall c.gap z = ((c.k:ℝ)+1 - reference P K z) * bend c z := by
  rw [fall_eq (zero_lt_one.trans (h.arithmetic hp hk).2) h.rows,tilt,multiple,h.2.2.1.2.2]

theorem pivot (hi : Edge P K J .left u i) (hm : Point P K .right v m)
    (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : u ≤ b) (hv : b ≤ v) :
    fall i.gap u ≤ fall m.gap v ∧
    fall i.gap u ≤ drop P (firstOddAtLeast K) b ∧
    (scale 1 K ≤ oddBranch P (firstOddAtLeast K) b → fall i.gap u ≤ 0) ∧
    (oddBranch P (firstOddAtLeast K) b ≤ scale 1 K →
      drop P (firstOddAtLeast K) b ≤ fall m.gap v) := by
  have hb := (zero_lt_one.trans (hi.arithmetic hp hk).2).trans_le hu
  obtain ⟨hs,ht⟩ := hi.before hp hk hu
  obtain ⟨hl,hr⟩ := hm.after hp hk hb hv
  refine ⟨?_,hs,ht,hr⟩
  exact (le_total (scale 1 K) (oddBranch P (firstOddAtLeast K) b)).elim
    (fun he => (ht he).trans hl) (fun he => hs.trans (hr he))

theorem Pair.means (h : Pair P K J b d) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    ∃ (u v w : ℝ) (i l : Center) (n : ℕ), ∃ hn : 1 ≤ n,
      u ≤ b ∧ b ≤ v ∧ v < w ∧ w ≤ d ∧
      Edge P K J .left u i ∧ Edge P K J .left w l ∧
      Point P K .right v (resize l n hn) ∧
      ((i.k:ℝ)+1 - reference P K u) * bend i u ≤
        ((l.k:ℝ)+1 - reference P K v) * bend (resize l n hn) v := by
  obtain ⟨_,u,v,w,i,l,hu,hv,hw,hi,hl,_,hvw,_,_,n,hn,hm⟩ := h
  refine ⟨u,v,w,i,l,n,hn,hu,hv,hvw,hw,hi,hl,hm,?_⟩
  have he := (pivot hi hm hp hk hu hv).1
  rw [hi.fall_at hp hk,hm.fall_at hp hk] at he
  exact he

end Patterns.Weighted.AxisBand
