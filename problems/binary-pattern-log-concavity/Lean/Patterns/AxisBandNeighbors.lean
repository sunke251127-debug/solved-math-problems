import Patterns.AxisBandColumn
import Patterns.AxisBandGap
import Patterns.FiniteAxisTriangle

/-!
# A contact tests both adjacent word lengths

The right score being present forces the middle score to be
present at every length starting one step earlier. The shortest
patterns use their own (weight-dependent) support formula.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis LocalAxis Joint

variable {P K : ℕ} {s : Side} {z : ℝ} {c : Center}

theorem Point.rows (h : Point P K s z c) : Supported c z :=
  supported h.1.1 h.2.2.1.2.1 h.2.2.1.2.2.le

theorem Point.length (h : Point P K s z c) : 2 ≤ c.n := by
  have hi := h.rows.2.2
  have hk := c.hk
  have hp : 1 ≤ c.p := c.hp
  rcases eq_or_ne c.p 1 with he|he
  · have ht := FiniteAxis.short_support he h.1.1 hi
    omega
  have ht := (c.support_fixed h.1.1 (by omega) _).mp hi
  omega

theorem Point.box (h : Point P K s z c) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hl : 2 ≤ c.p) : 2*c.k+c.p ≤ c.n+4 :=
  FiniteAxis.triangle hp hk h.1.1 h.2.2.1.1 h.2.2.1.2.1 h.2.2.1.2.2.le hl

theorem Point.adjacent (h : Point P K s z c) {n : ℕ} (hn : c.n ≤ n+1) :
    0 < counts c z n c.k ∧ c.gap z ≤ trial c z n := by
  have ht := h.length
  have hn' : 1 ≤ n := by omega
  suffices hs : 0 < counts c z n c.k from ⟨hs,h.compare n hn' hs⟩
  have hi := h.rows.2.2
  have hp : 1 ≤ c.p := c.hp
  rcases eq_or_ne c.p 1 with he|he
  · let w := c.atWeight z h.1.1
    have hu := (w.weighted_three_support he c.n (c.k+1) c.hn (by omega)).mp hi
    apply (w.weighted_three_support he n c.k hn' c.hk).mpr
    unfold Family.index at hu ⊢
    by_cases hz : 0 < w.z
    · simp only [if_pos hz] at hu ⊢
      omega
    simp only [if_neg hz] at hu ⊢
    omega
  have hl : 2 ≤ c.p := by omega
  have hu := (c.support_fixed h.1.1 hl _).mp hi
  apply ((resize c n hn').support_fixed h.1.1 hl c.k).mpr
  change 2*c.k + (if c.base then 1 else 0) ≤ n
  omega

theorem Point.neighbors (h : Point P K s z c) :
    c.gap z ≤ trial c z (c.n-1) ∧ c.gap z ≤ trial c z (c.n+1) :=
  ⟨(h.adjacent (n:=c.n-1) (by omega)).2,(h.adjacent (n:=c.n+1) (by omega)).2⟩

end Patterns.Weighted.AxisBand
