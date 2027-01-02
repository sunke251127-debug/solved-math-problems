import Patterns.RecoveryClassification

/-!
# At most two lengths per column in the eventual set of failures

The classification with m=0 is a statement about the original
count at every nonnegative weight. For each column it leaves
only the two lengths corresponding to v=0,1.
-/

noncomputable section
namespace Patterns.Weighted.Recovery
open Axis Joint Filter

variable {P K v : ℕ} {c : Center}

theorem constant_row (h : Space.Strip c 0 v) {z : ℝ} (hz : 0 ≤ z) :
    c.row z c.k = (Space.center c 0 v : ℝ) := by
  let M := (c.k+rowShift c)/2
  have he := Space.truncate (p:=c.p) (b:=boundary c) (s:=c.k+degreeShift c)
    (n:=c.n) (r:=c.k+rowShift c) (a:=offset c) (m:=0)
    h.center.1.bound (Nat.zero_le M) z
  rw [Space.literal c hz c.k M le_rfl] at he
  rw [← he,← h.center.2]
  simp [Space.series,Space.coeff]

theorem two_lengths (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) (J : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits P K → c.k ≤ J → 0 < c.row z c.k →
      c.gap z ≤ reference P K z →
        ∃ v ≤ 1, c.n = c.k+degreeShift c+(c.k+rowShift c)+(c.p-4+v) ∧
          ∀ w : ℝ, 0 ≤ w → c.row w c.k = (Space.center c 0 v : ℝ) := by
  filter_upwards [Space.strict_outside hp hk hj J] with z he c hc hi hb hg
  have hx : c ∈ Space.exactSet P K J := by
    by_contra h
    exact hg.not_gt (he c hc hi hb h)
  obtain ⟨v,hv,_⟩ := positive_impossible hc hj hx.1.2
  exact ⟨v,hv.side,by simpa only [mul_zero,add_zero] using hv.length,
    fun _ hw => constant_row hv hw⟩

end Patterns.Weighted.Recovery
