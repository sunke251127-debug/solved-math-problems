import Patterns.TurningLaw
import Patterns.ContactMinimal

/-!
# Algebraic degrees of the two sequences

The length does not appear in either bound. The adjacent comparison
cannot be a polynomial identity because the two values differ already
at the limiting weight t.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Polynomial Set

variable {P K N n : ℕ} {c : Center} {t a d : ℝ} {v w : ℕ → ℝ}

theorem distinct_at {c e : Center} {z t : ℝ}
    (hc : 0 < c.row t c.k) (he : 0 < e.row t e.k)
    (hn : c.gap t ≠ e.gap t) (hc' : 0 < c.row z c.k) (he' : 0 < e.row z e.k)
    (hz : c.gap z = e.gap z) :
    IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ (c.k + rowShift c) + (e.k + rowShift e) := by
  let f := (centerLaw c).wedge (centerLaw e)
  have h : f ≠ 0 := by
    intro h
    have hm := (Law.wedge_iff (center_den c hc) (center_den e he)).mp
      (show aeval t f = 0 by rw [h,map_zero])
    rw [center_value c hc,center_value e he] at hm
    exact hn hm
  have ha : aeval z f = 0 := by
    unfold f
    rw [Law.wedge_iff (center_den c hc') (center_den e he'),
      center_value c hc',center_value e he']
    exact hz
  refine ⟨⟨f,h,ha⟩,?_⟩
  exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z h ha)).trans
    (Law.wedge_degree (center_degree c) (center_degree e))

namespace Ladder

variable (h : Ladder P K c t a d N v w)
include h

theorem first_degree (hk : 1 ≤ K) (hn : N ≤ n) :
    IsAlgebraic ℚ (v n) ∧ (minpoly ℚ (v n)).natDegree ≤ 2*c.k := by
  have hx := h.firstCuts.inside n hn
  have hz := Ioo_subset_Icc_self hx
  have hp : 1 ≤ P := h.target.length ▸ c.hp
  have hv : contact P K (resize c n (h.start.trans_le hn)) (v n) :=
    ⟨h.target.fits,(h.identities _ hz n hn).support,(h.first _ hz n hn).eq.mpr rfl⟩
  have hu := (h.root_pos.trans hx.1).le
  refine ⟨hv.algebraic hp hk hu,(hv.degree hp hk hu).trans ?_⟩
  simp [rowShift,resize,h.target.start,← h.target.score,two_mul]

theorem next_degree (hn : N ≤ n) :
    IsAlgebraic ℚ (w n) ∧ (minpoly ℚ (w n)).natDegree ≤ 2*c.k := by
  have hx := h.nextCuts.inside n hn
  have hz := Ioo_subset_Icc_self hx
  have ht : t ∈ Icc t (t+d) := ⟨le_rfl,le_add_of_nonneg_right h.width.le⟩
  have hs := distinct_at (c:=resize c n (h.start.trans_le hn))
    (e:=resize c (n+1) (by omega))
    (h.identities _ ht n hn).support (h.identities _ ht (n+1) (by omega)).support
    ((h.next _ ht n hn).gt.mpr hx.1).ne'
    (h.identities _ hz n hn).support (h.identities _ hz (n+1) (by omega)).support
    ((h.next _ hz n hn).eq.mpr rfl)
  simpa [rowShift,resize,h.target.start,two_mul] using hs

end Ladder
end Patterns.Weighted.Turning
