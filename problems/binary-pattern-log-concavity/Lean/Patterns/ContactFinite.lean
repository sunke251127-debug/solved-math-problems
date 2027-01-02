import Patterns.ContactOdd
import Patterns.JointCover

/-!
# All finite contacts occur at algebraic weights

This applies even when the contact does not realize the full infimum.
Each individual center gives only finitely many nonnegative contacts.
Bounding the word length alone bounds the union over all scores, both
patterns, both orientations and all splits.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Low Polynomial Set Filter Topology

variable {P K : ℕ} {z : ℝ} {c : Center}

theorem contact.above_one (h : contact P K c z) (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    1 < z := by
  by_contra! hl
  exact (unit_strict hp hk ⟨hz,hl⟩ c h.1 h.2.1).ne' h.2.2

theorem flat_distinct (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hi : 0 < c.row 1 c.k) (hz : 1 < z)
    (he : reference P K z = scale 1 K) : (centerLaw c).wedge (flatLaw K) ≠ 0 := by
  have hu := unit_strict hp hk ⟨zero_le_one,le_rfl⟩ c hc hi
  have hs : 1 / (P:ℝ)^2 < z / (P:ℝ)^2 := div_lt_div_of_pos_right hz (by positivity)
  have hh := oddGap_strict (firstOddAtLeast_pos K hk) (by positivity) hs
  have hl : scale 1 K ≤ oddGap (firstOddAtLeast K) (1/(P:ℝ)^2) :=
    le_trans (he ▸ min_le_right _ _) hh.le
  intro h
  have hg := (Law.wedge_iff (center_den c hi) (flat_den K 1)).mp (by rw [h,map_zero])
  rw [center_value c hi,flat_value] at hg
  rw [reference,min_eq_left hl] at hu
  exact hu.ne' hg

def contactRoots (P K : ℕ) (c : Center) : Set ℝ :=
  ((centerLaw c).wedge (flatLaw K)).rootSet ℝ ∪
    ((centerLaw c).wedge (oddLaw P (firstOddAtLeast K))).rootSet ℝ

theorem contact.roots (h : contact P K c z) (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    z ∈ contactRoots P K c := by
  have hi := (c.row_transfer _ hz one_pos).2 h.2.1
  have he := h.2.2
  rcases le_total (scale 1 K) (oddGap (firstOddAtLeast K) (z/(P:ℝ)^2)) with hl|hl
  · have hf : reference P K z = scale 1 K := min_eq_left hl
    left
    refine (mem_rootSet_of_ne (flat_distinct hp hk h.1 hi (h.above_one hp hk hz) hf)).mpr ?_
    rw [Law.wedge_iff (center_den c h.2.1) (flat_den K z),center_value c h.2.1,flat_value]
    exact he.trans hf
  · right
    refine (mem_rootSet_of_ne (odd_distinct hp hk h.1 hi)).mpr ?_
    rw [Law.wedge_iff (center_den c h.2.1) (odd_den P _ hz),center_value c h.2.1,
      odd_value P _ hz]
    exact he.trans (min_eq_right hl)

theorem contact.algebraic (h : contact P K c z) (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    IsAlgebraic ℚ z := by
  rcases h.roots hp hk hz with hf|ho
  · exact ⟨_,mem_rootSet.mp hf⟩
  · exact ⟨_,mem_rootSet.mp ho⟩

theorem contact_finite (hp : 1 ≤ P) (hk : 1 ≤ K) (c : Center) :
    {z : ℝ | 0 ≤ z ∧ contact P K c z}.Finite := by
  have hf : (contactRoots P K c).Finite := (rootSet_finite _ _).union (rootSet_finite _ _)
  exact hf.subset fun z hz => hz.2.roots hp hk hz.1

theorem bounded_finite (hp : 1 ≤ P) (hk : 1 ≤ K) (N : ℕ) :
    {z : ℝ | 0 ≤ z ∧ boundedContact P K N z}.Finite := by
  apply ((box_finite P K N).biUnion (fun c _ => contact_finite hp hk c)).subset
  rintro t ⟨ht,c,hn,hc⟩
  exact mem_biUnion (bounded_test c hp hk hc.1 hn hc.2.1 hc.2.2.le) ⟨ht,hc⟩

theorem contacts_countable (hp : 1 ≤ P) (hk : 1 ≤ K) :
    {z : ℝ | 0 ≤ z ∧ ∃ c, contact P K c z}.Countable := by
  apply (countable_iUnion fun n => (bounded_finite hp hk n).countable).mono
  rintro t ⟨ht,c,hc⟩
  exact mem_iUnion.mpr ⟨c.n,ht,c,le_rfl,hc⟩

theorem transcendental_strict (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ht : Transcendental ℚ z) (hv : z ∈ valid P K)
    (hc : c.fits P K) (hi : 0 < c.row z c.k) : reference P K z < c.gap z := by
  refine ((valid_iff hp hk hv.1).mp hv c hc hi).lt_of_ne ?_
  intro he
  exact ht ((show contact P K c z from ⟨hc,hi,he.symm⟩).algebraic hp hk hv.1)

theorem transcendental_unattained (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ht : Transcendental ℚ z) (hv : z ∈ valid P K) :
    ¬∃ c, optimizer P K c z := by
  rintro ⟨d,hc,hi,hm⟩
  exact (transcendental_strict hp hk ht hv hc hi).ne (hv.2.unique hm.isGLB)

end Patterns.Weighted.Joint
