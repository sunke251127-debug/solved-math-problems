import Patterns.AxisShape
import Patterns.AxisFailure

/-!
# Subfamilies with the original reference

Only the actual extra length is restricted in `longer`. The starting
parameter in the reference is unchanged. The support test removes all
zero-neighbor rows before one needs a tilt parameter.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Set Low

variable {P K : ℕ} {z : ℝ}

theorem cap_initial (hp : 1 ≤ P) (hk : 1 ≤ K) : Initial (cap P K) := by
  rcases le_or_gt (firstOddAtLeast K) P with h|h
  · exact .inl (cap_unbounded hp hk h)
  obtain ⟨w,⟨hw,he⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr h
  have eq := cap_eq hp hk hw he
  have h1 : 1 ∈ cap P K := valid_subset_cap hp hk (unit_valid hp hk ⟨zero_le_one,le_rfl⟩)
  rw [eq] at h1
  exact .inr ⟨w,h1.2,eq⟩

theorem Initial.closed (h : Initial s) : IsClosed s := by
  rcases h with rfl|⟨_,_,rfl⟩
  · exact isClosed_Ici
  · exact isClosed_Icc

/-- The subfamily used in the residual case. Both p and the two
orientations still range over all admissible choices with p ≥ 55. -/
def longer (P K : ℕ) : Set ℝ :=
  {z | 0 ≤ z ∧ ∀ c : Center, c.fits 55 K → 0 < c.row z c.k → reference P K z ≤ c.gap z}

theorem valid_subset_longer (hp : 1 ≤ P) (hk : 1 ≤ K) (h : P ≤ 55) :
    valid P K ⊆ longer P K := by
  intro z hz
  exact ⟨hz.1,fun c hc hi => (valid_iff hp hk hz.1).mp hz c ⟨h.trans hc.1,hc.2⟩ hi⟩

theorem longer_closed (P K : ℕ) : IsClosed (longer P K) := by
  refine isClosed_iff_frequently.mpr ?_
  intro z h
  have hz : z ∈ Ici (0:ℝ) :=
    isClosed_iff_frequently.mp isClosed_Ici z (h.mono (fun _ hx => hx.1))
  refine ⟨hz,?_⟩
  intro c hc hi
  by_contra! hf
  have he := ((c.continuous_row _).continuousAt.eventually (lt_mem_nhds hi)).and
    ((c.gap_continuousAt hi).eventually_lt (reference_continuousAt P K hz) hf)
  obtain ⟨_,hw,hi,hg⟩ := (h.and_eventually he).exists
  exact hg.not_ge (hw.2 c hc hi)

theorem reference_lt (P K k : ℕ) (z : ℝ) : reference P K z < (k:ℝ)+1 := by
  have h : scale 1 K < 1 := by
    unfold scale
    exact (div_lt_one (by positivity)).mpr (by linarith)
  exact lt_of_le_of_lt (min_le_left _ _)
    (h.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _)))

namespace Center

/-- For p ≥ 2 this integer condition detects simultaneous positivity
at the central score and both neighbors, even at zero activity. -/
def three (c : Center) : Prop := 2*(c.k+1) + (if c.base then 1 else 0) ≤ c.n

def diff (c : Center) (P K : ℕ) (z : ℝ) : ℝ := c.gap z - reference P K z

variable (c : Center)

theorem three_iff (hz : 0 ≤ z) (hp : 2 ≤ c.p) :
    c.three ↔ 0 < c.row z (c.k-1) ∧ 0 < c.row z c.k ∧ 0 < c.row z (c.k+1) := by
  simp only [three,c.support_fixed hz hp]
  omega

theorem diff_continuousAt (hz : 0 ≤ z) (hp : 2 ≤ c.p) (ht : c.three) :
    ContinuousAt (c.diff P K) z :=
  (c.gap_continuousAt ((c.three_iff hz hp).mp ht).2.1).sub
    (reference_continuousAt P K hz)

theorem strict_of_not_three (hz : 0 ≤ z) (hp : 2 ≤ c.p) (ht : ¬ c.three) :
    reference P K z < c.gap z := by
  have hr : c.row z (c.k+1) = 0 := le_antisymm
    (le_of_not_gt fun he => ht ((c.support_fixed hz hp _).mp he)) (c.row_nonneg _ hz)
  simpa [gap,hr] using reference_lt P K c.k z

end Center

/-- It suffices to check the family with p ≥ 55 and the remaining
integer-supported triples. This holds without any analytic hypotheses. -/
theorem split_iff (hp : 2 ≤ P) (hu : P ≤ 55) (hk : 1 ≤ K) :
    z ∈ valid P K ↔ z ∈ cap P K ∧ z ∈ longer P K ∧
      ∀ c : Center, c.fits P K → c.p ≤ 54 → c.three → 0 ≤ c.diff P K z := by
  have hp' : 1 ≤ P := by omega
  constructor
  · intro hv
    refine ⟨valid_subset_cap hp' hk hv, valid_subset_longer hp' hk hu hv,?_⟩
    intro c hc _ ht
    exact sub_nonneg.mpr ((valid_iff hp' hk hv.1).mp hv c hc
      ((c.three_iff hv.1 (hp.trans hc.1)).mp ht).2.1)
  rintro ⟨hz,hl,h⟩
  apply (valid_iff hp' hk hz.1).mpr
  intro c hc hi
  rcases le_or_gt 55 c.p with he|he
  · exact hl.2 c ⟨he,hc.2⟩ hi
  by_cases ht : c.three
  · exact sub_nonneg.mp (h c hc (by omega) ht)
  · exact (c.strict_of_not_three hz.1 (hp.trans hc.1) ht).le

end Patterns.Weighted.Axis
