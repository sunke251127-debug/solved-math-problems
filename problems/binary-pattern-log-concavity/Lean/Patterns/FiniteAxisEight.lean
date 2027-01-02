import Patterns.FiniteAxisCheck

/-!
# Kernel certificate up to length eight

Before length eight all comparisons pass. At length eight a possible
failure must be in the descending direction with p=1, k=3 and K=2
or K=3. The checker uses neither native evaluation nor floating point.
-/

namespace Patterns.Weighted.FiniteAxis.IntPoly
open Axis Joint

def retained : FilterTest := fun b u p n k P K =>
  if n ≤ 8 then n == 8 && p == 1 && k == 3 && b && u &&
    P == 1 && (K == 2 || K == 3)
  else true

theorem through_eight : allPos (verify retained) 8 = true := by decide +kernel

theorem first_possible {P K : ℕ} {c : Center} {z : ℝ}
    (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hn : c.n ≤ 8) (hf : fails P K c z) :
    c.n = 8 ∧ c.p = 1 ∧ c.k = 3 ∧ c.base = true ∧ c.start = true ∧
    P = 1 ∧ (K = 2 ∨ K = 3) := by
  have h := (verify_sound hp hk hz hf (allPos_sound through_eight c.hn hn)).1
  simp only [retained,if_pos hn,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf'⟩,hg⟩ := h
  exact ⟨ha,hb,hc,hd,he,hf',hg⟩

theorem seven {P K : ℕ} {z : ℝ} (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    ¬boundedFailure P K 7 z := by
  rintro ⟨c,hn,hf⟩
  have := (first_possible hp hk hz (by omega) hf).1
  omega

end Patterns.Weighted.FiniteAxis.IntPoly
