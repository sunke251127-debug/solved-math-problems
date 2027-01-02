import Patterns.CriticalOrderFormula
import Patterns.CriticalOrderContacts

/-!
# Finite formulas for the band, without a transversality hypothesis

All weights above the first-order root have an attained minimum
in every band containing the first odd score. Therefore using
finitely many rational formulas near the root is equivalent to
one literal center winning on the whole right interval.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint LongPattern Filter Topology Set

variable {P K J : ℕ} {c : Center} {t z : ℝ}

def allowed (P K J : ℕ) (c : Center) := c.fits P K ∧ c.k ≤ J

theorem band_literal (P K J : ℕ) : Literal (allowed P K J) (scores P K J) := by
  intro z x
  simp only [scores,mem_setOf_eq,allowed,and_assoc]

theorem band_realizes : Realizes (allowed P K J) (scores P K J) c z ↔ bandBest P K J c z := by
  simp only [Realizes,allowed,bandBest,and_assoc,and_comm]

theorem band_attained (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hr : firstCoeff P (firstOddAtLeast K) t = 0) (hz : t < z) :
    ∃ c, bandBest P K J c z ∧ c.gap z < reference P K z := by
  have hi := window_cap hp hk hj
  rw [cap_eq hp hk ht hr] at hi
  obtain ⟨d,hd,hs,hl,hg⟩ := IntegerSearch.strictly_below hp hk hj (ht.trans hz).le
    le_rfl (fun hv => hz.not_ge (hi hv).2)
  obtain ⟨hf,hj',_⟩ := IntegerSearch.in_scope hd
  exact ⟨d,⟨hj',hf,hs,hl⟩,hg⟩

theorem band_formulas (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hr : firstCoeff P (firstOddAtLeast K) t = 0) :
    Formulas (scores P K J) t ↔ ∃ c, ∀ᶠ z in 𝓝[>] t, bandBest P K J c z := by
  have ha : ∀ᶠ z in 𝓝[>] t, ∃ c, Realizes (allowed P K J) (scores P K J) c z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨c,hc,_⟩ := band_attained hp hk hj ht hr hz
    exact ⟨c,band_realizes.mpr hc⟩
  simp only [(band_literal P K J).formulas_iff ht.le ha,band_realizes]

theorem NoFixed.infinite (he : NoFixed P K J t) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) (ht : 0 < t) (hr : firstCoeff P (firstOddAtLeast K) t = 0) :
    ¬Formulas (scores P K J) t := by
  intro hf
  obtain ⟨c,hc⟩ := (band_formulas hp hk hj ht hr).mp hf
  obtain ⟨_,hi,_,_,_⟩ := hc.exists
  obtain ⟨z,⟨_,hm,hs,hl⟩,hn,hz⟩ := (hc.and ((he c hi).and self_mem_nhdsWithin)).exists
  obtain ⟨d,hd,hg⟩ := band_attained hp hk hj ht hr hz
  exact hn ⟨hm,hs,(hl.unique hd.2.2.2).trans_lt hg⟩

theorem covered_formulas (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hr : firstCoeff P (firstOddAtLeast K) t = 0) (hl : RightCover P K t) :
    FiniteFormulas P K t ↔ fixedMinimum P K t :=
  global_formulas ht.le (root_attained hp hk ht hr hl)

end Patterns.Weighted.CriticalOrder
