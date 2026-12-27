import Patterns.AxisFlowNoFlat

/-!
# A positive coefficient of the first extra hit

At p at least eight any finite comparison at or below the
reference requires a word with exactly one extra hit at
the central score. This is stronger than a bound based on
the support of the lower neighbor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {P K k m : ℕ} {c : Center} {z : ℝ}

theorem hit_of_degree (hl : 2 ≤ c.p) (ht : Space.Top c k m) (hm : 1 ≤ m) :
    0 < Space.coeff c k 1 := by
  obtain ⟨hs,hb⟩ := (Space.coeff_iff c hl _ _).mp ht.pos
  rw [Space.coeff_iff c hl]
  rcases eq_or_lt_of_le hm with rfl|hm
  · exact ⟨hs,hb⟩
  have he := Nat.mul_le_mul_left (c.p-2) (show 1 ≤ m by omega)
  rw [if_neg (by omega : ¬ 2*1=k+rowShift c)]
  exact ⟨by omega,by omega⟩

theorem first_hit (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hl : 8 ≤ c.p) (hg : c.gap z ≤ reference P K z) :
    0 < Space.coeff c c.k 1 := by
  have hh : 2 ≤ c.p := by omega
  obtain ⟨_,m,_,_,hm,_⟩ := Space.neighbors hh hz hg
  have hi := (c.support_fixed hz hh _).mp (FiniteAxis.upper_row hz hg)
  apply hit_of_degree hh hm
  by_contra! he
  rw [show m=0 by omega] at hm
  exact hg.not_gt (no_flat hp hk hz hc
    ((c.support_fixed hz hh c.k).mpr (by omega)) hl hm.bound)

theorem length (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hl : 8 ≤ c.p) (hg : c.gap z ≤ reference P K z) :
    2 ≤ c.k+rowShift c ∧
      Recovery.total c+c.p+(if 2=c.k+rowShift c then boundary c else 0) ≤ c.n+2 := by
  have he := (Space.coeff_iff c (by omega) c.k 1).mp (first_hit hp hk hz hc hl hg)
  unfold Recovery.total
  rw [show 2*1=2 by decide,Nat.mul_one] at he
  omega

end Patterns.Weighted.AxisFlow
