import Patterns.AxisPressureLiteral
import Patterns.LocalFloor
import Patterns.AxisFamilies

/-!
# A strict dip forces arbitrarily high finite failures

The bad scores can be chosen beyond any prescribed ceiling
in one unmarked column family. This uses only a strict inequality
with the density. It does not decide equality with the density.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Axis LocalAxis Set

variable {P K p : ℕ} {x z D : ℝ}

theorem witness (hp : 2 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) (hz : 0 < z)
    (hd : Density.profile p x z < D) (N : ℕ) :
    ∃ c : Center, c.base = false ∧ c.start = false ∧ c.a = p ∧ c.b = 0 ∧
      N < c.k ∧ 2*c.k ≤ c.n ∧ 0 < c.row z c.k ∧ c.gap z < D := by
  by_contra he
  have hp' : 1 ≤ p := by omega
  let w := model hp' hz.le
  have hr : Rows w.model p (N+1) D := by
    intro n hn
    refine ⟨solid hp hz.le hn,accepts hp' hz.le hn ?_⟩
    intro k hk hK hi
    have ht := (support hp hz.le hn k).mp (by rw [literal hp' hz.le hn hk]; exact hi)
    exact le_of_not_gt fun h =>
      he ⟨center hp' hn hk,rfl,rfl,rfl,rfl,hK,ht,hi,h⟩
  exact hd.not_ge (hr.profile hp hz hx.1 hx.2)

theorem high_failure (hp : 1 ≤ P) (hz : 0 < z)
    (hd : bulk P z < reference P K z) (J : ℕ) :
    ∃ c : Center, c.base = false ∧ c.start = false ∧ c.b = 0 ∧
      c.fits P K ∧ J < c.k ∧ 2*c.k ≤ c.n ∧
        0 < c.row z c.k ∧ c.gap z < reference P K z := by
  have hl : reference P K z < 1 := by simpa using reference_lt P K 0 z
  obtain ⟨p,hlp,x,hx,he⟩ : ∃ p ≥ P, ∃ x ∈ Ioo (0:ℝ) 1, Density.profile p x z = bulk P z :=
    by
      rcases (least_bulk hp hz).1 with he|he
      · exact ((hd.trans hl).ne he).elim
      exact he
  have h₂ : 2 ≤ p := by
    by_contra! ht
    exact (he.trans_lt (hd.trans hl)).asymm
      (Density.short_profile (by omega) (by omega) hx.1 hx.2 hz)
  obtain ⟨c,hb,hs,ha,hc,hk,hn,hi,hg⟩ :=
    witness h₂ hx hz (he.trans_lt hd) (max K J)
  have hf : c.fits P K := by
    unfold Center.fits Center.p
    omega
  exact ⟨c,hb,hs,hc,hf,by omega,hn,hi,hg⟩

theorem valid_bound (hp : 1 ≤ P) (hz : 0 < z) (hv : z ∈ valid P K) :
    reference P K z ≤ bulk P z := by
  by_contra! hd
  obtain ⟨c,_,_,_,hc,_,_,hi,hg⟩ := high_failure hp hz hd 0
  exact hg.not_ge (hv.2.1 ⟨c,hc,hi,rfl⟩)

theorem valid_profile (hp : 1 ≤ P) (hz : 0 < z) (hv : z ∈ valid P K)
    (hl : P ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    reference P K z ≤ Density.profile p x z :=
  (valid_bound hp hz hv).trans (bulk_le hp hz hl hx)

end Patterns.Weighted.AxisPressure
