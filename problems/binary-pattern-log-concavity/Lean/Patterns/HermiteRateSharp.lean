import Patterns.HermiteRateLimit

/-!
# All indices and both exact suprema

No strictly positive parameter attains the upper bound. The
correct parity and one of the maximizing indices are necessary
even for an approximating sequence. The unrestricted supremum
is witnessed by the ordinary profile alone.
-/

noncomputable section
namespace Patterns.Weighted.HermiteRate
open Hermite Polynomial Filter Topology Set

variable {e : Bool} {m : ℕ} {a : ℝ}

def special (e : Bool) (m : ℕ) : Prop :=
  if e then m=10 else m=3 ∨ m=5

def rangeOf (e : Bool) := {y : ℝ | ∃ m ≥ 3, ∃ a > 0, y = loss e m a}

theorem special_iff : special e m ↔ ∃ r, top e r ∧ m = index e r := by
  cases e
  · change (m=3 ∨ m=5) ↔ ∃ r, (r=0 ∨ r=1) ∧ m=2*r+3
    constructor
    · rintro (rfl|rfl)
      · exact ⟨0,.inl rfl,rfl⟩
      exact ⟨1,.inr rfl,rfl⟩
    rintro ⟨r,hr,hm⟩
    omega
  change m=10 ↔ ∃ r, r=3 ∧ m=2*r+4
  exact ⟨fun h => ⟨3,rfl,h⟩,fun ⟨_,h,hm⟩ => by omega⟩

theorem nonpos (hm : 3 ≤ m) (h : 0 < (det e m).coeff 0) (ha : 0 ≤ a) :
    loss e m a ≤ 0 := by
  rw [via_det]
  have hh := origin_pos (det_tail e m hm) h ha
  rw [div_eq_mul_inv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hh.le))
      (inv_nonneg.mpr (sq_nonneg _))

theorem strict_bound (e : Bool) (r : ℕ) (ha : 0 < a) :
    loss e (index e r) a < bound e r := by
  rw [cancel e r ha.ne',← majorant_zero]
  exact (majorizes e r ha.le).trans_lt (decreases e r le_rfl ha)

theorem strict (e : Bool) (hm : 3 ≤ m) (ha : 0 < a) : loss e m a < peak e := by
  rcases parity e hm with h|⟨r,rfl⟩
  · exact (nonpos hm h ha.le).trans_lt (peak_pos e)
  exact (strict_bound e r ha).trans_le (best e r)

theorem outside (hm : 3 ≤ m) (ha : 0 < a) (h : ¬special e m) :
    loss e m a < runnerUp e := by
  rcases parity e hm with hh|⟨r,rfl⟩
  · exact (nonpos hm hh ha.le).trans_lt (gap e).1
  exact (strict_bound e r ha).trans_le (other fun ht => h (special_iff.mpr ⟨r,ht,rfl⟩))

theorem special_limit (h : special e m) :
    Tendsto (loss e m) (𝓝[>] 0) (𝓝 (peak e)) := by
  obtain ⟨r,ht,rfl⟩ := special_iff.mp h
  rw [← at_top ht]
  exact limit e r

theorem reaches (e : Bool) {y : ℝ} (hy : y < peak e) : ∃ x ∈ rangeOf e, y < x := by
  have he : ∃ m, special e m := by
    cases e
    · exact ⟨3,.inl rfl⟩
    exact ⟨10,rfl⟩
  obtain ⟨m,hm⟩ := he
  obtain ⟨a,hh,ha⟩ := (((special_limit hm).eventually_const_lt hy).and
    (eventually_of_mem self_mem_nhdsWithin fun x hx => show 0 < x from hx)).exists
  obtain ⟨r,_,rfl⟩ := special_iff.mp hm
  exact ⟨_,⟨_,index_ge e r,a,ha,rfl⟩,hh⟩

theorem sharp (e : Bool) : IsLUB (rangeOf e) (peak e) := by
  constructor
  · rintro _ ⟨m,hm,a,ha,rfl⟩
    exact (strict e hm ha).le
  intro y hy
  exact le_of_not_gt fun hh => by
    obtain ⟨x,hx,hg⟩ := reaches e hh
    exact hg.not_ge (hy hx)

end Patterns.Weighted.HermiteRate
