import Patterns.ThreeBitPosition
import Patterns.FiniteAxisRows

/-!
# The two tied lengths use the original word counts

Both splits at a position give the same row. Work with the
coefficient lists of the literal words and clear the two middle
entries. The polynomial below is positive precisely when the
longer of the two tied lengths has the smaller gap.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis Filter FiniteAxis.IntPoly

variable {j d i : ℕ} {c e : Center} {z : ℝ}

theorem Position.support (h : Position j d c) (hz : 0 < z) : 0 < c.row z c.k := by
  obtain ⟨_,hc,ht⟩ := ((supported h.full).and (eventually_ge_atTop (0:ℝ))).exists
  exact (c.row_transfer _ ht hz).2 hc

def poly (j d k : ℕ) : Coeff :=
  FiniteAxis.IntPoly.counts true true 1 (j/2+j+3+d) k

theorem Position.row (h : Position j d c) (hz : 0 ≤ z) (k : ℕ) :
    c.row z k = value z (poly j d k) := by
  rw [← value_counts c hz,h.1,h.2.1,h.2.2.1,h.2.2.2.2,poly]

theorem Position.same (hc : Position j d c) (he : Position j d e) (hz : 0 ≤ z) :
    c.gap z = e.gap z := by
  simp only [Center.gap,hc.2.2.2.1,he.2.2.2.1,hc.row hz,he.row hz]

def product (j a b : ℕ) : Coeff :=
  mul (mul (poly j a (j-1)) (poly j a (j+1))) (mul (poly j b j) (poly j b j))

def difference (j d : ℕ) : Coeff :=
  add (product j (d+1) d) (times (-1) (product j d (d+1)))

theorem at_product (hc : Position j d c) (he : Position j i e) (hz : 0 ≤ z) :
    value z (product j d i) = c.row z (j-1)*c.row z (j+1)*e.row z j^2 := by
  simp only [hc.row hz,he.row hz,product,value_mul,pow_two]

theorem improves (hl : Position j (d+1) c) (hs : Position j d e) (hz : 0 < z)
    (h : 0 < value z (difference j d)) : c.gap z < e.gap z := by
  have hc := hl.support hz
  have he := hs.support hz
  rw [hl.2.2.2.1] at hc
  rw [hs.2.2.2.1] at he
  rw [difference,value_add,value_times,at_product hl hs hz.le,at_product hs hl hz.le] at h
  push_cast at h
  rw [Center.gap,Center.gap,hl.2.2.2.1,hs.2.2.2.1]
  refine mul_lt_mul_of_pos_left (sub_lt_sub_left ?_ _) (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

end Patterns.Weighted.ThreeBit
