import Patterns.AxisFlowHeight
import Patterns.AxisFlowLines
import Patterns.AxisFlowSingle

/-!
# A constant central row cannot touch the reference for p at least eight

No restriction is made on the weight, on the relative sizes
of the two cutoffs, or on the type of contact. The result also
applies below the reference, with no minimizing hypothesis.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {P K v : ℕ} {c : Center} {z : ℝ}

theorem strip_strict (hp : 1 ≤ P) (hz : 0 ≤ z) (hc : c.fits P K)
    (hl : 8 ≤ c.p) (h : Space.Strip c 0 v) :
    reference P K z < c.gap z := by
  have hj := (odd_le_succ K).trans (Nat.add_le_add_right hc.2 1)
  obtain ⟨hs,ht⟩ := bounds h hl
  have hn := speed_nn h
  rw [affine h hz]
  apply above hp K hz hn (price hp hc.1 hj hn hs)
  exact lt_of_le_of_lt (add_le_add le_rfl (payment hc.1 hj hn ht)) (height h hl)

theorem fixed_strict (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (h₁ : Space.atMost c (c.k-1) 0)
    (h₂ : Space.atMost c c.k 0) (h₃ : Space.atMost c (c.k+1) 0) :
    reference P K z < c.gap z := by
  have he : c.row z c.k = c.row 0 c.k := by
    rw [Permanent.fixed h₂ hz,Permanent.fixed h₂ le_rfl]
  have hh : c.gap z = c.gap 0 := by
    simp only [Center.gap,he,Permanent.fixed h₁ hz,Permanent.fixed h₃ hz,
      Permanent.fixed h₁ le_rfl,Permanent.fixed h₃ le_rfl]
  have h0 := unit_strict hp hk (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    c hc (by rwa [← he])
  rw [reference_zero P hk,← hh] at h0
  exact lt_of_le_of_lt (min_le_left _ _) h0

theorem no_flat (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (hl : 8 ≤ c.p) (hm : Space.atMost c c.k 0) :
    reference P K z < c.gap z := by
  have hp' : 2 ≤ c.p := by omega
  have hk' := c.hk
  rcases (by omega : c.k+rowShift c = 1 ∨ 2 ≤ c.k+rowShift c) with hr|hr
  · exact single hp hk hz hc hi hp' hr
  have hh : Space.Top c c.k 0 := ⟨Space.constant_pos hp' hz hi,hm⟩
  have ht := hh.full hp' (by omega)
  have hb := Space.boundary_le c
  have hu : Space.atMost c (c.k+1) 0 := by
    apply Space.degree_le c hp'
    intro i hi _
    have h := Nat.mul_le_mul_left (c.p-2) (show 1 ≤ i from hi)
    rw [Nat.mul_one] at h
    split_ifs at ht <;> omega
  by_cases he : Space.atMost c (c.k-1) 0
  · exact fixed_strict hp hk hz hc hi he hm hu
  have hL : 3 ≤ c.k+rowShift c ∧ Recovery.total c+c.p ≤ c.n+4 := by
    by_contra hh
    apply he
    apply Space.degree_le c hp'
    intro i hi hs
    have h := Nat.mul_le_mul_left (c.p-2) (show 1 ≤ i from hi)
    rw [Nat.mul_one] at h
    unfold Recovery.total at hh
    omega
  rw [if_neg (by omega)] at ht
  let v := c.n+4-(Recovery.total c+c.p)
  have h : Space.Strip c 0 v := by
    unfold v
    unfold Recovery.total at hL ⊢
    constructor <;> omega
  exact strip_strict hp hz hc hl h

end Patterns.Weighted.AxisFlow
