import Patterns.AxisFlowCompactOdd

/-!
# Locating the even boundary error at the midpoint

Keep the final offset of the double steps instead
of bounding the remaining mass at offset zero.
This permits the same comparison polynomial for
a short pattern at either parity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ} {x y z u v : ℝ}

theorem compact_boundary (m : Model Z) (hp : 4 ≤ p) (hw : p ≤ 54)
    (hr : 1 ≤ R) (ha : Room p R n 1 a) (hs : s ≤ R)
    (hm : m.boundary ≤ 1) (hz : 1 ≤ m.z) :
    m.boundary*tier m p n 1 a s ≤ 129*(m.z*tier m p n 0 (a+p) s) := by
  have hb := ha.step le_rfl
  have h₁ := tier_pos m (by omega : 1 ≤ p) hb (by omega : s ≤ 2*R)
  have h₂ := tier_pos m (by omega : 1 ≤ p) (ha.fewer (by decide : 0 ≤ 1)) (by omega : s ≤ 2*R)
  have hl := retained_mass m hp hr (Nat.zero_le _) hb hs le_rfl
  have ht : (p:ℝ) ≤ 54 := by exact_mod_cast hw
  linarith only [h₁,hl,boundary_le m hp hr ha hs hm,
    mul_le_mul_of_nonneg_right ht h₂.le,mul_le_mul_of_nonneg_right hz h₁.le]

theorem compact_determinant (m : Model Z) (hp : 4 ≤ p) (hw : p ≤ 54)
    (hr : 1 ≤ R) (hi : 2*j+1 ≤ R) (ha : Room p R n (2*j+3) a)
    (hs : s ≤ R) (hm : m.boundary ≤ 1) (hz : 1 ≤ m.z) :
    -(128*m.z^(2*j+2)*tier m p n 0 (a+j*p+p) s ^ 2) ≤
      deltaRow m p n (2*j+1) a s := by
  have hb := (show Room p R n (3+2*j) a by rw [Nat.add_comm]; exact ha).jump
  have hc := hb.fewer (by decide : 1 ≤ 3)
  have ht := tier_pos m (by omega : 1 ≤ p) (hc.step le_rfl) (by omega : s ≤ 2*R)
  have hu := compact_boundary m hp hw hr hc hs hm hz
  have hv := mul_nonneg (pow_nonneg m.hz (2*j)) (mul_nonneg m.hz ht.le)
  apply le_trans _ (cassini_even m hp hr hi ha hs)
  rw [pow_add m.z (2*j) 2]
  linarith only [mul_le_mul_of_nonneg_left hu hv]

end Patterns.Weighted.AxisFlow
