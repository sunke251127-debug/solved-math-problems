import Patterns.AxisFlowMinorSums

/-!
# Cassini descent with both boundary terms

The center slot count of deltaRow i is i+1.
A single step drops a nonnegative minor. A second
step leaves z² times the determinant at offset a+p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

theorem deep_cassini_first (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (ha : DeepRoom p R n 2 a) (hs : s ≤ R) :
    tier m p n 0 a s * (m.boundary * tier m p n 1 a s - m.z*tier m p n 0 (a+p) s) ≤
    deltaRow m p n 0 a s := by
  have hl := deep_walk_left m hp hr (Nat.zero_le _) ha hs
  rw [deltaRow]
  linear_combination hl - tier m p n 1 a s * expand_one m p n a s
    + tier m p n 0 a s * expand_two m p n 0 a s

theorem cassini_first (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n 2 a) (hs : s ≤ R) :
    tier m p n 0 a s * (m.boundary * tier m p n 1 a s - m.z*tier m p n 0 (a+p) s) ≤
    deltaRow m p n 0 a s :=
  deep_cassini_first m (by omega) hr (ha.deep hp) hs

theorem deep_cassini_drop (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (hi : i+1 ≤ R) (ha : DeepRoom p R n (i+3) a) (hs : s ≤ R) :
    m.z * (tier m p n (i+2) a s * tier m p n i (a+p) s -
      tier m p n (i+1) a s * tier m p n (i+1) (a+p) s) ≤
    deltaRow m p n (i+1) a s := by
  have hl := deep_walk_left m hp hr hi ha hs
  rw [deltaRow]
  linear_combination hl - tier m p n (i+2) a s * expand_two m p n i a s
    + tier m p n (i+1) a s * expand_two m p n (i+1) a s

theorem cassini_drop (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : i+1 ≤ R) (ha : Room p R n (i+3) a) (hs : s ≤ R) :
    m.z * (tier m p n (i+2) a s * tier m p n i (a+p) s -
      tier m p n (i+1) a s * tier m p n (i+1) (a+p) s) ≤
    deltaRow m p n (i+1) a s :=
  deep_cassini_drop m (by omega) hr hi (ha.deep hp) hs

theorem deep_cassini_second (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (ha : DeepRoom p R n 3 a) (hs : s ≤ R) :
    m.z*tier m p n 0 (a+p) s *
      (m.z*tier m p n 0 (a+p) s - m.boundary * tier m p n 1 a s) ≤
    deltaRow m p n 1 a s := by
  have hb := ha.fewer (by decide : 2 ≤ 3)
  have hl := deep_walk_right m hp hr (Nat.zero_le _) hb hs
  have hu := deep_minor_order m hp hr (Nat.zero_le _) (hb.step le_rfl) hs
    (by omega : a ≤ a+p)
  apply le_trans _ (deep_cassini_drop m hp hr (i:=0) hr ha hs)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ m.hz
  have hv := mul_le_mul_of_nonneg_left hu m.hb
  linear_combination hl + hv - tier m p n 0 (a+p) s * expand_two m p n 0 a s
    + tier m p n 1 (a+p) s * expand_one m p n a s

theorem cassini_second (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n 3 a) (hs : s ≤ R) :
    m.z*tier m p n 0 (a+p) s *
      (m.z*tier m p n 0 (a+p) s - m.boundary * tier m p n 1 a s) ≤
    deltaRow m p n 1 a s :=
  deep_cassini_second m (by omega) hr (ha.deep hp) hs

theorem deep_cassini_step (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (hi : i+2 ≤ R) (ha : DeepRoom p R n (i+4) a) (hs : s ≤ R) :
    m.z^2*deltaRow m p n i (a+p) s ≤ deltaRow m p n (i+2) a s := by
  have hl := deep_walk_right m hp hr (by omega : i+1 ≤ R) (ha.fewer (by omega)) hs
  apply le_trans _ (deep_cassini_drop m hp hr hi ha hs)
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ m.hz
  rw [deltaRow]
  linear_combination hl - tier m p n (i+1) (a+p) s * expand_two m p n (i+1) a s
    + tier m p n (i+2) (a+p) s * expand_two m p n i a s

theorem cassini_step (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : i+2 ≤ R) (ha : Room p R n (i+4) a) (hs : s ≤ R) :
    m.z^2*deltaRow m p n i (a+p) s ≤ deltaRow m p n (i+2) a s :=
  deep_cassini_step m (by omega) hr hi (ha.deep hp) hs

end Patterns.Weighted.AxisFlow
