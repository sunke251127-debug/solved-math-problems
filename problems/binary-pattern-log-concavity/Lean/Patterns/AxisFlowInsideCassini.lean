import Patterns.AxisFlowInsideMinor
import Patterns.AxisFlowCassini

/-!
# Cassini comparison using half a width per slot

Use the two walk minors on opposite sides of
the same interval of offsets. An entire pair of
slots then costs a single shift by the width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem Inside.delta_first (h : Inside p n 4 a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 258 ≤ s) :
    tier m p n 0 a s * (m.boundary * tier m p n 1 a s - m.z*tier m p n 0 (a+p) s) ≤
    deltaRow m p n 0 a s := by
  have hl := h.walk_left (i:=0) m hp hs (by omega)
  rw [deltaRow]
  linear_combination hl - tier m p n 1 a s * expand_one m p n a s
    + tier m p n 0 a s * expand_two m p n 0 a s

theorem Inside.delta_drop (h : Inside p n (i+5) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 258 ≤ s) (hi : i+2 ≤ s+2) :
    m.z * (tier m p n (i+2) a s * tier m p n i (a+p) s -
      tier m p n (i+1) a s * tier m p n (i+1) (a+p) s) ≤
    deltaRow m p n (i+1) a s := by
  have hl := h.walk_left (i:=i+1) m hp hs hi
  rw [deltaRow]
  linear_combination hl - tier m p n (i+2) a s * expand_two m p n i a s
    + tier m p n (i+1) a s * expand_two m p n (i+1) a s

theorem Inside.delta_second (h : Inside p n 5 a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 258 ≤ s) :
    m.z*tier m p n 0 (a+p) s *
      (m.z*tier m p n 0 (a+p) s - m.boundary * tier m p n 1 a s) ≤
    deltaRow m p n 1 a s := by
  have hb := h.fewer (by decide : 0+4 ≤ 5)
  have hl := hb.walk_right m hp hs (by omega)
  have hu := hb.pair.minor (by omega : a ≤ a+p) m hp hs (by omega)
  apply le_trans _ (h.delta_drop (i:=0) m hp hs (by omega))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ m.hz
  have hv := mul_le_mul_of_nonneg_left hu m.hb
  linear_combination hl + hv - tier m p n 0 (a+p) s * expand_two m p n 0 a s
    + tier m p n 1 (a+p) s * expand_one m p n a s

theorem Inside.delta_step (h : Inside p n (i+6) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 258 ≤ s) (hi : i+3 ≤ s+2) :
    m.z^2*deltaRow m p n i (a+p) s ≤ deltaRow m p n (i+2) a s := by
  have hl := (h.fewer (by omega : i+1+4 ≤ i+6)).walk_right m hp hs (by omega)
  apply le_trans _ (h.delta_drop (i:=i+1) m hp hs hi)
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ m.hz
  rw [deltaRow]
  linear_combination hl - tier m p n (i+1) (a+p) s * expand_two m p n (i+1) a s
    + tier m p n (i+2) (a+p) s * expand_two m p n i a s

end Patterns.Weighted.AxisFlow
