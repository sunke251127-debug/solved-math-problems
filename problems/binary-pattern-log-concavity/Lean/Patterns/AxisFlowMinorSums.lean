import Patterns.AxisFlowLikelihood

/-!
# Summing the offset minors

Sum the two minor comparisons to the left or the right
of a single-step kernel. The sum of ordinary branches
lies between the unchanged and fully shifted rows.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

def walk (m : Model Z) (p n i a s : ℕ) := ∑ t ∈ range p, tier m p n i (a+t+1) s

def deltaRow (m : Model Z) (p n i a s : ℕ) :=
  tier m p n (i+1) a s ^ 2 - tier m p n i a s * tier m p n (i+2) a s

theorem expand_one (m : Model Z) (p n a s : ℕ) :
    tier m p n 1 a s = walk m p n 0 a s + m.boundary * tier m p n 0 a s := by
  unfold walk
  rw [tier_one,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_apply]

theorem expand_two (m : Model Z) (p n i a s : ℕ) :
    tier m p n (i+2) a s = walk m p n (i+1) a s + m.z*tier m p n i (a+p) s := by
  unfold walk
  rw [tier_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_apply]

theorem deep_walk_left (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (hi : i ≤ R) (ha : DeepRoom p R n (i+2) a) (hs : s ≤ R) :
    tier m p n i a s * walk m p n (i+1) a s ≤
    tier m p n (i+1) a s * walk m p n i a s := by
  rw [walk,walk,mul_sum,mul_sum]
  apply sum_le_sum
  intro t ht
  have := mem_range.mp ht
  exact deep_minor_order m hp hr hi (ha.step (by omega)) hs (by omega)

theorem walk_left (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : i ≤ R) (ha : Room p R n (i+2) a) (hs : s ≤ R) :
    tier m p n i a s * walk m p n (i+1) a s ≤
    tier m p n (i+1) a s * walk m p n i a s :=
  deep_walk_left m (by omega) hr hi (ha.deep hp) hs

theorem deep_walk_right (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (hi : i ≤ R) (ha : DeepRoom p R n (i+2) a) (hs : s ≤ R) :
    walk m p n i a s * tier m p n (i+1) (a+p) s ≤
    walk m p n (i+1) a s * tier m p n i (a+p) s := by
  rw [walk,walk,sum_mul,sum_mul]
  apply sum_le_sum
  intro t ht
  have := mem_range.mp ht
  exact deep_minor_order m hp hr hi (ha.step le_rfl) hs (by omega)

theorem walk_right (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : i ≤ R) (ha : Room p R n (i+2) a) (hs : s ≤ R) :
    walk m p n i a s * tier m p n (i+1) (a+p) s ≤
    walk m p n (i+1) a s * tier m p n i (a+p) s :=
  deep_walk_right m (by omega) hr hi (ha.deep hp) hs

end Patterns.Weighted.AxisFlow
