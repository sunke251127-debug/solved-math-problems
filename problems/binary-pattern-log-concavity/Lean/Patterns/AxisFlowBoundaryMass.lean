import Patterns.AxisFlowStepMass

/-!
# Boundary signs at the two-slot endpoint

At boundary weight at most one, a mark of weight
at least 3p dominates the boundary term. With zero
boundary weight the same conclusion holds at every activity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

theorem deep_boundary_le (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (ha : DeepRoom p R n 1 a) (hs : s ≤ R) (hm : m.boundary ≤ 1) :
    m.boundary * tier m p n 1 a s ≤ ((p:ℝ)+1)*tier m p n 0 a s := by
  have hp' : 1 ≤ p := by omega
  have hu := (deep_walk_bounds m hp hr (Nat.zero_le _) ha hs).2
  have ht := deep_pos m hp' (ha.fewer (by decide : 0 ≤ 1)) (show s ≤ 2*R by omega)
  have hg := deep_pos m hp' ha (show s ≤ 2*R by omega)
  apply le_trans (mul_le_of_le_one_left hg.le hm)
  rw [expand_one]
  linarith only [hu,mul_le_of_le_one_left ht.le hm]

theorem boundary_le (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n 1 a) (hs : s ≤ R) (hm : m.boundary ≤ 1) :
    m.boundary * tier m p n 1 a s ≤ ((p:ℝ)+1)*tier m p n 0 a s :=
  deep_boundary_le m (by omega) hr (ha.deep hp) hs hm

theorem boundary_dominated (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n 1 a) (hs : s ≤ R) (hm : m.boundary ≤ 1)
    (hz : m.boundary=0 ∨ 3*(p:ℝ) ≤ m.z) :
    m.boundary * tier m p n 1 a s ≤ m.z * tier m p n 0 (a+p) s := by
  have hp' : 1 ≤ p := by omega
  have hb := ha.step le_rfl
  have hf := tier_pos m hp' hb (show s ≤ 2*R by omega)
  rcases hz with hz|hz
  · rw [hz,zero_mul]
    exact mul_nonneg m.hz hf.le
  have hl := retained_mass m hp hr (Nat.zero_le _) hb hs le_rfl
  have ht := tier_pos m hp' (ha.fewer (by decide : 0 ≤ 1)) (show s ≤ 2*R by omega)
  have hp'' : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hu := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) p)
  linarith only [hu,mul_le_mul_of_nonneg_right hz hf.le,
    mul_le_mul_of_nonneg_right hp'' ht.le,boundary_le m hp hr ha hs hm,ht]

theorem even_order (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : 2*j+1 ≤ R) (ha : Room p R n (2*j+3) a) (hs : s ≤ R)
    (hm : m.boundary ≤ 1) (hz : m.boundary=0 ∨ 3*(p:ℝ) ≤ m.z) :
    0 ≤ deltaRow m p n (2*j+1) a s := by
  have hb := (show Room p R n (3+2*j) a by rw [Nat.add_comm]; exact ha).jump
  have hc := hb.fewer (by decide : 1 ≤ 3)
  have hg := tier_pos m (by omega : 1 ≤ p) (hc.step le_rfl) (show s ≤ 2*R by omega)
  have ht := sub_nonneg.mpr (boundary_dominated m hp hr hc hs hm hz)
  exact le_trans (mul_nonneg (pow_nonneg m.hz _) (mul_nonneg (mul_nonneg m.hz hg.le) ht))
    (cassini_even m hp hr hi ha hs)

end Patterns.Weighted.AxisFlow
