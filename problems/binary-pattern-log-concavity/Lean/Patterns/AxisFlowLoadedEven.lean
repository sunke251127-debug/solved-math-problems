import Patterns.AxisFlowLongWords

/-!
# Even long rows at large activity

For an even slot count the extra boundary estimate is
unnecessary once the double weight dominates the
boundary term. This argument works from width four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem loaded_even_common {Z : ℝ} (m : Model Z) (hp : 4 ≤ p)
    (hr : 1 ≤ r) (ho : r%2=0) (hl : (3*r+4)*p ≤ n)
    (hs : s ≤ r+1) (hm : m.boundary ≤ 1)
    (hz : m.boundary=0 ∨ 3*(p:ℝ) ≤ m.z) :
    Common m p n r s 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, r=2*j+2 := ⟨r/2-1,by omega⟩
  have hp' : 1 ≤ p := by omega
  have ha : Room p (2*j+3) n (2*j+3) 0 := (reserve_long hl).fewer (by omega)
  have h₁ := tier_pos m hp' (ha.fewer (by omega : 2*j+1 ≤ 2*j+3)) (show s ≤ 2*(2*j+3) by omega)
  have h₂ := tier_pos m hp' ha (show s ≤ 2*(2*j+3) by omega)
  have hh := mul_le_of_le_one_left (mul_pos h₁ h₂).le
    (show 1-(p:ℝ)/(8*n) ≤ 1 from sub_le_self _ (by positivity))
  have he := even_order m hp (by omega : 1 ≤ 2*j+3)
    (by omega : 2*j+1 ≤ 2*j+3) ha hs hm hz
  unfold Common
  apply le_trans hh
  rw [add_zero,one_mul]
  exact sub_nonneg.mp he

theorem loaded_even (hp : 4 ≤ c.p) (hl : LongWord c)
    (he : slotsAt c%2=0) (hz : 0 ≤ z)
    (hu : (c.atWeight z hz).model.boundary=0 ∨ 3*(c.p:ℝ) ≤ z) :
    scale 1 c.k < c.gap z := by
  obtain ⟨hr,hs,ht⟩ := slot_range c
  have hm := loaded_even_common (c.atWeight z hz).model hp (c.hk.trans hr) he
    (n:=usable c) hl (by omega : orderAt c ≤ slotsAt c+1) (boundary_range c hz).1 hu
  exact (target_flat (by omega : orderAt c ≤ c.k+1)).trans_lt
    (word_diagonal c hz hp hl hm)

end Patterns.Weighted.AxisFlow
