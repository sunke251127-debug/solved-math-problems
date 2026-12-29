import Patterns.AxisFlowCompactEven

/-!
# Long rows at the two parities

Both estimates use the slot number of the row,
with the original weight in the odd comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ} {x y z u v : ℝ}

theorem compact_room (hp : 4 ≤ p) (hl : (3*i+4)*p ≤ n)
    (hs : s ≤ i+1) : 12*s ≤ n := by
  have := Nat.mul_le_mul_left (3*i+4) hp
  omega

theorem compact_odd_common (m : Model Z) (hp : 4 ≤ p)
    (hi : 1000000000000000000 ≤ i) (ho : i%2=1) (hl : (3*i+4)*p ≤ n)
    (hs : s ≤ i+1) (hu : m.z ≤ 1530650) :
    Common m p n i s (loss i (m.z/(p:ℝ)^2)) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=2*j+1 := ⟨i/2,by omega⟩
  have ha : Room p (2*j+2) n (2*j+2) 0 := (reserve_long hl).fewer (by omega)
  exact compact_odd_margin m hp hi ha hs (compact_room hp hl hs) (half_long hp hl hs) hu

theorem compact_even_common (m : Model Z) (hp : 4 ≤ p) (hw : p ≤ 54)
    (hi : 1000000000000000000 ≤ i) (ho : i%2=0) (hl : (3*i+4)*p ≤ n)
    (hs : s ≤ i+1) (hm : m.boundary ≤ 1) (hz : 1 ≤ m.z) (hu : m.z ≤ 1530650) :
    Common m p n i s (1/((i:ℝ)*(i+2))) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=2*j+2 := ⟨i/2-1,by omega⟩
  have hp' : 1 ≤ p := by omega
  have ha : Room p (2*j+3) n (2*j+3) 0 := (reserve_long hl).fewer (by omega)
  have h₁ := tier_pos m hp' (ha.fewer (by omega : 2*j+1 ≤ 2*j+3)) (show s ≤ 2*(2*j+3) by omega)
  have h₂ := tier_pos m hp' ha (show s ≤ 2*(2*j+3) by omega)
  have hh := mul_le_of_le_one_left (mul_pos h₁ h₂).le
    (show 1-(p:ℝ)/(8*n) ≤ 1 from sub_le_self _ (by positivity))
  exact hh.trans (compact_even_margin m hp hw hi ha hs (compact_room hp hl hs)
    (half_long hp hl hs) hm hz hu)

end Patterns.Weighted.AxisFlow
