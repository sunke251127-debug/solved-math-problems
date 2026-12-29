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

theorem deep_odd_common (m : Model Z) (hp : 1 ≤ p)
    (hi : 1000000000000000000 ≤ i) (ho : i%2=1) (hl : (3*i+4)*max p 4 ≤ n)
    (hs : s ≤ i+1) (hu : m.z ≤ 1530650) :
    Common m p n i s (loss i (m.z/(p:ℝ)^2)) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=2*j+1 := ⟨i/2,by omega⟩
  have ha : DeepRoom p (2*j+2) n (2*j+2) 0 := (deep_reserve (p:=p) hl).fewer (by omega)
  exact deep_odd_margin m hp hi ha hs (compact_room (le_max_right p 4) hl hs) (deep_half (p:=p) hl hs) hu

theorem compact_odd_common (m : Model Z) (hp : 4 ≤ p)
    (hi : 1000000000000000000 ≤ i) (ho : i%2=1) (hl : (3*i+4)*p ≤ n)
    (hs : s ≤ i+1) (hu : m.z ≤ 1530650) :
    Common m p n i s (loss i (m.z/(p:ℝ)^2)) :=
  deep_odd_common m (by omega) hi ho (by rwa [max_eq_left hp]) hs hu

theorem deep_even_common (m : Model Z) (hp : 1 ≤ p) (hw : p ≤ 54)
    (hi : 1000000000000000000 ≤ i) (ho : i%2=0) (hl : (3*i+4)*max p 4 ≤ n)
    (hs : s ≤ i+1) (hm : m.boundary ≤ 1) (hz : 1 ≤ m.z) (hu : m.z ≤ 1530650) :
    Common m p n i s (1/((i:ℝ)*(i+2))) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=2*j+2 := ⟨i/2-1,by omega⟩
  have hp' : 1 ≤ p := by omega
  have ha : DeepRoom p (2*j+3) n (2*j+3) 0 := (deep_reserve (p:=p) hl).fewer (by omega)
  have h₁ := deep_pos m hp' (ha.fewer (by omega : 2*j+1 ≤ 2*j+3)) (show s ≤ 2*(2*j+3) by omega)
  have h₂ := deep_pos m hp' ha (show s ≤ 2*(2*j+3) by omega)
  have hh := mul_le_of_le_one_left (mul_pos h₁ h₂).le
    (show 1-(p:ℝ)/(8*n) ≤ 1 from sub_le_self _ (by positivity))
  exact hh.trans (deep_even_margin m hp hw hi ha hs (compact_room (le_max_right p 4) hl hs)
    (deep_half (p:=p) hl hs) hm hz hu)

theorem compact_even_common (m : Model Z) (hp : 4 ≤ p) (hw : p ≤ 54)
    (hi : 1000000000000000000 ≤ i) (ho : i%2=0) (hl : (3*i+4)*p ≤ n)
    (hs : s ≤ i+1) (hm : m.boundary ≤ 1) (hz : 1 ≤ m.z) (hu : m.z ≤ 1530650) :
    Common m p n i s (1/((i:ℝ)*(i+2))) :=
  deep_even_common m (by omega) hw hi ho (by rwa [max_eq_left hp]) hs hm hz hu

end Patterns.Weighted.AxisFlow
