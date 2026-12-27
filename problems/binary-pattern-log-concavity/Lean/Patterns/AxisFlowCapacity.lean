import Patterns.AxisFlowOddMargin

/-!
# The long-word length condition supplies the common reserves

The center slot count is r and the largest needed order
is r+1. One more slot of reserve is available for the
rightmost offset comparison in Cassini descent.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Switch

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

theorem reserve_long (hl : (3*i+4)*p ≤ n) :
    Room p (i+1) n (i+2) 0 := by
  unfold Room
  rwa [zero_add,show i+2+2*(i+1)=3*i+4 by omega]

theorem half_long (hp : 4 ≤ p) (hl : (3*i+4)*p ≤ n) (hs : s ≤ i+1) :
    Half p n i 0 s := by
  have ht := Nat.mul_le_mul_left (i+1) hp
  rw [show (3*i+4)*p = 2*(i*p)+(i+1)*p+3*p by ring] at hl
  unfold Half
  omega

theorem fits_long (hp : 55 ≤ p) (hl : (3*i+4)*p ≤ n) (hs : s ≤ i+1) :
    165*s ≤ n := by
  have ht := Nat.mul_le_mul_left (3*i+4) hp
  omega

theorem pay_odd (m : Model Z) (hp : 55 ≤ p) (hi : 279 ≤ i+1)
    (ho : (i+1)%2=1) (hl : (3*(i+1)+4)*p ≤ n)
    (hs : s ≤ i+2) (hu : m.z/(p:ℝ)^2 ≤ 506) :
    (1-(p:ℝ)/(8*n))*(row m p s n i 0 * row m p s n (i+2) 0) ≤
    (1+loss (i+1) (m.z/(p:ℝ)^2)) * row m p s n (i+1) 0 ^ 2 := by
  obtain ⟨j,rfl⟩ : ∃ j, i = 2*j := ⟨i/2,by omega⟩
  have ha : Room p (2*j+2) n (2*j+2) 0 := (reserve_long hl).fewer (by omega)
  exact odd_margin m hp hi ha hs (fits_long hp hl hs)
    (half_long (by omega) hl hs) hu

end Patterns.Weighted.AxisFlow
