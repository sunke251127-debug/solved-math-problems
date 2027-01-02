import Patterns.AxisFlowCompactCommon

/-!
# The unmarked boundary needs no allowance

When the order exceeds the score, the boundary
vanishes. The Cassini comparison has the favorable
sign even with the extra length reserve.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {Z : ℝ} {m : Model Z} {p R n r i j a b c s d : ℕ} {x y z u v : ℝ}

theorem deep_unmarked (m : Model Z) (hp : 1 ≤ p)
    (hr : 1 ≤ r) (ho : r%2=0) (hl : (3*r+4)*max p 4 ≤ n)
    (hs : s ≤ r+1) (hm : m.boundary=0) :
    Common m p n r s 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, r=2*j+2 := ⟨r/2-1,by omega⟩
  have hp' : 1 ≤ p := by omega
  have ha : DeepRoom p (2*j+3) n (2*j+3) 0 := (deep_reserve (p:=p) hl).fewer (by omega)
  have h₁ := deep_pos m hp' (ha.fewer (by omega : 2*j+1 ≤ 2*j+3)) (show s ≤ 2*(2*j+3) by omega)
  have h₂ := deep_pos m hp' ha (show s ≤ 2*(2*j+3) by omega)
  have hh := mul_le_of_le_one_left (mul_pos h₁ h₂).le
    (show 1-(p:ℝ)/(8*n) ≤ 1 from sub_le_self _ (by positivity))
  have he := deep_no_boundary m hp (by omega : 1 ≤ 2*j+3)
    (by omega : 2*j+1 ≤ 2*j+3) ha hs hm
  unfold Common
  apply le_trans hh
  rw [add_zero,one_mul]
  exact sub_nonneg.mp he

end Patterns.Weighted.AxisFlow
