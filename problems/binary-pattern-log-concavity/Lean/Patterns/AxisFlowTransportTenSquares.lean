import Patterns.AxisFlowTransportTenFloor

/-!
# Two length thresholds for width ten

At a difference of one hit the displacement is at most
seven, while the general estimate uses eight per hit.
This gives thresholds nine and sixteen respectively.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 800000 in
theorem ten_single_square (hx : 5 ≤ X) (hy : 9 ≤ Y) :
    2352*(X+1)*(X+3)*(Y+2)*(Y+3) ≤ 11*(Y+1)*tenPoly X Y := by
  obtain ⟨u,hu,rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ Y=9+v := ⟨Y-9,by linarith,by ring⟩
  have he : 0 ≤ 11*(12000*(u-5/2)^2+v*(200*u+1500)*(u-v/2-5)^2) := by positivity
  rw [← sub_nonneg]
  apply le_trans he
  rw [← sub_nonneg,tenPoly,tenCore,tenTail,momentA,momentB,momentC]
  ring_nf
  positivity

set_option maxHeartbeats 800000 in
theorem ten_many_square (hx : 5 ≤ X) (hy : 16 ≤ Y) :
    3072*(X+1)*(X+3)*(Y+2)*(Y+3) ≤ 11*(Y+1)*tenPoly X Y := by
  obtain ⟨u,hu,rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ Y=16+v := ⟨Y-16,by linarith,by ring⟩
  have he : 0 ≤ 11*((3890*u+39000)*(u-7)^2+v*(225*u+2520)*(u-v/2-15)^2) := by positivity
  rw [← sub_nonneg]
  apply le_trans he
  rw [← sub_nonneg,tenPoly,tenCore,tenTail,momentA,momentB,momentC]
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
