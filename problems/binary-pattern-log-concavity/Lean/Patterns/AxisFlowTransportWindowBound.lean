import Patterns.AxisFlowTransportWindowEight

/-!
# A uniform bound for the geometric sum at four widths

Use the four one-variable estimates with the backward ratio of
an arbitrary box sequence. The ratio is positive at the last
term because the length is at least p−2.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_geom_bound (hp : 5 ≤ p) (hu : p ≤ 8) (hx : 0 ≤ x) :
    (p:ℝ)*(p-1:ℝ)*(p-2:ℝ)*(1-x)*x^(p-2) ≤
      windowCost p*windowGeometric (p-1) x := by
  rcases (show p=5 ∨ p=6 ∨ p=7 ∨ p=8 by omega) with e|e|e|e <;> subst p
  · have hh := window_five hx
    norm_num [windowCost] at hh ⊢
    exact hh
  · have hh := window_six hx
    norm_num [windowCost] at hh ⊢
    exact hh
  · have hh := window_seven hx
    norm_num [windowCost] at hh ⊢
    exact hh
  · have hh := window_eight hx
    norm_num [windowCost] at hh ⊢
    exact hh

theorem window_ramp_bound (hp : 5 ≤ p) (hu : p ≤ 8)
    (s q : ℕ) (hb : p-1+b=t+1) :
    (p:ℝ)*(p-1:ℝ)*(p-2:ℝ)*(1-boxRatio p s q t)*boxes p s q b ≤
      windowCost p*windowRamp (p-1) (boxes p s q) t := by
  have hp' : 1 ≤ p := by omega
  have hr : 0 < boxRatio p s q t := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ t)
    rw [hv,add_comm 1 v]
    exact (power_base hp' q).ratio_next_pos _ _
  have he := window_geometric hp' s q (by omega : b+(p-2)=t)
  rw [show p-2+1=p-1 by omega] at he
  apply le_of_mul_le_mul_right _ (pow_pos hr (p-2))
  linarith only [mul_le_mul_of_nonneg_right (window_geom_bound hp hu hr.le) (boxes_nn p s q b),
    mul_le_mul_of_nonneg_left he (window_cost_pos p).le]

end Patterns.Weighted.AxisFlow
