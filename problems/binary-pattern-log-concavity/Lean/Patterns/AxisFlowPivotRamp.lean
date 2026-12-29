import Patterns.AxisFlowPivotGeometric
import Patterns.AxisFlowTransportWindowMove

/-!
# Uniform control of the window share in one step

The geometric estimate applies at the adjacent coefficient
ratio. Summing the resulting estimate over a block will
control the shift of length p−2.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WindowSlope

theorem loss_pos (hp : 7 ≤ p) : 0 < 2-4/(p:ℝ) := by
  have hh : 7 ≤ (p:ℝ) := by exact_mod_cast hp
  rw [sub_pos,div_lt_iff₀ (by linarith : 0 < (p:ℝ))]
  linarith

theorem ramp (hp : 7 ≤ p)
    (s q : ℕ) (hb : p-1+b=t+1) :
    (p:ℝ)*(p-1:ℝ)*(p-2:ℝ)*(1-boxRatio p s q t)*boxes p s q b ≤
      (2-4/(p:ℝ))*windowRamp (p-1) (boxes p s q) t := by
  have hp' : 1 ≤ p := by omega
  have hr : 0 < boxRatio p s q t := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ t)
    rw [hv,add_comm 1 v]
    exact (power_base hp' q).ratio_next_pos _ _
  have he := window_geometric hp' s q (by omega : b+(p-2)=t)
  rw [show p-2+1=p-1 by omega] at he
  apply le_of_mul_le_mul_right _ (pow_pos hr (p-2))
  linarith only [mul_le_mul_of_nonneg_right (geometric hp hr.le) (boxes_nn p s q b),
    mul_le_mul_of_nonneg_left he (loss_pos hp).le]

theorem step (hp : 7 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    (s:ℝ)*(p-2:ℝ)*(windowShare p (s+1) q t-windowShare p (s+1) q (t+1)) ≤
      (2-4/(p:ℝ))*windowShare p (s+1) q t := by
  have hp' : 1 ≤ p := by omega
  by_cases hl : p-1 ≤ t+1
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hl
    have hn : 0 ≤ (p:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ p))
    apply le_of_mul_le_mul_right _ (boxes_pos hp' (s+1) (q+1) t)
    rw [mul_assoc ((2-4/(p:ℝ))),window_ramp_mass hp']
    linarith only [mul_le_mul_of_nonneg_left
        (window_peel_bound (by omega : 2 ≤ p) hs q hb.symm) hn,
      ramp hp s q hb.symm]
  have h₁ : windowShare p (s+1) q t = 1 := by
    simp [windowShare,hitLag,show ¬p-1 ≤ t by omega]
  have h₂ : windowShare p (s+1) q (t+1) = 1 := by simp [windowShare,hitLag,hl]
  rw [h₁,h₂,sub_self,mul_zero,mul_one]
  exact (loss_pos hp).le

end WindowSlope

end Patterns.Weighted.AxisFlow
