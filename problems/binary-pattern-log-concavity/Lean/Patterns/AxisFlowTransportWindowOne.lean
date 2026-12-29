import Patterns.AxisFlowTransportWindowBound

/-!
# The relative loss in one step

The bound is independent of the number of bounded parts and of
the length. The initial steps have zero loss.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_one (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 1 ≤ s) (q t : ℕ) :
    (s:ℝ)*(p-2:ℝ)*(windowShare p (s+1) q t-windowShare p (s+1) q (t+1)) ≤
      windowCost p*windowShare p (s+1) q t := by
  have hp' : 1 ≤ p := by omega
  by_cases hl : p-1 ≤ t+1
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hl
    have hn : 0 ≤ (p:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ p))
    apply le_of_mul_le_mul_right _ (boxes_pos hp' (s+1) (q+1) t)
    rw [mul_assoc (windowCost p),window_ramp_mass hp']
    linarith only [mul_le_mul_of_nonneg_left
        (window_peel_bound (by omega : 2 ≤ p) hs q hb.symm) hn,
      window_ramp_bound hp hu s q hb.symm]
  have h₁ : windowShare p (s+1) q t = 1 := by
    simp [windowShare,hitLag,show ¬p-1 ≤ t by omega]
  have h₂ : windowShare p (s+1) q (t+1) = 1 := by simp [windowShare,hitLag,hl]
  rw [h₁,h₂,sub_self,mul_zero,mul_one]
  exact (window_cost_pos p).le

end Patterns.Weighted.AxisFlow
