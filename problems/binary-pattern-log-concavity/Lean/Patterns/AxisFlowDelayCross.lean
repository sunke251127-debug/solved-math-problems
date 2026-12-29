import Patterns.AxisFlowDelayThird

/-!
# One quarter of the excess slot count

The three-gate displacement reduces the remaining factor
in the reverse comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

theorem rate (hp : 5 ≤ p) (hk : 4 ≤ k) (hs : k ≤ s)
    (hv : (p-2)*d+1+t ≤ v) (hu : u ≤ s+1) :
    scoreLift s*scoreRate p (s-1) (u-1) v ≤
      (1+(spare q u d:ℝ)/(k+1:ℝ))^2*scoreRate p s q t := by
  have hp' : 1 ≤ p := by omega
  apply (score_lift_rate hp' (by omega) (by omega : u-1 ≤ s) v).trans
  let a := spare q u d
  have ht : u-1 ≤ q+a+gates d := by unfold a spare; omega
  have hh := score_rate_gates hp' s (u-1) (q+a+gates d-(u-1)) v
  rw [Nat.add_sub_of_le ht] at hh
  apply hh.trans
  apply (score_rate_falls hp' s (q+a+gates d) hv).trans
  apply (triple hp (by omega) (q+a) t d).trans
  have hx := score_rate_square hp' hs (le_refl t) (Nat.le_add_right q a)
  rwa [Nat.cast_add,add_sub_cancel_left] at hx

theorem factor (hl : 0 < L) (hh : 4*x+X ≤ Y) :
    1+x/L ≤ (1+(Y-X)/(8*L))^2 := by
  field_simp
  linarith only [sq_nonneg (Y-X),mul_le_mul_of_nonneg_right hh hl.le]

theorem cross (hx : 0 < X) (hl : 0 < L) (hd : 0 ≤ D)
    (hu : 0 ≤ U) (hy : U ≤ Y) (hc : 0 ≤ C) (he : C ≤ L)
    (ht : C*U ≤ D*Y) (ha : x=0 ∨ C+x ≤ D) (hn : 0 ≤ x)
    (hs : 4*x+X ≤ Y) (hh : B ≤ (1+x/L)^2*A) (hr : 0 ≤ A) :
    C*(U*B) ≤ upperFactor X Y (8*L)*(X*A*D) := by
  have h₁ := spare_fraction hl he hu hy hd ht ha hn
  have h₂ := factor hl hs
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (mul_nonneg hd (hu.trans hy))
  rw [upperFactor,show Y/X*(1+(Y-X)/(8*L))^2*(X*A*D)=D*Y*(1+(Y-X)/(8*L))^2*A by
    field_simp]
  linarith only [mul_le_mul_of_nonneg_right h₃ hr,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hc hu)]

end SlotDelay

end Patterns.Weighted.AxisFlow
