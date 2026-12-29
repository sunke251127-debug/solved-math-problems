import Patterns.AxisFlowTransportRateFloor

/-!
# Two choices of constants for the reverse direction

A uniform multiple of the squared width suffices without an additive term.
For the smaller widths the fixed additive term covers the linear slot cost.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def ReverseRate (p : ℕ) (A B : ℝ) : Prop :=
  200 ≤ A*(p:ℝ)^2 ∨ 1 ≤ A ∧ 2000 ≤ B

theorem ReverseRate.scalar (he : ReverseRate p A B) (hp : 5 ≤ p) (hb : 0 ≤ B) (hq : q+1 ≤ k) :
    9*((k:ℝ)+1)^2+75*((q:ℝ)+2)*(k+1) ≤
      13/30*(A*(p:ℝ)^2)*((k:ℝ)+1)^2+B*((q:ℝ)+1)*(q+2) := by
  have hk : (q:ℝ)+2 ≤ (k:ℝ)+1 := by exact_mod_cast (show q+2 ≤ k+1 by omega)
  rcases he with ha|⟨ha,hh⟩
  · linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ((k:ℝ)+1)),
      mul_le_mul_of_nonneg_right hk (show 0 ≤ (k:ℝ)+1 by positivity),
      sq_nonneg ((k:ℝ)+1),show 0 ≤ B*((q:ℝ)+1)*(q+2) by positivity]
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hv : 25 ≤ A*(p:ℝ)^2 := by
    linarith only [mul_le_mul ha (pow_le_pow_left₀ (by norm_num) hp' 2) (by norm_num) (by linarith : 0 ≤ A)]
  have hd : 1000*((q:ℝ)+2)^2 ≤ B*((q:ℝ)+1)*(q+2) := by
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ ((q:ℝ)+1)*(q+2) by positivity),
      sq_nonneg (q:ℝ),Nat.cast_nonneg (α:=ℝ) q]
  linarith only [hd,mul_le_mul_of_nonneg_right hv (sq_nonneg ((k:ℝ)+1)),
    sq_nonneg (3*((k:ℝ)+1)-80*((q:ℝ)+2)),sq_nonneg ((k:ℝ)+1)]

end Patterns.Weighted.AxisFlow
