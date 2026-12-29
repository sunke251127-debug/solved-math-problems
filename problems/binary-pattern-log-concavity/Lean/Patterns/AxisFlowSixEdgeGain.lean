import Patterns.AxisFlowSixEdgeForward

/-!
# A six-step estimate with a sharper first block

Bound the first five steps using the penultimate index.
The extra quadratic term is needed at the smallest score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixEdge

theorem power (ha : 5 ≤ A) (hx : 0 ≤ x) (hy : x ≤ y) (hh : x^2 ≤ A*(y-x)) :
    (26*A+5)*x*(6*x+1) ≤ 6*A*((1+y)^5*(1+x)-1) := by
  have h₁ : 26*x^2+9/2*x ≤ (1+x)^6-1 := by
    rw [← sub_nonneg]
    apply le_trans (show 0 ≤ x*(24+14*x)*(x-1/4)^2 by positivity)
    rw [← sub_nonneg]
    ring_nf
    positivity
  have h₂ : 5*(y-x) ≤ (1+y)^5*(1+x)-(1+x)^6 := by
    have hh' : 5*(y-x) ≤ (1+y)^5-(1+x)^5 := by
      linarith only [pow_le_pow_left₀ hx hy 2,pow_le_pow_left₀ hx hy 3,
        pow_le_pow_left₀ hx hy 4,pow_le_pow_left₀ hx hy 5]
    linarith only [mul_le_mul_of_nonneg_right hh' (show 0 ≤ 1+x by positivity),
      mul_nonneg (sub_nonneg.mpr hy) hx]
  have hp : 0 ≤ A := by linarith only [ha]
  linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hp,
    mul_le_mul_of_nonneg_right ha hx,hh]

theorem gain (hs : 4 ≤ s) (t : ℕ) :
    (26*((s:ℝ)+1)+5)*((s:ℝ)+1)*(6*((s:ℝ)+1)+((t+6:ℕ):ℝ))*boxes 6 (s+1) 0 t ≤
      6*(s+1:ℝ)*((t+6:ℕ):ℝ)^2*boxes 6 s 1 (t+6) := by
  have hx := five_steps (le_refl (t+5)) (by omega) 6 s
  have hy := five_steps (by omega : t+5+1 ≤ t+6) (by omega) 6 s
  rw [pow_one,show t+5+1=t+6 by omega] at hy
  have hw := (mul_le_mul_of_nonneg_right hx
    (show 0 ≤ 1+((s:ℝ)+1)/((t+6:ℕ):ℝ) by positivity))
  rw [mul_right_comm, mul_comm (boxes 6 (s+1) 0 (t+5))] at hw
  have hu := hw.trans hy
  let x := ((s:ℝ)+1)/((t+6:ℕ):ℝ)
  let y := ((s:ℝ)+1)/((t+5:ℕ):ℝ)
  have hp : x ≤ y := by
    unfold x y
    gcongr
    omega
  have hh : x^2 ≤ ((s:ℝ)+1)*(y-x) := by
    apply le_trans (show x^2 ≤ x*y by rw [sq]; exact mul_le_mul_of_nonneg_left hp (by unfold x; positivity))
    apply le_of_eq
    unfold x y
    push_cast
    field_simp
    ring
  have hv := power (by exact_mod_cast (show 5 ≤ s+1 by omega) : 5 ≤ (s:ℝ)+1)
    (by unfold x; positivity : 0 ≤ x) hp hh
  have he : (26*((s:ℝ)+1)+5)*x*(6*x+1)*boxes 6 (s+1) 0 t ≤
      6*(s+1:ℝ)*(boxes 6 (s+1) 0 (t+6)-boxes 6 (s+1) 0 t) := by
    unfold x y at hv
    unfold x
    linarith only [mul_le_mul_of_nonneg_right hv (boxes_nn 6 (s+1) 0 t),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ (s:ℝ)+1 by positivity)]
  have hm := boxes_cut 6 s 0 (t+6)
  rw [if_pos (by omega : 6 ≤ t+6),Nat.add_sub_cancel] at hm
  rw [hm]
  unfold x at he
  field_simp at he
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (s:ℝ)+1 by positivity)]

end SixEdge

end Patterns.Weighted.AxisFlow
