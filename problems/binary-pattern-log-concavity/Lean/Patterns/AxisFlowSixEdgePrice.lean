import Patterns.AxisFlowSixEdgeValid

/-!
# The price at the reverse edge

The score may be increased to twice the upper index.
The gate count may be increased to twice the separation.
Both comparisons go in the same direction after clearing
the positive denominators.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixEdge

theorem score_mono (hk : X ≤ Y) (hx : 0 ≤ X) (hj : 0 ≤ A) (hu : A ≤ X+1) :
    (X+1)*(X+2-A)*(Y+2) ≤ (Y+1)*(Y+2-A)*(X+2) := by
  have ht : (X+2-A)*(Y+2) ≤ (Y+2-A)*(X+2) := by
    linarith only [mul_le_mul_of_nonneg_right hk hj]
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ X+1 by positivity),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ (Y+2-A)*(X+2) from
      mul_nonneg (by linarith only [hu,hk]) (by positivity))]

theorem gate_mono (hs : 0 ≤ X) (hj : 0 ≤ A) (hu : 0 ≤ U) (hd : U ≤ D) :
    U*(X+U)^2*(A+D) ≤ D*(X+D)^2*(A+U) := by
  have hh := mul_le_mul
    (show U*(A+D) ≤ D*(A+U) by linarith only [mul_le_mul_of_nonneg_right hd hj])
    (pow_le_pow_left₀ (by positivity) (show X+U ≤ X+D by linarith only [hd]) 2)
    (sq_nonneg _) (mul_nonneg (hu.trans hd) (by positivity))
  linarith only [hh]

set_option maxHeartbeats 1700000 in
theorem price (hd : 1 ≤ d) (hk : 4 ≤ k) (hs : k ≤ s) (hj : j ≤ k+1)
    (hl : k ≤ 2*(d+j)) (hr : 2*(d+j) ≤ k+2) (hu : u ≤ 2*d) :
    ((k:ℝ)+1)*u*((s:ℝ)+u)^2 ≤
      SlotDelay.charge k j*(d:ℝ)^2*((j:ℝ)+u)*((26*((s:ℝ)+1)+5)*((s:ℝ)+1)) := by
  let R : ℝ := 2*((d:ℝ)+j)
  let M : ℝ := (26*((s:ℝ)+1)+5)*((s:ℝ)+1)
  have hm : 0 ≤ M := by unfold M; positivity
  have hn : 0 ≤ R := by unfold R; positivity
  have hh : (j:ℝ) ≤ k+1 := by exact_mod_cast hj
  have hx : 0 < (k:ℝ)+2-j := by linarith only [hh]
  have hy : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have he := valid hd (by omega : 2 ≤ d+j) (hk.trans hs) (by omega)
  have he' : 54*(R+1)*((s:ℝ)+2*d)^2*(R+2-j) ≤ 4*M*(R+2)*d*((j:ℝ)+2*d) := by
    unfold M R
    unfold test at he
    linarith only [he]
  have hs' := score_mono (by unfold R; exact_mod_cast hl : (k:ℝ) ≤ R)
    (Nat.cast_nonneg _) (Nat.cast_nonneg (α:=ℝ) j) hh
  have ht : 54*((k:ℝ)+1)*((s:ℝ)+2*d)^2*((k:ℝ)+2-j) ≤
      4*M*((k:ℝ)+2)*d*((j:ℝ)+2*d) := by
    apply le_of_mul_le_mul_right _ (show 0 < R+2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hs' (sq_nonneg ((s:ℝ)+2*d)),
      mul_le_mul_of_nonneg_right he' (show 0 ≤ (k:ℝ)+2 by positivity)]
  have hg := gate_mono (Nat.cast_nonneg (α:=ℝ) s) (Nat.cast_nonneg (α:=ℝ) j)
    (Nat.cast_nonneg (α:=ℝ) u) (by exact_mod_cast hu : (u:ℝ) ≤ 2*d)
  apply le_of_mul_le_mul_right _ hx
  apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+2*d by positivity)
  change _ ≤ SlotDelay.charge k j*(d:ℝ)^2*((j:ℝ)+u)*M*((k:ℝ)+2-j)*((j:ℝ)+2*d)
  linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ ((k:ℝ)+1)*((k:ℝ)+2-j) by positivity),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (d:ℝ)*(j+u:ℝ) by positivity),
    congrArg (fun a : ℝ => a*(d:ℝ)^2*((j:ℝ)+u)*M*(j+2*d:ℝ)) (SlotDelay.charge_eq hj)]

end SixEdge

end Patterns.Weighted.AxisFlow
