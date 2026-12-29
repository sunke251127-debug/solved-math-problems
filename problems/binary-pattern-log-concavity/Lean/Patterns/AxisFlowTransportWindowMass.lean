import Patterns.AxisFlowTransportWindowRamp

/-!
# The mass retained by the window

The triangular weights give the full retained mass. Keeping
one more weight gives a lower bound for the entire window.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_ramp_mass (hp : 1 ≤ p) (s q t : ℕ) :
    windowShare p (s+1) q t*boxes p (s+1) (q+1) t =
      windowRamp (p-1) (boxes p s q) t := by
  rw [window_share_mul hp]
  simp only [window_ramp_sum,Nat.sub_add_cancel hp,Nat.cast_sub hp,
    Nat.cast_one,sub_add_cancel,boxes,gate_eval,hitLag]

theorem window_share_nn (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    0 ≤ windowShare p s q t := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hs
  rw [hm,add_comm 1 m]
  apply nonneg_of_mul_nonneg_left _ (boxes_pos hp (m+1) (q+1) t)
  rw [window_ramp_mass hp,windowRamp]
  exact sum_nonneg fun i _ => mul_nonneg (by positivity) (lag_nn (boxes_nn _ _ _) _ _)

theorem window_ramp_le (p s q t : ℕ) :
    windowRamp p (boxes p s q) t ≤ boxes p (s+1) (q+1) t := by
  have he := window_ramp_sum p s q t p
  rw [sum_range_succ] at he
  have hh : (∑ i ∈ range p, hitLag i (boxes p (s+1) q) t) =
      boxes p (s+1) (q+1) t := by simp only [boxes,gate_eval,hitLag]
  linarith only [he,hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p)
    (lag_nn (boxes_nn p (s+1) q) p t)]

end Patterns.Weighted.AxisFlow
