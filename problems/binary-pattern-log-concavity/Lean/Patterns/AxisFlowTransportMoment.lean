import Patterns.AxisFlowTransportEndpoint

/-!
# An exact first moment for free and bounded parts

The correction consists of the number of bounded parts times
the contribution from a single endpoint. This identity also
handles lengths smaller than the width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem boxes_moment (p s q t : ℕ) :
    (t:ℝ)*boxes p s q t =
      ((s:ℝ)+q+1)*prior (boxes p (s+1) q) t -
        ((p:ℝ)*q)*hitLag p (boxes p (s+1) (q-1)) t := by
  induction q generalizing s t with
  | zero =>
    cases t with
    | zero => simp [prior]
    | succ t =>
      have he := trade p s 0 t
      simp only [Nat.cast_zero,Nat.cast_succ,prior,mul_zero,zero_mul,sub_zero,add_zero] at he ⊢
      exact le_antisymm he.2 he.1
  | succ q ih =>
    have he := end_drop_moment (ih (s+1)) p t
    rw [end_drop_boxes,end_drop_prior,end_drop_boxes,end_drop_lag,end_drop_boxes] at he
    rw [he,Nat.cast_succ,Nat.cast_succ,Nat.add_sub_cancel]
    cases q with
    | zero => push_cast; ring
    | succ q =>
      rw [Nat.add_sub_cancel]
      ring

theorem boxes_step_moment (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    ((t:ℝ)+1)*boxes p (s-1) q (t+1) =
      ((s:ℝ)+q)*boxes p s q t-(p:ℝ)*q*hitLag (p-1) (boxes p s (q-1)) t := by
  have he := boxes_moment p (s-1) q (t+1)
  rw [Nat.cast_succ,Nat.cast_sub hs,Nat.cast_one,Nat.sub_add_cancel hs,prior,
    show hitLag p (boxes p s (q-1)) (t+1) = hitLag (p-1) (boxes p s (q-1)) t by
      rw [← Nat.sub_add_cancel hp,lag_succ,prior,Nat.add_sub_cancel]] at he
  linarith only [he]

end Patterns.Weighted.AxisFlow
