import Patterns.AxisFlowTransportFiveSlotLoss

/-!
# The moments at width five

Record the three weighted lower estimates at successive lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_first (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    (((s:ℝ)+q)*((s:ℝ)+q)-fiveLoss 0 t)*boxes 5 s q t ≤
      ((s:ℝ)+q)*(t+1)*boxes 5 (s-1) q (t+1) :=
  five_weighted (by omega) hq le_rfl (five_slot_first hr) t

theorem five_second (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    (((s:ℝ)+q)*((s:ℝ)+q-1)-fiveLoss (1/2) ((t:ℝ)+1))*boxes 5 (s-1) q (t+1) ≤
      ((s:ℝ)+q)*(t+2)*boxes 5 (s-2) q (t+2) := by
  have he := five_weighted (by omega : 1 ≤ s-1) hq (by norm_num : (0:ℝ) ≤ 1/2) (five_slot_second hr) (t+1)
  rw [show s-1-1=s-2 by omega,Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one,
    Nat.cast_succ,show (t:ℝ)+1+1=t+2 by ring,show (s:ℝ)-1+q=s+q-1 by ring] at he
  exact he

theorem five_third (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    (((s:ℝ)+q)*((s:ℝ)+q-2)-fiveLoss (13/4) ((t:ℝ)+2))*boxes 5 (s-2) q (t+2) ≤
      ((s:ℝ)+q)*(t+3)*boxes 5 (s-3) q (t+3) := by
  have he := five_weighted (by omega : 1 ≤ s-2) hq (by norm_num : (0:ℝ) ≤ 13/4)
    (five_slot_third hs hr) (t+2)
  rw [show s-2-1=s-3 by omega,Nat.cast_sub (by omega : 2 ≤ s)] at he
  push_cast at he
  rw [show (t:ℝ)+2+1=t+3 by ring,show (s:ℝ)-2+q=s+q-2 by ring] at he
  exact he

end Patterns.Weighted.AxisFlow
