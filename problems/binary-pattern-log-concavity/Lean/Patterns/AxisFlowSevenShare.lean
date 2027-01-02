import Patterns.AxisFlowSevenRatio

/-!
# Two uniform lower bounds for the window share

The two time ranges are stable under the simultaneous decrease
of the time and the gate count. Induction consequently controls
both the adjacent ratio and the mass left after the last term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem short_ratio (hs : 1 ≤ s) (hq : q ≤ s) (ht : t ≤ s+q) :
    boxRatio 7 s q t ≤ 51/100 := by
  induction q generalizing t with
  | zero =>
    refine ratio_of_share hs (by norm_num) ?_ (window_share_nn (by decide) hs _ _)
    have he : (t:ℝ) ≤ s+0 := by exact_mod_cast ht
    push_cast at he ⊢
    linarith only [he,Nat.cast_nonneg (α:=ℝ) s]
  | succ q ih =>
    have hh : 93/100 ≤ windowShare 7 s q (t-1) := by
      apply share_of_ratio (x:=51/100) (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ])
      exact ih (by omega) (by omega)
    have he : (t:ℝ) ≤ s+((q+1:ℕ):ℝ) := by exact_mod_cast ht
    have hu : ((q+1:ℕ):ℝ) ≤ s := by exact_mod_cast hq
    apply ratio_of_share (y:=93/100) hs (by norm_num)
    · linarith only [he,hu,Nat.cast_nonneg (α:=ℝ) s]
    rwa [Nat.add_sub_cancel]

theorem short_share (hs : 1 ≤ s) (hq : q ≤ s) (ht : t ≤ s+q) :
    93/100 ≤ windowShare 7 s q t := by
  exact share_of_ratio (x:=51/100) (by norm_num) (by norm_num) (by norm_num [sum_range_succ])
    (short_ratio hs hq ht)

theorem wide_ratio (hs : 1 ≤ s) (hq : q ≤ s) (ht : 4*t ≤ 5*s+4*q) :
    boxRatio 7 s q t ≤ 14/25 := by
  induction q generalizing t with
  | zero =>
    refine ratio_of_share hs (by norm_num) ?_ (window_share_nn (by decide) hs _ _)
    have he : 4*(t:ℝ) ≤ 5*s+4*0 := by exact_mod_cast ht
    push_cast at he ⊢
    linarith only [he,Nat.cast_nonneg (α:=ℝ) s]
  | succ q ih =>
    have hh : 9/10 ≤ windowShare 7 s q (t-1) := by
      apply share_of_ratio (x:=14/25) (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ])
      exact ih (by omega) (by omega)
    have he : 4*(t:ℝ) ≤ 5*s+4*((q+1:ℕ):ℝ) := by exact_mod_cast ht
    have hu : ((q+1:ℕ):ℝ) ≤ s := by exact_mod_cast hq
    apply ratio_of_share (y:=9/10) hs (by norm_num)
    · linarith only [he,hu,Nat.cast_nonneg (α:=ℝ) s]
    rwa [Nat.add_sub_cancel]

theorem wide_share (hs : 1 ≤ s) (hq : q ≤ s) (ht : 4*t ≤ 5*s+4*q) :
    9/10 ≤ windowShare 7 s q t := by
  exact share_of_ratio (x:=14/25) (by norm_num) (by norm_num) (by norm_num [sum_range_succ])
    (wide_ratio hs hq ht)

end Seven

end Patterns.Weighted.AxisFlow
