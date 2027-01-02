import Patterns.AxisFlowPivotFiveDrop

/-!
# Growth of the level in a short window

The extra unit allowed at the final index keeps both adjacent
levels in the same estimate. Three one-step losses cost at most
three tenths, while the two new parts contribute at least nine
tenths each.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

theorem edge_share (ht : 2*t ≤ s+1) (q : ℕ) :
    9/10 ≤ windowShare 5 s q t := by
  have hp : 1 ≤ 5 := by decide
  by_cases hh : 4 ≤ t
  · have hm := window_share_mul hp s q t
    norm_num [hitLag,hh] at hm
    have hu : (11:ℝ)/4 ≤ 1+(s:ℝ)/t := by
      have ht' : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hs' : 7*(t:ℝ) ≤ 4*s := by exact_mod_cast (by omega : 7*t ≤ 4*s)
      field_simp
      linarith only [hs']
    have he := SevenMoment.power (by omega : t-4+4 ≤ t) (by omega) 5 s q
    rw [Nat.sub_add_cancel hh] at he
    have hl : boxes 5 s q t ≤ boxes 5 s (q+1) t := by
      rw [boxes,gate_eval]
      apply le_trans _ (single_le_sum (f:=fun i => if i ≤ t then boxes 5 s q (t-i) else 0)
        (fun i _ => by dsimp only; split; exact boxes_nn _ _ _ _; exact le_rfl)
        (show 0 ∈ range 5 by decide))
      simp
    apply le_of_mul_le_mul_right _ (boxes_pos hp s (q+1) t)
    rw [hm]
    linarith only [he,hl,boxes_nn 5 s q (t-4),mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hu 4) (boxes_nn 5 s q (t-4))]
  norm_num [windowShare,hitLag,hh]

theorem early_level (hs : 1 ≤ s) (ht : 2*(t+2) ≤ s) (q : ℕ) :
    windowLevel 5 (s+1) q t+3/2 ≤ windowLevel 5 (s+1) (q+2) (t+3) := by
  have hp : 1 ≤ 5 := by decide
  have hd (v : ℕ) (hv : v ≤ t+2) :
      10*(q:ℝ)*(windowShare 5 (s+1) q v-windowShare 5 (s+1) q (v+1)) ≤ 1 :=
    early_drop hs (by omega) q
  have h₁ := window_share_gate hp (by omega : q-1 ≤ q) (s+1) t
  have h₂ := window_share_gate hp (by omega : q ≤ q+1) (s+1) (t+3)
  have h₃ := edge_share (by omega : 2*(t+3) ≤ s+1+1) (q+1)
  unfold windowLevel
  push_cast
  linarith only [hd t (by omega),hd (t+1) (by omega),hd (t+2) le_rfl,h₃,
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) q)]

end FiveMoment

end Patterns.Weighted.AxisFlow
