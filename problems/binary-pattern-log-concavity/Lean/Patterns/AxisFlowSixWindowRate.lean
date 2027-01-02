import Patterns.AxisFlowSixWindowChain

/-!
# Two lower bounds on the previous-hit ratio

The early range permits a loss of t/14. The general moment bound costs 3t/20.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixWindow

theorem lower (hc : 0 ≤ C) (he : 0 ≤ E) (hd : 0 ≤ D)
    (h : ∀ i : ℕ, i ≤ 3 → (C+i*E)*boxes 6 s q (t+i) ≤
      D*((t:ℝ)+((i+1:ℕ):ℝ))*boxes 6 s q (t+(i+1))) :
    num (t:ℝ) C E D ≤ prevRate 6 s q t*den (t:ℝ) D := by
  have h₁ := h 0 (by decide)
  have h₂ := h 1 (by decide)
  have h₃ := h 2 (by decide)
  have h₄ := h 3 (by decide)
  norm_num at h₁ h₂ h₃ h₄
  have hh := chain (Nat.cast_nonneg (α:=ℝ) t) hc he hd h₁ h₂ h₃ h₄
  apply le_of_mul_le_mul_right _ (boxes_pos (by decide : 1 ≤ 6) s q t)
  have hp : 0 ≤ den (t:ℝ) D := by unfold den; positivity
  exact (hh.trans (mul_le_mul_of_nonneg_left (five s q t) hp)).trans_eq (by ring)

theorem global_rate (hq : 1 ≤ q) (hs : q+1 ≤ s) (t : ℕ) :
    num (t:ℝ) (20*((s:ℝ)+q)+17*t+20) 17 20 ≤ prevRate 6 s q t*den (t:ℝ) 20 := by
  apply lower (by positivity) (by norm_num) (by norm_num)
  intro i hi
  have hl : 1 ≤ s := by omega
  have ha : 3*(q:ℝ) ≤ 20*(3/20)*s := by
    linarith only [show (q:ℝ)+1 ≤ s by exact_mod_cast hs]
  have he := SixMoment.trade hl hq ha (t+i)
  have hb := boxes_next 6 (s-1) q (t+i)
  rw [Nat.sub_add_cancel hl] at hb
  rw [← Nat.add_assoc t i 1]
  push_cast at he ⊢
  linarith only [he,congrArg (fun u => ((t:ℝ)+i+1)*u) hb]

theorem early_rate (hq : 1 ≤ q) (hs : q+1 ≤ s) (ht : t+4 ≤ s+q) :
    num (t:ℝ) (14*((s:ℝ)+q)+13*t+14) 13 14 ≤ prevRate 6 s q t*den (t:ℝ) 14 := by
  apply lower (by positivity) (by norm_num) (by norm_num)
  intro i hi
  have hl : 1 ≤ s := by omega
  have hh := short_level hq hs (by omega : t+i+1 ≤ s+q)
  have he := mul_le_mul_of_nonneg_right hh (boxes_nn 6 s q (t+i))
  rw [window_level_mul (by decide) hl] at he
  have hb := boxes_next 6 (s-1) q (t+i)
  rw [Nat.sub_add_cancel hl] at hb
  rw [← Nat.add_assoc t i 1]
  push_cast at he ⊢
  linarith only [he,congrArg (fun u => ((t:ℝ)+i+1)*u) hb]

theorem rate (early : Bool) (hq : 1 ≤ q) (hs : q+1 ≤ s) (ht : early → t+4 ≤ s+q) :
    SixCheck.top early ((s:ℝ)+q) t ≤
      prevRate 6 s q t*(SixCheck.bottom early t*(((t:ℝ)+1)*(t+2))) := by
  cases early
  · have h := global_rate hq hs t
    simp only [SixCheck.top,SixCheck.bottom,SixCheck.fiveNum,SixCheck.scale,
      Bool.false_eq_true,if_false,num,den] at h ⊢
    linarith only [h]
  have h := early_rate hq hs (ht rfl)
  simp only [SixCheck.top,SixCheck.bottom,SixCheck.fiveNum,SixCheck.scale,
    if_true,num,den] at h ⊢
  linarith only [h]

end SixWindow

end Patterns.Weighted.AxisFlow
