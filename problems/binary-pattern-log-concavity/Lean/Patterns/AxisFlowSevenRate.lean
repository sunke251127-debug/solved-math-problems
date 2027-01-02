import Patterns.AxisFlowSevenChain

/-!
# Lower bounds on the rate from five adjacent ratios

For large times use the global endpoint estimate. At shorter
times each window retains at least nine tenths of its mass.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem lower (hc : 0 ≤ C) (he : 0 ≤ E) (hd : 0 ≤ D)
    (h : ∀ i : ℕ, i ≤ 4 → (C+i*E)*boxes 7 s q (t+i) ≤
      D*((t:ℝ)+((i+1:ℕ):ℝ))*boxes 7 s q (t+(i+1))) :
    sixNum (t:ℝ) C E D ≤ prevRate 7 s q t*sixDen (t:ℝ) D := by
  have h₁ := h 0 (by decide)
  have h₂ := h 1 (by decide)
  have h₃ := h 2 (by decide)
  have h₄ := h 3 (by decide)
  have h₅ := h 4 (by decide)
  norm_num at h₁ h₂ h₃ h₄ h₅
  have hh := chain (Nat.cast_nonneg (α:=ℝ) t) hc he hd h₁ h₂ h₃ h₄ h₅
  apply le_of_mul_le_mul_right _ (boxes_pos (by decide : 1 ≤ 7) s q t)
  have hp : 0 ≤ sixDen (t:ℝ) D := by unfold sixDen; positivity
  exact (hh.trans (mul_le_mul_of_nonneg_left (six s q t) hp)).trans_eq (by ring)

theorem global_rate (hq : 1 ≤ q) (hs : q+1 ≤ s) (t : ℕ) :
    sixNum (t:ℝ) (8*((s:ℝ)+q)+7*t+8) 7 8 ≤ prevRate 7 s q t*sixDen (t:ℝ) 8 := by
  apply lower (by positivity) (by norm_num) (by norm_num)
  intro i hi
  have hl : 1 ≤ s := by omega
  have ha : (q:ℝ) ≤ 8*(1/8)*s := by
    linarith only [show (q:ℝ)+1 ≤ s by exact_mod_cast hs]
  have he := SevenMoment.trade (by decide : 7 ≤ 7) hl hq ha (t+i)
  have hb := boxes_next 7 (s-1) q (t+i)
  rw [Nat.sub_add_cancel hl] at hb
  rw [← Nat.add_assoc t i 1]
  push_cast at he ⊢
  linarith only [he,congrArg (fun u => ((t:ℝ)+i+1)*u) hb]

theorem wide_rate (hq : 1 ≤ q) (hs : q+1 ≤ s) (ht : 8*(t+5) ≤ 9*(s+q)) :
    sixNum (t:ℝ) (19*((s:ℝ)+q)+20*t+21) 20 20 ≤ prevRate 7 s q t*sixDen (t:ℝ) 20 := by
  apply lower (by positivity) (by norm_num) (by norm_num)
  intro i hi
  have hl : 1 ≤ s := by omega
  have hh : 19*((s:ℝ)+q)+1 ≤ 20*windowLevel 7 s q (t+i) := by
    have he := wide_share hl (by omega : q-1 ≤ s) (by omega : 4*(t+i) ≤ 5*s+4*(q-1))
    unfold windowLevel
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) q),
      show (q:ℝ)+1 ≤ s by exact_mod_cast hs]
  have he := mul_le_mul_of_nonneg_right hh (boxes_nn 7 s q (t+i))
  rw [mul_assoc (20:ℝ),window_level_mul (by decide) hl] at he
  have hb := boxes_next 7 (s-1) q (t+i)
  rw [Nat.sub_add_cancel hl] at hb
  rw [← Nat.add_assoc t i 1]
  push_cast at he ⊢
  linarith only [he,congrArg (fun u => ((t:ℝ)+i+1)*u) hb]

end Seven

end Patterns.Weighted.AxisFlow
