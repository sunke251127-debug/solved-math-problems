import Patterns.AxisFlowPivotPaceMixed

/-!
# Averaging the two mixed terms

The two orders of adjacent slot counts have different residual
lengths. At a common upper bound on their mean the sum still has the
required length saving.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_mix_equal (t : ℕ) : fiveMix t t+fiveMix t t ≤ 2-8/((t:ℝ)+4) := by
  rw [fiveMix]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem five_mix_next (t : ℕ) : fiveMix t (t+1)+fiveMix (t+1) t ≤ 2-8/((t:ℝ)+5) := by
  rw [fiveMix,fiveMix,Nat.cast_succ]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem five_mix_mean (h : t ≤ v+1) (h' : v ≤ t+1) (hm : (t:ℝ)+v ≤ 2*L) :
    fiveMix t v+fiveMix v t ≤ 2-8/(L+5) := by
  rcases (show t=v ∨ v=t+1 ∨ t=v+1 by omega) with rfl|rfl|rfl
  · apply (five_mix_equal _).trans
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (by linarith only [hm])) _
  · apply (five_mix_next _).trans
    rw [Nat.cast_succ] at hm
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (by linarith only [hm])) _
  rw [add_comm]
  apply (five_mix_next _).trans
  rw [Nat.cast_succ] at hm
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (by linarith only [hm])) _

theorem five_mix_price (hk : k ≤ s) (hc : 0 < fiveCredit k L)
    (h : t ≤ v+1) (h' : v ≤ t+1) (hm : (t:ℝ)+v ≤ 2*L) :
    fivePace s^3*(fiveMix t v+fiveMix v t) ≤ 2-fiveCredit k L := by
  have hl : 0 ≤ L := by
    linarith only [hm,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) v]
  have he : fiveCredit k L=7/(L+16)-2/((k:ℝ)+1) := by
    rw [fiveCredit] at hc ⊢
    exact max_eq_right (le_of_not_gt fun h => hc.ne' (max_eq_left h.le))
  have ha := five_mix_mean h h' hm
  have hb := ha.trans (sub_le_self _ (by positivity))
  have hn := add_nonneg (five_mix_nn t v) (five_mix_nn v t)
  have hx : 7/(L+16) ≤ 8/(L+5) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hl]
  have hy : 2/((s:ℝ)+1) ≤ 2/((k:ℝ)+1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  rw [he,show 2/((k:ℝ)+1)=2*(1/((k:ℝ)+1)) by ring]
  rw [show 2/((s:ℝ)+1)=2*(1/((s:ℝ)+1)) by ring,
    show 2/((k:ℝ)+1)=2*(1/((k:ℝ)+1)) by ring] at hy
  linarith only [ha,hx,hy,mul_le_mul_of_nonneg_right (five_pace_cube s) hn,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 1/((s:ℝ)+1) by positivity)]

end Patterns.Weighted.AxisFlow
