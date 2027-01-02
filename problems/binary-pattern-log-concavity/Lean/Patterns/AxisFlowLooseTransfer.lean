import Patterns.AxisFlowLooseFull

/-!
# Two transfers from the upper row

When the lower row has ordinary tiles, transfer
one upper dimer and bound the multiplicity change
separately. At widths four and five a direct
fifth power bound is sufficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem loose_full_piece (hp : 2 ≤ p) (hk : k ≤ 2*(i+1)) :
    5*((k:ℝ)*p)^2*(piece p s 0 i (t+p+2)*piece p (s+2) 0 (i+1) t) ≤
      144*(piece p (s+1) 1 i (t+p)*piece p (s+1) 1 i (t+p)) := by
  have he (j : ℕ) : placements 0 j = 1 := by simp [placements]
  have hf : placements 1 i = (i:ℝ)+1 := by
    rw [placements,Nat.add_comm,Nat.choose_succ_self_right]
    push_cast
    rfl
  simp only [piece,he,hf,one_mul]
  have hk' : (k:ℝ) ≤ 2*(i+1) := by exact_mod_cast hk
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2
  have hh := mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg (p:ℝ))
    (mul_nonneg (boxes_nn p s 0 (t+p+2)) (boxes_nn p (s+2) 0 t)))
  linarith! only [hh,mul_le_mul_of_nonneg_left (loose_boxes hp s t) (sq_nonneg ((i:ℝ)+1))]

theorem loose_transfer (hp : 4 ≤ p) (hi : i ≤ j) (hv : v ≤ t) (hs : q ≤ s+3)
    (hd : d*(p-2) ≤ t) (hw : w ≤ q) (hq : q ≤ 3*d) :
    piece p s (q+1) i (t+p)*piece p (s+2) w (j+1) v ≤
    400*(piece p (s+1) q (i+1) t*piece p (s+1) (w+1) j (v+p)) := by
  let x := (q:ℝ)/(t+1)
  have hx : 0 ≤ x := by unfold x; positivity
  have hm : (1+x)^p ≤ 125 := by
    rcases le_or_gt 6 p with hu|hu
    · have he : (p:ℝ)*x ≤ 9/2 := by
        unfold x
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        have ht : 2*p*q ≤ 9*(t+1) := by
          have hf := Nat.mul_le_mul_right d (show 6*p ≤ 9*(p-2) by omega)
          nlinarith only [Nat.mul_le_mul_left (2*p) hq,hf,hd]
        have ht' : 2*(p:ℝ)*q ≤ 9*(t+1) := by exact_mod_cast ht
        linarith only [ht']
      apply le_trans (power_upper hx (by omega : 1 ≤ p)
        (by norm_num : (0:ℝ) < 119/128) (by linarith only [he]))
      norm_num
    have hf := (Nat.mul_le_mul_left d (by omega : 2 ≤ p-2)).trans hd
    have ht : 2*(q:ℝ) ≤ 3*(t+1) := by
      exact_mod_cast (show 2*q ≤ 3*(t+1) by omega)
    have he : x ≤ 3/2 := by
      unfold x
      rw [div_le_iff₀ (by positivity)]
      linarith only [ht]
    apply le_trans (pow_le_pow_right₀ (by linarith only [hx] : 1 ≤ 1+x) (show p ≤ 5 by omega))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1:ℝ)) he) 5).trans (by norm_num)
  have ht : (q:ℝ) ≤ x*(t+1) := by
    unfold x
    exact (div_mul_cancel₀ _ (by positivity)).ge
  have h₁ := transfer_boxes (by omega : 1 ≤ p) w hv hs hx ht hm
  have h₂ : placements (q+1) i*placements w (j+1) ≤
      placements q (i+1)*placements (w+1) j := by
    simpa only [mul_comm] using exchange_le hi hw
  have hl := mul_le_mul h₂ h₁
    (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _))
    (mul_pos (placements_pos _ _) (placements_pos _ _)).le
  have hh := mul_nonneg (piece_nn p (s+1) q (i+1) t) (piece_nn p (s+1) (w+1) j (v+p))
  unfold piece at hh ⊢
  linarith only [hl,hh]

end Patterns.Weighted.AxisFlow
