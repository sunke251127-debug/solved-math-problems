import Patterns.AxisFlowTailList

/-!
# Moving a dimer when there are no ordinary tiles

A weaker constant in the comparison removes
the restriction on length. The first two terms
of a power bound control both sides of the
difference of the two unrestricted counts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem loose_cost (ha : 0 ≤ A) (_hb : 0 ≤ B) (hx : 0 < X) (hy : 0 ≤ y)
    (hl : X^2*L ≤ S^2*B) (he : y*X=(p:ℝ)*S) (hg : (1+y/2)^2*A ≤ B) :
    20*(p:ℝ)^2*(L*A) ≤ 144*(B-A)^2 := by
  have ht : y*A ≤ B-A := by linarith only [hg,mul_nonneg (sq_nonneg y) ha]
  have hu : y^2*A ≤ 4*(B-A) := by linarith only [hg,mul_nonneg hy ha]
  have hf : y^2*A*B ≤ 5*(B-A)^2 := by
    linarith only [pow_le_pow_left₀ (mul_nonneg hy ha) ht 2,
      mul_le_mul_of_nonneg_right hu ((mul_nonneg hy ha).trans ht)]
  have hh := mul_le_mul_of_nonneg_left hl (mul_nonneg (sq_nonneg (p:ℝ)) ha)
  have hm : (p:ℝ)^2*S^2 = y^2*X^2 := by rw [← mul_pow,← mul_pow,he]
  have hr := congrArg (fun g : ℝ => g*A*B) hm
  dsimp only at hr
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
  linarith only [hh,hr,mul_le_mul_of_nonneg_left hf (sq_nonneg X),
    mul_nonneg (sq_nonneg X) (sq_nonneg (B-A))]

theorem loose_boxes (hp : 2 ≤ p) (s t : ℕ) :
    20*(p:ℝ)^2*(boxes p s 0 (t+p+2)*boxes p (s+2) 0 t) ≤
      144*boxes p (s+1) 1 (t+p)^2 := by
  have hn : 0 < p := by omega
  let y := (p:ℝ)*(((s:ℝ)+2)/(t+p))
  have hy : 0 ≤ y := by unfold y; positivity
  have he : y*((t:ℝ)+p)=(p:ℝ)*(s+2) := by unfold y; field_simp
  rw [boxes_cut p (s+1) 0,if_pos (by omega : p ≤ t+p),Nat.add_sub_cancel]
  refine loose_cost (boxes_nn _ _ _ _) (boxes_nn _ _ _ _) (by positivity) hy ?_ he ?_
  · have hl := (double_trade p s 0 (t+p)).2
    rw [Nat.cast_add,Nat.cast_zero] at hl
    linarith! only [hl,
      mul_nonneg (show 0 ≤ 3*((t:ℝ)+p)+2 by positivity) (boxes_nn p s 0 (t+p+2)),
      mul_nonneg (show 0 ≤ (s:ℝ)+2 by positivity) (boxes_nn p (s+2) 0 (t+p))]
  have hh := growth_power hy (by decide : 1 ≤ 2) hp
  rw [Nat.cast_ofNat,show y/p=((s:ℝ)+2)/(t+p) by unfold y; field_simp] at hh
  have hu := box_power (s:=s+2) p 0 (by omega : 0 < t+p) (le_rfl : t+p ≤ t+p)
  push_cast at hu
  exact (mul_le_mul_of_nonneg_right hh (boxes_nn _ _ _ _)).trans hu

end Patterns.Weighted.AxisFlow
