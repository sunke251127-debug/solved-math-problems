import Patterns.AxisFlowPlacements

/-!
# A bound of 64 when neither dimer count moves

The lower neighbor has q ordinary tiles and the upper
one has w+1. Their slacks are t+2 and v. Keeping both
dimer counts fixed gives central slacks t and v+2.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p q w s k t v i j : ℕ}

def piece (p s q i t : ℕ) := placements q i * boxes p s q t

theorem piece_nn (p s q i t : ℕ) : 0 ≤ piece p s q i t :=
  mul_nonneg (placements_pos q i).le (boxes_nn p s q t)

theorem piece_pos (hp : 1 ≤ p) (s q i t : ℕ) : 0 < piece p s q i t :=
  mul_pos (placements_pos q i) (boxes_pos hp s q t)

theorem piece_core {n a : ℕ} (h : n=a+i*p+s+q+t) :
    Space.core p s n (q+2*i) i a = piece p s q i t := by
  rw [core_boxes (a:=q+2*i) (b:=a) (s:=s) (p:=p) (n:=n) (i:=i) (t:=t) (by rw [show q+2*i-2*i=q by omega]; exact h),
    show q+2*i-i=q+i by omega,show q+2*i-2*i=q by omega]
  <;> rfl

theorem unchanged_mul {b h : ℝ} (hp : 1 ≤ p) (hq : q ≤ s+2)
    (hy : (v:ℝ)+2 ≤ h*(t+1)) (hb : 0 ≤ b)
    (hm : placements q i*placements (w+1) j ≤ b*(placements (q+1) i*placements w j)) :
    piece p s q i (t+2)*piece p (s+2) (w+1) j v ≤
    b*(4*(h^2+h))*(piece p (s+1) (q+1) i t * piece p (s+1) w j (v+2)) := by
  have ht := mul_le_mul hm (fixed_box_product hp hq hy w)
    (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _))
    (mul_nonneg hb (mul_pos (placements_pos _ _) (placements_pos _ _)).le)
  unfold piece
  linarith! only [ht]

theorem unchanged (hp : 1 ≤ p) (hq : q ≤ s+2)
    (h : (q+1 < 3*(w+2) ∧ w+j+1 ≤ q+i+3 ∧ 6 ≤ q+i+1 ∧ v+2 ≤ t+1) ∨
      (j ≤ i ∧ q ≤ w ∧ 2*(v+2) ≤ 7*(t+1))) :
    piece p s q i (t+2)*piece p (s+2) (w+1) j v ≤
    64*(piece p (s+1) (q+1) i t * piece p (s+1) w j (v+2)) := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃⟩
  · have hy : (v:ℝ)+2 ≤ 1*(t+1) := by rw [one_mul]; exact_mod_cast h₄
    have hh := unchanged_mul hp hq hy (by norm_num) (placements_small h₁ h₂ h₃)
    norm_num at hh
    exact hh
  have hy : (v:ℝ)+2 ≤ 7/2*(t+1) := by
    have ht : 2*((v:ℝ)+2) ≤ 7*(t+1) := by exact_mod_cast h₃
    linarith! only [ht]
  have hm := placements_large h₁ h₂
  rw [← one_mul (placements (q+1) i*placements w j)] at hm
  have hh := unchanged_mul hp hq hy (by norm_num) hm
  have hn := mul_nonneg (piece_nn p (s+1) (q+1) i t) (piece_nn p (s+1) w j (v+2))
  linarith! only [hh,hn]

end Patterns.Weighted.AxisFlow
