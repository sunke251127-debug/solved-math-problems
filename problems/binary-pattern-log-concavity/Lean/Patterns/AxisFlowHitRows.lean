import Patterns.AxisFlowHitBound

/-!
# Applying the paired comparison to the original word count

The coefficient is the full hit count from the
tiling expansion. Its boundary term is included
in each of the three rows. The same endpoint
works for all three finite sums.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {P K J p k s n a b i j q w u v t d r M N : ℕ} {c : Center}
  {z x y A B L R X Y : ℝ} {f g F G H : ℕ → ℝ}

def hitCoeff (c : Center) (k i : ℕ) :=
  Space.term c.p (boundary c) (k+degreeShift c) c.n (k+rowShift c) i (offset c)

theorem hit_nn (c : Center) (k i : ℕ) : 0 ≤ hitCoeff c k i :=
  Space.term_nn _ _ _ _ _ _ _

theorem hit_zero (h : k+rowShift c < 2*i) : hitCoeff c k i=0 :=
  Space.term_over h _ _ _ _ _

theorem hit_row (hz : 0 ≤ z) (hk : (k+rowShift c)/2 ≤ N) :
    hitTotal N (weigh z (hitCoeff c k)) = c.row z k :=
  Space.literal c hz k N hk

theorem hit_det (h : HitPairs c.k A B (hitCoeff c (c.k-1)) (hitCoeff c c.k)
    (hitCoeff c (c.k+1))) (hu : HitULC (slotsAt c) (hitCoeff c c.k))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ z) :
    ((c.k:ℝ)+1)*(c.row z (c.k-1)*c.row z (c.k+1)-c.row z c.k^2) ≤
      (A*z+B/4)*c.row z c.k^2 := by
  obtain ⟨hl,hs,_⟩ := slot_range c
  have hk := c.hk
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have ht : ∀ i, slotsAt c < i → hitCoeff c c.k i=0 := by
    intro i hi
    unfold slotsAt at hi
    exact hit_zero (by omega)
  have hh := h.loss ha hb hz hu (by omega) (by unfold slotsAt; omega)
    (hit_nn c c.k) ht (N:=c.k+2) (by unfold slotsAt; omega)
  dsimp only at hh
  rw [hit_row (k:=c.k-1) (c:=c) (N:=c.k+2) hz (by omega),
    hit_row (k:=c.k+1) (c:=c) (N:=c.k+2) hz (by omega),
    hit_row (k:=c.k) (c:=c) (N:=c.k+2) hz (by omega)] at hh
  exact hh

theorem hit_gap (h : HitPairs c.k A B (hitCoeff c (c.k-1)) (hitCoeff c c.k)
    (hitCoeff c (c.k+1))) (hu : HitULC (slotsAt c) (hitCoeff c c.k))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(A*z+B/4) ≤ c.gap z := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hi)
  rw [Center.gap,mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hi.ne')]
  linarith only [hit_det h hu ha hb hz]

end Patterns.Weighted.AxisFlow
