import Patterns.AxisFlowLooseCases

/-!
# Summing the weighted comparisons at arbitrary lengths

The same five shifts can be summed at unit
multiplicity. Move the width-dependent cost into
the coefficient of the left-hand product.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem LooseStrip.product (h : LooseStrip p k s a b) (n : ℕ) (hz : 0 ≤ z) (hm : k ≤ M) :
    dimerScale p k/stripCost p*(slab p n s a M z*slab p n (s+2) (b+1) M z) ≤
    pairCeiling p k z*(slab p n (s+1) (a+1) M z*slab p n (s+1) b M z) := by
  have ha := h.hi
  have hb := h.end_le
  unfold slab pairCeiling
  rw [← product_sum]
  apply le_trans _ (price_sum (dimerScale_nn p k) hz
    (weigh_nn hz (part_nn p n (s+1) (a+1))) (weigh_nn hz (part_nn p n (s+1) b))
    (slab_tail _ _ _ _ (by omega : a+1 < 2*(M+1)))
    (slab_tail _ _ _ _ (by omega : b < 2*(M+1))))
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have hh := Moves.raw (h.related n i j) (part_nn _ _ _ _) (part_nn _ _ _ _)
  rw [price_weigh]
  unfold weigh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ z^i*z^j by positivity)]

theorem loose_strip (hp : 4 ≤ c.p) (hk : 1000000000 ≤ c.k)
    (hr : slotsAt c = r+2) (hs : orderAt c = s+1)
    (ha : r ≤ a ∧ a ≤ r+1) (hb : r+1 ≤ b ∧ b ≤ r+2) :
    LooseStrip c.p c.k s a b := by
  obtain ⟨h₁,h₂,h₃⟩ := slot_range c
  exact ⟨hp,hk,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem strip_product (hp : 4 ≤ c.p) (hk : 1000000000 ≤ c.k) (hz : 0 ≤ z) :
    dimerScale c.p c.k/stripCost c.p*(c.row z (c.k-1)*c.row z (c.k+1)) ≤
    pairCeiling c.p c.k z*c.row z c.k^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := slot_range c
  let r := slotsAt c-2
  let s := orderAt c-1
  have hr : slotsAt c = r+2 := by unfold r; omega
  have hs : orderAt c = s+1 := by unfold s; omega
  have st := fun {a b : ℕ} (ha : r ≤ a ∧ a ≤ r+1) (hb : r+1 ≤ b ∧ b ≤ r+2) =>
    (loose_strip hp hk hr hs ha hb).product (usable c) hz (le_rfl : c.k ≤ c.k)
  have h₄ := st (a:=r+1) (b:=r+2) (by omega) (by omega)
  have h₅ := st (a:=r+1) (b:=r+1) (by omega) (by omega)
  have h₆ := st (a:=r) (b:=r+2) (by omega) (by omega)
  have h₇ := st (a:=r) (b:=r+1) (by omega) (by omega)
  unfold slotsAt at hr
  unfold orderAt at hs
  rw [slab_row (r:=r) (s:=s) c hz (c.k-1) c.k (by omega) (by omega) (by omega),
    slab_row (r:=r+2) (s:=s+2) c hz (c.k+1) c.k (by omega) (by omega) (by omega),
    slab_row (r:=r+1) (s:=s+1) c hz c.k c.k (by omega) (by omega) (by omega)]
  exact join_slabs (Nat.cast_nonneg (α:=ℝ) (boundary c)) h₄ h₅ h₆ h₇

theorem loose_product (hp : 6 ≤ c.p) (hk : 1000000000 ≤ c.k) (hz : 0 ≤ z) :
    dimerScale c.p c.k/16*(c.row z (c.k-1)*c.row z (c.k+1)) ≤
    pairCeiling c.p c.k z*c.row z c.k^2 := by
  simpa only [stripCost,if_neg (show c.p ≠ 5 by omega)] using
    strip_product (by omega : 4 ≤ c.p) hk hz

end Patterns.Weighted.AxisFlow
