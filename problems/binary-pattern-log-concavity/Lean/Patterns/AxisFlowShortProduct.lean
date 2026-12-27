import Patterns.AxisFlowSlabRow

/-!
# A uniform product bound on the shorter lengths

The length cutoff uses only the score. All four
pairs of boundary choices satisfy the same estimate,
so their nonnegative combination does as well.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ} {M : ℕ} {Z : ℝ} {c : Axis.Center}

def ShortWord (c : Center) : Prop := 4*usable c ≤ 3*(c.k+1)*c.p

theorem strip_of_short (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hn : ShortWord c)
    (hr : slotsAt c = r+2) (hs : orderAt c = s+1)
    (ha : r ≤ a ∧ a ≤ r+1) (hb : r+1 ≤ b ∧ b ≤ r+2) :
    Strip c.p c.k s (usable c) a b := by
  obtain ⟨h₁,h₂,h₃⟩ := slot_range c
  exact ⟨hp,hk,by omega,by omega,by omega,by omega,by omega,by omega,hn⟩

theorem short_product (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hn : ShortWord c) (hz : 0 ≤ z) :
    dimerScale c.p c.k*(c.row z (c.k-1)*c.row z (c.k+1)) ≤
    pairCeiling c.p c.k z*c.row z c.k^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := slot_range c
  let r := slotsAt c-2
  let s := orderAt c-1
  have hr : slotsAt c = r+2 := by unfold r; omega
  have hs : orderAt c = s+1 := by unfold s; omega
  have st := fun {a b : ℕ} (ha : r ≤ a ∧ a ≤ r+1) (hb : r+1 ≤ b ∧ b ≤ r+2) =>
    (strip_of_short hp hk hn hr hs ha hb).slab_prod hz (le_rfl : c.k ≤ c.k)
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

end Patterns.Weighted.AxisFlow
