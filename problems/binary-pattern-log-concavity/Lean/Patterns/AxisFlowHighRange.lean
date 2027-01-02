import Patterns.AxisFlowHighMidpoint

/-!
# Lengths and orders of the long high-weight rows

Use the original slot count r and binomial order
s. Neither is replaced by the starting cutoff.
Their difference is at most one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

structure HighRange (p n r s : ℕ) : Prop where
  width : 18 ≤ p
  slots : 1000000000000000000 ≤ r
  order : 1000000000000000000 ≤ s
  near : r ≤ s+1
  upper : s ≤ r+1
  long : (3*r+4)*p ≤ n

theorem HighRange.hp (h : HighRange p n r s) : 4 ≤ p := le_trans (by decide) h.width
theorem HighRange.p_pos (h : HighRange p n r s) : 1 ≤ p := le_trans (by decide) h.hp
theorem HighRange.r_pos (h : HighRange p n r s) : 1 ≤ r := le_trans (by decide) h.slots
theorem HighRange.s_pos (h : HighRange p n r s) : 3 ≤ s := le_trans (by decide) h.order

theorem HighRange.room (h : HighRange p n r s) (hi : i ≤ r+2) :
    Room p (r+1) n i 0 := (reserve_long h.long).fewer hi

theorem HighRange.positive (h : HighRange p n r s) : 0 < n :=
  room_pos h.p_pos (by omega) (reserve_long h.long)

theorem HighRange.width_real (h : HighRange p n r s) : (18:ℝ) ≤ p := by
  exact_mod_cast h.width

theorem HighRange.order_real (h : HighRange p n r s) : (10:ℝ)^18 ≤ s := by
  have hh : (1000000000000000000:ℝ) ≤ s := by exact_mod_cast h.order
  exact le_trans (by norm_num) hh

theorem HighRange.slots_real (h : HighRange p n r s) : (10:ℝ)^18 ≤ r := by
  have hh : (1000000000000000000:ℝ) ≤ r := by exact_mod_cast h.slots
  exact le_trans (by norm_num) hh

theorem HighRange.count (h : HighRange p n r s) : 3*(p*s) ≤ n := by
  have hh := Nat.mul_le_mul_right p (show 3*s ≤ 3*r+4 by have := h.upper; omega)
  rw [Nat.mul_assoc,Nat.mul_comm s p] at hh
  exact hh.trans h.long

theorem HighRange.load (h : HighRange p n r s) :
    0 < loadFactor p n s ∧ loadFactor p n s ≤ 1/3 := by
  have hp : 0 < p := h.p_pos
  have hs : 0 < s := le_trans (by decide) h.s_pos
  have hn := h.positive
  rw [loadFactor]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by
    linarith only [show 3*((p:ℝ)*s) ≤ n by exact_mod_cast h.count])⟩

end Patterns.Weighted.AxisFlow
