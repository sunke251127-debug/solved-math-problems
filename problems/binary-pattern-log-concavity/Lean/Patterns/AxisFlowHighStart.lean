import Patterns.AxisFlowHighCenter

/-!
# Initializing the centered bound

With zero slots the consumption is deterministic.
On a one-slot row the same shift estimate covers
every delay and the boundary term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRange.walk_moment (H : HighRange p n r s) (m : Model Z)
    (ha : HighPlace p r (i+1) a) (hh : h ≤ s)
    (ht : ∀ d, HighPlace p r i d → HighMoment m p n r i d h) :
    around (∑ j ∈ range p, tier m p n i (a+j+1)) h (highCenter p n (i+1) a h) ≤
      (highLimit r i+250000)*(p:ℝ)^2*walk m p n i a h := by
  rw [around_sum,walk,mul_sum]
  apply sum_le_sum
  intro j hj
  have hd : a+j+1 ≤ a+p := by have := mem_range.mp hj; omega
  have he := ha.step hd
  exact H.recenter he hh (ht _ he) (high_move_center (by omega : a ≤ a+j+1) hd n i h)

theorem HighRange.moment_zero (H : HighRange p n r s) (m : Model Z)
    (ha : HighPlace p r 0 a) (hh : h ≤ s) : HighMoment m p n r 0 a h := by
  have ht := ha.room H
  have hs := H.upper
  have he := ht.le
  rw [HighMoment,spread,empty_mean m H.p_pos ht (by omega : h ≤ 2*(r+1)),
    empty_mean m H.p_pos ht (by omega : h+1 ≤ 2*(r+1)),Nat.cast_sub he,
    highCenter,highLimit]
  simp <;> linarith

theorem HighRange.moment_one (H : HighRange p n r s) (m : Model Z)
    (ha : HighPlace p r 1 a) (hh : h ≤ s) : HighMoment m p n r 1 a h := by
  have he := ha.drop (Nat.zero_le _)
  have ht := H.walk_moment m ha hh (fun _ hd => H.moment_zero m hd hh)
  have hb := H.recenter he hh (H.moment_zero m he hh)
    (high_move_center le_rfl (Nat.le_add_right a p) n 0 h)
  have hs : highLimit r 0+250000 ≤ highLimit r 1 := by
    have hn : 0 ≤ (30000000000:ℝ)/r := by positivity
    norm_num [highLimit]
    linarith only [hn]
  apply (H.around_iff m ha hh).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    (H.row_pos m ha (hh.trans (Nat.le_succ _))).le)
  rw [expand_one,tier_one,high_around_add,around_scale]
  linarith only [ht,mul_le_mul_of_nonneg_left hb m.hb]

end Patterns.Weighted.AxisFlow
