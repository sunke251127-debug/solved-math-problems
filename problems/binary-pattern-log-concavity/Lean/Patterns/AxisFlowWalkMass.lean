import Patterns.AxisFlowExactShift

/-!
# Mass bounds for the ordinary branch

These inequalities apply at each step, including
the initial step where an additional boundary choice
may also be present.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

theorem walk_limits {R : ℕ} (m : Model Z) (hp : 1 ≤ p)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) :
    (p:ℝ)*tier m p n i (a+p) s ≤ walk m p n i a s ∧
      walk m p n i a s ≤ (p:ℝ)*tier m p n i a s := by
  have h₁ (t : ℕ) (ht : t ∈ range p) :
      tier m p n i (a+p) s ≤ tier m p n i (a+t+1) s :=
    tier_decreasing m hp (ha.step le_rfl) hs (by have := mem_range.mp ht; omega)
  have h₂ (t : ℕ) (ht : t ∈ range p) :
      tier m p n i (a+t+1) s ≤ tier m p n i a s :=
    tier_decreasing m hp (ha.step (by have := mem_range.mp ht; omega)) hs (by omega)
  constructor
  · simpa only [walk,sum_const,card_range,nsmul_eq_mul] using sum_le_sum h₁
  simpa only [walk,sum_const,card_range,nsmul_eq_mul] using sum_le_sum h₂

theorem LongRange.walk_pos (h : LongRange p n r s) (m : Model Z) (hi : i ≤ r) :
    0 < walk m p n i 0 s := by
  have hp : 1 ≤ p := le_trans (by decide) h.hp
  have hw := (walk_limits m hp (h.room_all (by omega : i+1 ≤ r+2)) h.order_le).1
  rw [zero_add] at hw
  exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hp)
    (h.room_pos m (by omega) le_rfl (by omega))) hw

def distance (m : Model Z) (p n i s : ℕ) :=
  ∑ t ∈ range p, ((t:ℝ)+1)*tier m p n i (t+1) s

theorem sum_distance (p : ℕ) : (∑ t ∈ range p, ((t:ℝ)+1)) = (p:ℝ)*(p+1)/2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem LongRange.distance_lower (h : LongRange p n r s) (m : Model Z) (hi : i ≤ r) :
    (1-4/3*loadFactor p n s)*(((p:ℝ)+1)/2)*walk m p n i 0 s ≤ distance m p n i s := by
  have hh := (walk_limits m (le_trans (by decide) h.hp)
    (h.room_all (by omega : i+1 ≤ r+2)) h.order_le).2
  have hw : 0 ≤ 1-4/3*loadFactor p n s := by linarith only [h.small]
  have ht (t : ℕ) (ht : t ∈ range p) :=
    mul_le_mul_of_nonneg_left (h.keeps m hi (mem_range.mp ht : t+1 ≤ p))
      (show 0 ≤ (t:ℝ)+1 by positivity)
  have hu := sum_le_sum ht
  rw [← sum_mul,sum_distance] at hu
  unfold distance
  linarith only [hu,mul_le_mul_of_nonneg_left hh
    (mul_nonneg hw (show 0 ≤ (p:ℝ)+1 by positivity))]

end Patterns.Weighted.AxisFlow
