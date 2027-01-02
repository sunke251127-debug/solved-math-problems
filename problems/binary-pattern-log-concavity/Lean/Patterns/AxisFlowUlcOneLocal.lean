import Patterns.AxisFlowUlcConcave

/-!
# The adjacent comparison for the increasing residual length

Increasing the number of hits by one adds a free position when
the width is one. The two log-concave factors have product cost one,
which is absorbed by the unchanged dimer multiplicities.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem unit_hit_cost (hq : 2 ≤ q) (hm : q+1 ≤ n) : hitCost q n 1 := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hq
  rw [hitCost,ha,hb,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem one_product (hq : 2 ≤ q) (hm : q+1 ≤ n) (b s t : ℕ) :
    (oneFree s t*onePay b s (q+2) (n+1) t) *
      (oneFree s (t+2)*onePay b s (q-2) (n-1) (t+2)) ≤
        1*(oneFree s (t+1)*onePay b s q n (t+1))^2 := by
  rw [one_mul,mul_pow,mul_mul_mul_comm]
  exact mul_le_mul (one_free_adj s t) (one_pay_adj hq hm b s t)
    (mul_nonneg (one_pay_nn _ _ _ _ _) (one_pay_nn _ _ _ _ _)) (sq_nonneg _)

theorem one_line_local (hb : b ≤ 1) (hi : 1 ≤ i) (hz : 0 < hitLine 1 b s n r (i+1)) :
    hitLocal i (r-i)
      (hitLine 1 b s n r (i-1)) (hitLine 1 b s n r i) (hitLine 1 b s n r (i+1)) := by
  have hr := (one_line_room hb hz).1
  rcases (line_nn 1 b s n r (i-1)).eq_or_lt with hl|hl
  · rw [hitLocal,← hl,zero_mul,mul_zero]
    positivity
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (one_line_room hb hl).2
  rw [one_count hb (by omega : 2*(i-1) ≤ r) ht,
    one_count hb (by omega : 2*i ≤ r) (by omega : n+i=s+r+(t+1)),
    one_count hb hr (by omega : n+(i+1)=s+r+(t+2)),
    show r-(i-1)=r-i+1 by omega,show r-2*(i-1)=r-2*i+2 by omega,
    show r-(i+1)=r-i-1 by omega,show r-2*(i+1)=r-2*i-2 by omega]
  have hq : 2 ≤ r-2*i := by omega
  have hm : r-2*i+1 ≤ r-i := by omega
  exact hit_combine hi hq (by omega : r-i=r-2*i+i)
    (unit_hit_cost hq hm) (one_product hq hm b s t)

end Patterns.Weighted.AxisFlow
