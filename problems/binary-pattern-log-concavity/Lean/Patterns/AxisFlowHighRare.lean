import Patterns.AxisFlowHighWalk

/-!
# A small single-step fraction in every even row

The upper bound for an odd row and the weight
of the dimer branch give a uniform estimate.
No lower bound on the intermediate index is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRange.keeps_third (H : HighRange p n r s) (m : Model Z)
    (ha : HighPlace p r i (a+p)) (hh : h ≤ s) :
    tier m p n i a h ≤ 3*tier m p n i (a+p) h := by
  have hv := H.row_pos m (ha.earlier (Nat.le_add_right _ _)) (hh.trans (Nat.le_succ _))
  linarith only [H.kept m ha le_rfl hh,mul_le_mul_of_nonneg_right H.load.2 hv.le]

theorem HighRow.weight_limit (H : HighRow m p n r s) :
    (r:ℝ)^2*(p:ℝ)^2 ≤ 20000*m.z := by
  have hp : 0 < p := H.p_pos
  have hh := H.limit
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hh
  exact hh

theorem HighRow.rare (H : HighRow m p n r s) (ha : HighPlace p r (i+2) a)
    (hi : i%2=0) (hh : h ≤ s) :
    (r:ℝ)*walk m p n (i+1) a h ≤ 100000*tier m p n (i+2) a h := by
  obtain ⟨j,rfl⟩ : ∃ j, i=2*j := ⟨i/2,by omega⟩
  have ht := ha.1
  have hr := H.slots
  have hj : (j:ℝ)+2 ≤ r := by exact_mod_cast (show j+2 ≤ r by omega)
  have hw := (H.walk_bounds m ha hh).2
  have ho := H.odd_upper (ha.drop (Nat.le_succ (2*j+1))) hh
  have h₁ := H.row_pos m (ha.drop (by omega : 2*j ≤ 2*j+2)) (hh.trans (Nat.le_succ _))
  have h₂ := H.row_pos m ha.pair (hh.trans (Nat.le_succ _))
  have h₃ := H.row_pos m ha (hh.trans (Nat.le_succ _))
  have hl : walk m p n (2*j+1) a h ≤ (r:ℝ)*(p:ℝ)^2*tier m p n (2*j) a h := by
    linarith only [hw,mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg p),
      mul_le_mul_of_nonneg_right hj (mul_nonneg (sq_nonneg (p:ℝ)) h₁.le)]
  have hc := H.keeps_third m ha.pair hh
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ (r:ℝ)^2*(p:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right H.weight_limit h₂.le,H.jump m ha hh,h₃]

end Patterns.Weighted.AxisFlow
