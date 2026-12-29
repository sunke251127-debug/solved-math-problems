import Patterns.AxisFlowHighCriterion

/-!
# Returning from the common order to adjacent orders

The ratio argument only needs positivity of the
rows and room for the extra step. It applies
independently of the width of the original model.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem high_quotient (m : Model Z) (hp : 1 ≤ p)
    (hl : (3*(i+1)+4)*p ≤ n) (hs : s+1 ≤ i+2)
    (he : freeMean (tier m p n (i+2) 0) (s+1) * (1+x) <
      freeMean (tier m p n i 0) s * (1+y))
    (hf : tier m p n i 0 (s+1)*tier m p n (i+2) 0 (s+1) ≤
      (1+x)*tier m p n (i+1) 0 (s+1)^2) :
    ((s:ℝ)+2)*(row m p s n i 0*row m p (s+2) n (i+2) 0) <
      ((s:ℝ)+1)*(1+y)*row m p (s+1) n (i+1) 0^2 := by
  have ha : Room p (i+2) n (i+2) 0 := (reserve_long hl).fewer (by omega)
  have h₀ := tier_pos m hp (ha.fewer (by omega : i ≤ i+2)) (show s ≤ 2*(i+2) by omega)
  have h₁ := tier_pos m hp (ha.fewer (by omega : i ≤ i+2)) (show s+1 ≤ 2*(i+2) by omega)
  have h₂ := tier_pos m hp ha (show s+1 ≤ 2*(i+2) by omega)
  have h₃ := tier_pos m hp ha (show s+2 ≤ 2*(i+2) by omega)
  have h₄ := tier_pos m hp (ha.fewer (by omega : i+1 ≤ i+2))
    (show s+1 ≤ 2*(i+2) by omega)
  have ht := mul_lt_mul_of_pos_right he (sq_pos_of_pos h₄)
  have hu : 0 < freeMean (tier m p n (i+2) 0) (s+1) :=
    div_pos (mul_pos (by positivity : 0 < ((s+1:ℕ):ℝ)+1) h₃) h₂
  rw [mul_assoc (freeMean (tier m p n (i+2) 0) (s+1))] at ht
  have hh := (mul_le_mul_of_nonneg_left hf hu.le).trans_lt ht
  have hv := mul_lt_mul_of_pos_right hh h₀
  have hm := congrArg (· * (tier m p n i 0 (s+1)*tier m p n i 0 s)) (mean_mul h₂)
  have hn := congrArg (· * ((1+y)*tier m p n (i+1) 0 (s+1)^2)) (mean_mul h₀)
  apply lt_of_mul_lt_mul_right _ h₁.le
  simp only [firstMoment,tier,Nat.cast_add,Nat.cast_one] at hv hm hn ⊢
  linarith only [hv,hm,hn]

end Patterns.Weighted.AxisFlow
