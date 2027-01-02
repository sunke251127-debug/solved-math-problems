import Patterns.AxisFlowPaid

/-!
# The remaining mean comparison for long rows

The left mean has one fewer slot and one lower order.
The right mean has one additional slot and the central
order. Both are evaluated at zero initial offset.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

def EnoughMean (m : Model Z) (p n r s : ℕ) : Prop :=
  (baseline m (r-1)+baseline m r+1)*((n:ℝ)-3/2*m.p*s) <
    (n:ℝ)*(freeMean (tier m p n (r-1) 0) (s-1)-freeMean (tier m p n (r+1) 0) s)

theorem mean_margin (m : Model Z) (hp : m.p = (p:ℝ)) (h : Reserve p n (i+1) s)
    (hb : m.boundary ≤ 1) (hl : (3*(i+1)+4)*p ≤ n) (hs : s ≤ i+2)
    (he : EnoughMean m p n (i+1) s) :
    freeMean (tier m p n (i+2) 0) s * (1+margin m n i s) <
      freeMean (tier m p n i 0) (s-1) := by
  have hn := h.positive
  have hw : 4 ≤ p := le_trans (by decide) h.width
  have hr : Room p (i+2) n (i+2) 0 := (reserve_long hl).fewer (by omega)
  have hh := tier_upper m hw (by omega : 1 ≤ i+2) le_rfl hr hs
  have hu : 0 ≤ baseline m i+baseline m (i+1)+1 :=
    by linarith only [(baseline_band m hb i).1,(baseline_band m hb (i+1)).1,m.hp]
  have ht := h.remains
  rw [← hp] at ht
  rw [EnoughMean,Nat.add_sub_cancel] at he
  rw [mul_add,mul_one,add_comm,← lt_sub_iff_add_lt,margin,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left he (Nat.cast_pos.mpr hn : 0 < (n:ℝ)),
    mul_le_mul_of_nonneg_right hh (mul_nonneg hu ht)]

theorem mean_quotient (m : Model Z) (h : Reserve p n (i+1) (s+1))
    (hl : (3*(i+1)+4)*p ≤ n) (hs : s+1 ≤ i+2)
    (he : freeMean (tier m p n (i+2) 0) (s+1) * (1+x) <
      freeMean (tier m p n i 0) s * (1+y))
    (hf : tier m p n i 0 (s+1)*tier m p n (i+2) 0 (s+1) ≤
      (1+x)*tier m p n (i+1) 0 (s+1)^2) :
    ((s:ℝ)+2)*(row m p s n i 0*row m p (s+2) n (i+2) 0) <
      ((s:ℝ)+1)*(1+y)*row m p (s+1) n (i+1) 0^2 := by
  have hp : 1 ≤ p := le_trans (by decide) h.width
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
