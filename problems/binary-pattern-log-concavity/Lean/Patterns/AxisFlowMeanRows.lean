import Patterns.AxisFlowRequiredMean

/-!
# Restoring the two neighboring binomial orders

Once the mean comparison holds, the loss factor at
the enlarged argument is paid for in full. The final
bound now uses the original single-step weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem enough_rows (m : Model Z) (hp : m.p = (p:ℝ)) (h : Reserve p n r s)
    (hb : m.boundary ≤ 1) (hi : r%2=1) (hx : 700 ≤ m.z/m.p^2)
    (hc : 0 ≤ Axis.firstCoeff p r m.z) (hs : s ≤ r+1) (hs' : m.boundary = 0 ∨ s ≤ r)
    (hy : monomers (bare m) r ≤ 8/5*m.p)
    (hl : (3*r+4)*p ≤ n) (he : EnoughMean m p n r s) :
    ((s:ℝ)+1)*(row m p (s-1) n (r-1) 0*row m p (s+1) n (r+1) 0) <
      (s:ℝ)*(1+loss r (m.z/(p:ℝ)^2))*row m p s n r 0^2 := by
  have hh := h.order
  have hp' : 4 ≤ p := le_trans (by decide) h.width
  obtain ⟨i,rfl⟩ : ∃ i, r=i+2 := ⟨r-2,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  have ht := paid_loss m hp h hb hi hx hc hs hs' hy
  have hu := mean_margin (i:=i+1) m hp h hb hl hs he
  have ha : Room p (i+3) n (i+3) 0 := (reserve_long hl).fewer (by omega)
  have hw : 0 < freeMean (tier m p n (i+3) 0) (j+1) := by
    have h₁ := tier_pos m (by omega : 1 ≤ p) ha (show j+1 ≤ 2*(i+3) by omega)
    have h₂ := tier_pos m (by omega : 1 ≤ p) ha (show j+2 ≤ 2*(i+3) by omega)
    unfold freeMean firstMoment
    exact div_pos (mul_pos (by positivity) h₂) h₁
  have hv := mul_le_mul_of_nonneg_left ht hw.le
  have hk := mul_lt_mul_of_pos_right hu (add_pos_of_pos_of_nonneg one_pos (loss_nn m (i+2)))
  rw [Nat.add_sub_cancel] at hk
  rw [mul_comm (1+scaleLoss m (i+2)),← mul_assoc
    (freeMean (tier m p n (i+3) 0) (j+1))] at hv
  have hf := effective_odd m hp' hi hl hs (by omega) h.cost
  rw [show i+2-1=i+1 by omega] at hf ⊢
  have hg := mean_quotient (i:=i+1) m h hl hs (hv.trans_lt hk) hf
  rw [scaleLoss,hp] at hg
  rw [Nat.add_sub_cancel,Nat.cast_succ,show (j:ℝ)+1+1=j+2 by ring]
  exact hg

end Patterns.Weighted.AxisFlow
