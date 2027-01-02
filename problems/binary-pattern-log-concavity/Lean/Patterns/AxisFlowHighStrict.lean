import Patterns.AxisFlowHighQuotient

/-!
# A strict comparison conditional on the two means

Apply the common-order loss and restore the
neighboring orders. The strictness comes from
the reserve in the two mean estimates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRow.strict (h : HighRow m p n r s) (he : highMean m p n r s) :
    ((s:ℝ)+1)*(row m p (s-1) n (r-1) 0*row m p (s+1) n (r+1) 0) <
      (s:ℝ)*(1+loss r (m.z/(p:ℝ)^2))*row m p s n r 0^2 := by
  have hr := h.r_pos
  have hs := h.s_pos
  obtain ⟨i,rfl⟩ : ∃ i, r=i+1 := ⟨r-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  have ha : Room p (i+2) n (i+2) 0 := h.room (by omega)
  have hw : 0 < freeMean (tier m p n (i+2) 0) (j+1) := by
    have ht := h.upper
    have h₁ := tier_pos m h.p_pos ha (show j+1 ≤ 2*(i+2) by omega)
    have h₂ := tier_pos m h.p_pos ha (show j+2 ≤ 2*(i+2) by omega)
    unfold freeMean firstMoment
    exact div_pos (mul_pos (by positivity) h₂) h₁
  have hh : 0 ≤ loss (i+1) (m.z/(p:ℝ)^2) := by have := m.hz; unfold loss; positivity
  have hv := mul_le_mul_of_nonneg_left h.loss_paid hw.le
  have hk := mul_lt_mul_of_pos_right (h.absorb he) (add_pos_of_pos_of_nonneg one_pos hh)
  have hf := h.toHighRange.common m h.odd
  simp only [Nat.add_sub_cancel] at hk hf ⊢
  rw [mul_comm (1+loss (i+1) (m.z/(p:ℝ)^2)),← mul_assoc
    (freeMean (tier m p n (i+2) 0) (j+1))] at hv
  have hg := high_quotient (i:=i) m h.p_pos h.long h.upper (hv.trans_lt hk) hf
  rw [Nat.cast_succ,show (j:ℝ)+1+1=j+2 by ring]
  exact hg

end Patterns.Weighted.AxisFlow
