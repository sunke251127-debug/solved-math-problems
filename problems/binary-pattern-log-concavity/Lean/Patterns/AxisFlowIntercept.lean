import Patterns.AxisFlowProducts

/-!
# An explicit reserve in the intercept at zero

The factor coming from the total index is largest in the
odd case. Keeping the exact factor in the remaining length
gives a lower bound which matches the extra slope estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {k b T : ℝ}

theorem odd_ratio (hk : 2 ≤ k) (hb : 4 ≤ b) (ht : T=2*k ∨ T=2*k+1) :
    (k+1)*(T*(T-1)*(b*(b-1))/((T+1)*(T+2)*((b+1)*(b+2)))) ≤
      k*(2*k+1)*(b*(b-1))/((2*k+3)*((b+1)*(b+2))) := by
  have hc : 0 < k := by linarith
  have hd : 0 < b := by linarith
  have he : 0 < T := by rcases ht with rfl|rfl <;> positivity
  have hu : (k+1)*T*(T-1)*(2*k+3) ≤ k*(2*k+1)*(T+1)*(T+2) := by
    rcases ht with rfl|rfl
    · linarith only [show 0 < 8*k*(k+1) by positivity]
    exact le_of_eq (by ring)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 ≤ b-1 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ b*(b-1)*((b+1)*(b+2)) by positivity)]

theorem reserve (hk : 2 ≤ k) (hb : 4 ≤ b) :
    4*k*(k+4)/((k+3)*(b+3)) <
      k-k*(2*k+1)*(b*(b-1))/((2*k+3)*((b+1)*(b+2))) := by
  have hc : 0 < k := by linarith
  have hd : 0 < b := by linarith
  have h : 4*(k+4)*(2*k+3)*(b+1)*(b+2) <
      (k+3)*(b+3)*((2*k+3)*(b+1)*(b+2)-(2*k+1)*b*(b-1)) := by
    obtain ⟨x,hx,rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ k = 2+x :=
      ⟨k-2,sub_nonneg.mpr hk,by ring⟩
    obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ b = 4+y :=
      ⟨b-4,sub_nonneg.mpr hb,by ring⟩
    linarith only [show 0 < 210+y*(372+y*(112+10*y))+
      x*(30+y*(68+y*(20+2*y))+x*(12+4*y)) by positivity]
  have he (v w : ℝ) (hw : 0 < w) : k-v/w=(k*w-v)/w := by
    field_simp
  rw [he _ _ (by positivity),div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h hc]

theorem intercept (hk : 2 ≤ k) (hb : 4 ≤ b) (ht : T=2*k ∨ T=2*k+1) :
    1 + 4*k*(k+4)/((k+3)*(b+3)) <
      (k+1)*(1-T*(T-1)*(b*(b-1))/((T+1)*(T+2)*((b+1)*(b+2)))) := by
  linarith only [odd_ratio hk hb ht,reserve hk hb]

end Patterns.Weighted.AxisFlow
