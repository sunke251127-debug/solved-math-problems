import Patterns.DimerSignEdge
import Patterns.DimerSignStrict
import Patterns.DimerSignLast
import Patterns.DimerSignFrame

/-!
# The sign pattern at every admissible center

At odd length the coefficient immediately below the top is
strictly positive. At even length the top itself is positive.
These facts include both choices of boundary correction.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {p : Frame} {b : ℕ} {t : ℤ}

theorem Frame.above (p : Frame) (ht : (p.r:ℤ) < t) :
    p.coefficient t = 0 := det_out ht _ _ _

theorem Frame.odd_positive (hr : p.r=2*b+1) : 0 < p.coefficient (2*(b:ℤ)) := by
  have hw := Frame.odd_slack hr
  have hv := p.slack_pos
  rw [Frame.coefficient,show (p.r:ℤ)=2*(b:ℤ)+1 by omega]
  exact odd_strict b (by positivity) p.s (by omega)

theorem Frame.odd_high (hr : p.r=2*b+1) :
    p.coefficient p.r = -(D p.s (p.slack+2) * D (p.s+2) (p.slack-1)) := by
  rw [Frame.coefficient,show (p.r:ℤ)=2*(b:ℤ)+1 by omega]
  exact top_odd (by omega) _ _ (Frame.odd_slack hr)

theorem Frame.odd_negative (hr : p.r=2*b+1) : p.coefficient p.r < 0 := by
  have := p.slack_pos
  rw [Frame.odd_high hr]
  exact neg_neg_of_pos (mul_pos (D_pos _ (by omega)) (D_pos _ (by omega)))

theorem Frame.even_positive (hr : p.r=2*b) : 0 < p.coefficient p.r := by
  rw [Frame.coefficient,show (p.r:ℤ)=2*(b:ℤ) by omega,top_square (by omega) _ _ (Frame.even_slack hr)]
  exact sq_pos_of_pos (D_pos _ (by have := p.slack_pos; omega))

theorem Frame.even_previous (hr : p.r=2*b) (he : p.e=1) :
    0 < p.coefficient ((p.r:ℤ)-1) := by
  have := p.row
  have := p.edge
  have := p.positive
  have := p.slack_pos
  have := Frame.even_slack hr
  rw [Frame.coefficient,show (p.r:ℤ)=2*(b:ℤ) by omega,he,Nat.cast_one]
  exact edge_pos (by omega) (by omega) (by omega)

theorem Frame.lower (p : Frame) (ht : t < p.r) : 0 ≤ p.coefficient t := by
  have hp := p.positive
  by_cases ho : p.r%2=1
  · obtain ⟨d,hd⟩ : ∃ d, p.r=2*d+1 := ⟨p.r/2,by omega⟩
    rw [Frame.coefficient,show (p.r:ℤ)=2*(d:ℤ)+1 by omega]
    exact odd_lower d (by positivity) (by omega) _ _
  rcases lt_or_ge t ((p.r:ℤ)-1) with hu|hu
  · exact below (by omega) hu (by positivity) _ _
  rcases p.edge with he|⟨he,_⟩
  · rw [Frame.coefficient,he,Nat.cast_zero]
    exact plain_lower (by omega) ht _ _
  rw [show t=(p.r:ℤ)-1 by omega]
  exact (Frame.even_previous (show p.r=2*(p.r/2) by omega) he).le

end Patterns.Weighted.DimerSign
