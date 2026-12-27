import Patterns.DimerSignFrame
import Patterns.DimerSignTerms
import Patterns.DimerSignSlacks
import Patterns.DimerSignRate

/-!
# Leading middle term and neighboring product

An odd tiling length gives a leading middle coefficient times
a polynomial of degree one in the boundary multiplier. Cancel
the common central binomial before taking the rate.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {p : Frame} {b : ℕ}

def Frame.topRate (p : Frame) (b : ℕ) :=
  upperRate p.k ((p.s:ℝ)+1) b p.slack p.e

theorem Frame.middle_term (hr : p.r=2*b+1) :
    p.mid b = D (p.s+1) p.slack *
      ((b:ℝ)+1+p.e*((p.s:ℝ)+1+p.slack+1)/((p.slack:ℝ)+1)) := by
  rw [Frame.mid,show (p.r:ℤ)=2*(b:ℤ)+1 by omega,
    middle_odd (by omega) (Frame.odd_slack hr),ahead _ (by have := p.slack_pos; omega)]
  push_cast
  ring

theorem Frame.middle_pos (hr : p.r=2*b+1) : 0 < p.mid b := by
  have hv : 0 ≤ p.slack := by have := p.slack_pos; omega
  have hw : 0 ≤ (p.slack:ℝ) := by exact_mod_cast hv
  rw [Frame.middle_term hr]
  exact mul_pos (D_pos _ hv) (by positivity)

theorem evaluate_rate {k S b w e M : ℝ} (hM : 0 < M) (hS : 0 < S)
    (hb : 0 ≤ b) (hw : 0 ≤ w) (he : 0 ≤ e) :
    (k+1) * ((M*(S*(S+w+1)/((w+1)*(w+2)))) * (M*(w/(S+1)))) /
        (M*(b+1+e*(S+w+1)/(w+1)))^2 = upperRate k S b w e := by
  rw [upperRate]
  field_simp
  <;> ring

theorem Frame.rate_eq (hr : p.r=2*b+1) :
    ((p.k:ℝ)+1) * (D p.s (p.slack+2) * D (p.s+2) (p.slack-1)) /
      (p.mid b)^2 = p.topRate b := by
  have hv : 0 ≤ p.slack := by have := p.slack_pos; omega
  rw [Frame.middle_term hr,left_two p.s hv,upper_shift (p.s+1),Frame.topRate,
    Nat.cast_add,Nat.cast_one]
  exact evaluate_rate (D_pos _ hv) (by positivity) (by positivity)
    (by exact_mod_cast hv) (by positivity)

theorem Frame.rate_bound (hr : p.r=2*b+1) :
    p.topRate b ≤ 4/((p.k:ℝ)+1)+8/((p.m:ℝ)+4) := by
  have h₁ := p.row.1
  have h₂ := p.degree.2
  have h₃ := p.slack_pos
  apply upper_rate
  · exact_mod_cast p.hk
  · positivity
  · exact_mod_cast h₂
  · exact_mod_cast (show p.k ≤ 2*b+1 by omega)
  · positivity
  · exact_mod_cast (show 0 ≤ p.slack by omega)
  · positivity
  exact_mod_cast p.slack_bound

end Patterns.Weighted.DimerSign
