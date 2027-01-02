import Patterns.AxisFlowSmall

/-!
# One more factor of the remaining length

At five spare letters the second inequality follows from
the first. Beyond five, the stronger growth comparison can
be used as soon as the total index is at least seven.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Recovery

variable {k T b : ℕ}

theorem trial_limit (hk : 3 ≤ k) (hb : 5 ≤ b) (ht : T=2*k ∨ T=2*k+1) :
    (k+1)*allowance k T*(k+3)*(b+3)^2*b*(b-1) < 4*Recovery.mass T b := by
  have he := combined (L:=allowance k T) (W:=ceiling k b) hk (by omega) ht le_rfl
  have hc : ceiling k b = (k+3)*(b+3)^2 := by
    unfold ceiling
    split_ifs <;> first | rfl | omega
  simpa only [hc,Nat.mul_assoc] using he

theorem extra_limit (hk : 3 ≤ k) (hb : 5 ≤ b) (ht : T=2*k ∨ T=2*k+1) :
    (k+1)*allowance k T*(k+3)*(b+3)^2*b*(b-1)*(b+3) < 48*Recovery.mass T b := by
  rcases (by omega : k=3 ∧ T=6 ∨ 7 ≤ T) with ⟨rfl,rfl⟩|hs
  · exact extra_three hb
  let A := (k+1)*allowance k T*(k+3)
  have hi : A*weight true 5 < 48*Recovery.mass T 5 := by
    have hh := trial_limit hk le_rfl ht
    calc
      _ = (A*(5+3)^2*5*(5-1))*10 := by rw [weight_more]; ring
      _ < 4*Recovery.mass T 5*10 := Nat.mul_lt_mul_of_pos_right hh (by decide)
      _ ≤ _ := by omega
  have he := propagate (by change 7 ≤ T; exact hs) hi hb
  rw [weight_more] at he
  calc
    _ ≤ A*(b+3)^2*b*(b-1)*(b+5) := Nat.mul_le_mul_left _ (by omega)
    _ = A*((b+3)^2*(b+5)*b*(b-1)) := by ring
    _ < _ := he

end Patterns.Weighted.AxisFlow
