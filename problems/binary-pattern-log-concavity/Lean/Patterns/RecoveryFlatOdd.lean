import Patterns.RecoveryFlat

/-!
# The larger total of the two row indices

When T is odd the upper estimate for the left coefficient
increases by k-1. The right side of the comparison grows faster,
apart from one small pair handled explicitly.
-/

noncomputable section
namespace Patterns.Weighted.Recovery

variable {k b T L W : ℕ}

theorem odd_bound (hk : 3 ≤ k) (hb : 2 ≤ b) :
    (k+1)*(line k+(k-1))*ceiling k b*b*(b-1) < 4*mass (2*k+1) b := by
  by_cases h : 4 ≤ k ∨ 3 ≤ b
  · let u := (2*k+3)*(2*k+b+1)
    have hu : 0 < u := by unfold u; positivity
    have hh : (k+1)*line k*ceiling k b*b*(b-1) < 4*mass (2*k) b := flat_bound hk hb
    have he := Nat.mul_le_mul_left ((k+1)*ceiling k b*b*(b-1)) (odd_factor hk hb h)
    apply cancel_right (d:=(2*k+1)^2)
    calc
      _ = (k+1)*ceiling k b*b*(b-1)*((line k+(k-1))*(2*k+1)^2) := by ring
      _ ≤ (k+1)*ceiling k b*b*(b-1)*(line k*u) := he
      _ = (k+1)*line k*ceiling k b*b*(b-1)*u := by ring
      _ < 4*mass (2*k) b*u := Nat.mul_lt_mul_of_pos_right hh hu
      _ = 4*(u*mass (2*k) b) := by ring
      _ = _ := by unfold u; rw [← mass_right]; ring
  rw [show k=3 by omega,show b=2 by omega]
  decide

def allowance (k T : ℕ) := if T=2*k then line k else line k+(k-1)

theorem combined (hk : 3 ≤ k) (hb : 2 ≤ b) (ht : T=2*k ∨ T=2*k+1)
    (he : L*W ≤ allowance k T*ceiling k b) :
    (k+1)*L*W*b*(b-1) < 4*mass T b := by
  have h : (k+1)*allowance k T*ceiling k b*b*(b-1) < 4*mass T b := by
    rcases ht with h|h
    · rw [allowance,if_pos h,h]
      exact flat_bound hk hb
    rw [allowance,if_neg (by omega),h]
    exact odd_bound hk hb
  apply lt_of_le_of_lt _ h
  rw [Nat.mul_assoc (k+1) L W,Nat.mul_assoc (k+1) (allowance k T)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))

end Patterns.Weighted.Recovery
