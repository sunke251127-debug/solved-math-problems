import Patterns.PermanentData

/-!
# A strict dichotomy at every remaining score

After clearing the denominators, all marked scores have a
larger descent rate. Every other eligible score in the table
has a smaller one. The two strict inequalities exclude ties.
-/

noncomputable section
namespace Patterns.Weighted.Permanent

variable {P K j k : ℕ} {u v : Bool}

def sign (P K j k : ℕ) (u v : Bool) : Bool :=
  if k < K then true else
    if marked P K k u v then decide (4*den P k u < num P k u v*((j+2)*P^2))
    else decide (num P k u v*((j+2)*P^2) < 4*den P k u)

set_option maxHeartbeats 800000 in
theorem signs :
    verify (sign 5 4 5) = true ∧
    verify (sign 5 5 5) = true ∧
    verify (sign 6 4 5) = true ∧
    verify (sign 6 5 5) = true ∧
    verify (sign 7 4 5) = true ∧
    verify (sign 7 6 7) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem marked_rate (he : verify (sign P K j) = true) (hK : K ≤ k) (hk : k < 15)
    (hm : marked P K k u v = true) :
    4*den P k u < num P k u v*((j+2)*P^2) := by
  have h := checked he hk u v
  rwa [sign,if_neg (not_lt.mpr hK),if_pos hm,decide_eq_true_eq] at h

theorem unmarked_rate (he : verify (sign P K j) = true) (hK : K ≤ k) (hk : k < 15)
    (hm : ¬marked P K k u v = true) :
    num P k u v*((j+2)*P^2) < 4*den P k u := by
  have h := checked he hk u v
  rwa [sign,if_neg (not_lt.mpr hK),if_neg hm,decide_eq_true_eq] at h

end Patterns.Weighted.Permanent
