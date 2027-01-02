import Patterns.RecoveryWays

/-!
# Two elementary ratios cover all remaining lengths

The extra factor b+5 is present for positive middle degree.
We use the smaller lower bound T≥6 when the degree is zero.
After clearing the binomial recurrence both inequalities reduce
to cubic or quartic polynomials in b-5.
-/

noncomputable section
namespace Patterns.Weighted.Recovery

def weight (more : Bool) (b : ℕ) :=
  (b+3)^2*(if more then b+5 else 1)*b*(b-1)

theorem weight_more (b : ℕ) : weight true b = (b+3)^2*(b+5)*b*(b-1) := rfl

theorem weight_flat (b : ℕ) : weight false b = (b+3)^2*b*(b-1) := by
  simp [weight]

theorem next_large {b : ℕ} (hb : 5 ≤ b) :
    (b+4)^2*(b+6)*(b+1)^2 ≤ (b+3)^2*(b+5)*(b-1)*(b+8) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 5+x-1=4+x by omega]
  apply le_of_lt
  apply gap (1204+x*(1792+x*(517+x*(55+2*x)))) (by positivity)
  ring

theorem next_flat {b : ℕ} (hb : 5 ≤ b) :
    (b+4)^2*(b+1)^2 ≤ (b+3)^2*(b-1)*(b+7) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 5+x-1=4+x by omega]
  apply le_of_lt
  apply gap (156+x*(172+x*(35+2*x))) (by positivity)
  ring

theorem next_weight {b T : ℕ} (more : Bool) (hb : 5 ≤ b)
    (ht : (if more then 7 else 6) ≤ T) :
    weight more (b+1)*(b+1) ≤ weight more b*(T+b+1) := by
  cases more
  · change 6 ≤ T at ht
    simp only [weight_flat,Nat.add_sub_cancel]
    calc
      _ = (b+4)^2*(b+1)^2*b := by ring
      _ ≤ (b+3)^2*(b-1)*(b+7)*b := Nat.mul_le_mul_right b (next_flat hb)
      _ = (b+3)^2*b*(b-1)*(b+7) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  change 7 ≤ T at ht
  simp only [weight_more,Nat.add_sub_cancel]
  calc
    _ = (b+4)^2*(b+6)*(b+1)^2*b := by ring
    _ ≤ (b+3)^2*(b+5)*(b-1)*(b+8)*b := Nat.mul_le_mul_right b (next_large hb)
    _ = (b+3)^2*(b+5)*b*(b-1)*(b+8) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem propagate {A B T b : ℕ} {more : Bool} (ht : (if more then 7 else 6) ≤ T)
    (h : A * weight more 5 < B * mass T 5) (hb : 5 ≤ b) :
    A * weight more b < B * mass T b := by
  induction b, hb using Nat.le_induction with
  | base => exact h
  | succ b hb ih =>
    apply cancel_right (d:=b+1)
    calc
      _ = A * (weight more (b+1)*(b+1)) := Nat.mul_assoc _ _ _
      _ ≤ A * (weight more b*(T+b+1)) := Nat.mul_le_mul_left _ (next_weight more hb ht)
      _ = A * weight more b*(T+b+1) := (Nat.mul_assoc _ _ _).symm
      _ < B * mass T b*(T+b+1) := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ = _ := by rw [Nat.mul_assoc B,← mass_step,Nat.mul_assoc B (mass T (b+1))]

end Patterns.Weighted.Recovery
