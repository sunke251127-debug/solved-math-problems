import Patterns.ResNested

/-! At activity zero every chain with at least one extra pattern reduces to its first one,
including arbitrary gaps between thresholds. -/

noncomputable section
namespace Patterns.Nested.Chain
variable (p : Chain)

private theorem zero_step (u : Bool) (l n k : ℕ) :
    p.A u (l+1) 0 (n+1) k - p.A u (l+1) 0 n k = p.B u (l+1) 0 n k -
      (if p.width 0 ≤ n then p.B u (l+1) 0 (n-p.width 0) k else 0) := by
  rw [A_succ, Finset.sum_range_succ']
  simp [band, sub_eq_add_neg]

theorem zero_sides (u : Bool) (l n k : ℕ) :
    p.A u (l+1) 0 n k = p.A u 1 0 n k ∧ p.B u (l+1) 0 n k = p.B u 1 0 n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => simp only [A_init, B_init, and_self]
    | succ n =>
      constructor
      · have h := p.zero_step u l n k
        rw [(ih n (by omega) k).1, (ih n (by omega) k).2,
          (ih (n-p.width 0) (by omega) k).2] at h
        linarith only [h.trans (p.zero_step u 0 n k).symm]
      · cases k with
        | zero => rw [B_zero, B_zero]
        | succ k => rw [B_succ, B_succ, (ih n (by omega) k).1, (ih n (by omega) (k+1)).2]

theorem zero_count (base u : Bool) (l n k : ℕ) :
    p.count base u (l+1) 0 n k = p.count base u 1 0 n k := by
  cases n with
  | zero => rfl
  | succ n =>
    by_cases hb : base = u
    · subst base
      cases u with
      | false => rw [count_up, count_up, (p.zero_sides false l n (k-1)).1,
          (p.zero_sides false l n k).2]
      | true => rw [count_down, count_down, (p.zero_sides true l n k).1,
          (p.zero_sides true l n (k+1)).2]
    · have hb' : base = !u := by cases base <;> cases u <;> simp_all
      rw [hb',count_opposite,count_opposite,(p.zero_sides u l n k).1,(p.zero_sides u l n k).2]

theorem zero_gap (base u : Bool) (l : ℕ) (useDegree : Bool) (n k : ℕ) :
    p.gap base u (l+1) 0 useDegree n k = p.gap base u 1 0 useDegree n k := by
  simp only [gap,p.zero_count base u l]

end Patterns.Nested.Chain
