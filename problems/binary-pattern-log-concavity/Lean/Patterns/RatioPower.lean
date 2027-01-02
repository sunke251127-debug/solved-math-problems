import Patterns.RatioSecant

/-!
# A strict quadratic lower bound on powers

The second difference in the exponent is the product of the
one-step spread and the middle power plus its reciprocal.
This argument also keeps strictness when the linear term vanishes.
-/

noncomputable section
namespace Patterns.Weighted.Ratio

variable {r : ℝ}

theorem recurrence (hr : 0 < r) (n : ℕ) :
    spread (r^(n+2)) - spread (r^(n+1)) =
      spread (r^(n+1)) - spread (r^n) + spread r * (spread (r^(n+1)) + 2) := by
  rw [pow_succ,pow_succ]
  unfold spread
  field_simp
  ring

theorem increment (hr : 1 < r) (n : ℕ) :
    (2*((n:ℝ)+1)+1) * spread r < spread (r^(n+2)) - spread (r^(n+1)) := by
  have h (m : ℕ) : 0 < spread r * spread (r^(m+1)) := by
    refine mul_pos (spread_pos hr) (spread_pos ?_)
    rw [pow_succ]
    exact hr.trans_le (le_mul_of_one_le_left (zero_lt_one.trans hr).le (one_le_pow₀ hr.le))
  have hp := zero_lt_one.trans hr
  induction n with
  | zero =>
    have he := recurrence hp 0
    have he' := h 0
    have hz : spread 1 = 0 := by norm_num [spread]
    simp only [pow_zero,pow_one,zero_add,hz] at he he'
    simp only [zero_add,pow_one,Nat.cast_zero]
    linarith only [he,he']
  | succ n ih =>
    rw [Nat.cast_succ,recurrence hp (n+1)]
    linarith only [ih,h (n+1)]

theorem powers (hr : 1 < r) {m : ℕ} (hm : 2 ≤ m) :
    (m:ℝ)^2 * spread r < spread (r^m) := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  clear hm
  induction n with
  | zero =>
    have he := increment hr 0
    simp only [pow_one,zero_add,Nat.cast_zero] at he
    push_cast
    linarith only [he]
  | succ n ih =>
    have he := increment hr (n+1)
    push_cast at he ih ⊢
    linarith only [he,ih]

theorem unit_spread {x : ℝ} (hx : 0 < x) :
    spread (step x 1) = 1/(x*(x+1)) := by
  rw [spread,step]
  field_simp
  ring

end Patterns.Weighted.Ratio
