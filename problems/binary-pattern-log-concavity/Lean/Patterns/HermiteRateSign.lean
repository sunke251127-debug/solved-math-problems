import Patterns.HermiteRateOrigin

/-!
# Parity and the removable singularity

For one parity the loss can never be positive. For the other
the determinant starts at the negative of a factorial product.
The boundary term changes the linear coefficient of the middle
polynomial but leaves that factorial product unchanged.
-/

noncomputable section
namespace Patterns.Weighted.HermiteRate
open Hermite Polynomial

variable {m : ℕ} {a b : ℝ}

theorem initial_plain (r : ℕ) : (plain (2*r+3)).coeff 0 = -deficit r := by
  rw [plain,show 2*r+3-3=2*r by omega,show 2*r+3+3=2*(r+3) by omega]
  simp [coeff_sub,coeff_mul,(singular_plain r).1,Hermite.coeff_zero,half_even,
    show 2*r+3=2*(r+1)+1 by omega,half_odd,deficit,unitMass]

theorem initial (e : Bool) (r : ℕ) : (det e (index e r)).coeff 0 = -deficit r := by
  cases e
  · exact initial_plain r
  change (adjusted (2*r+4)).coeff 0 = _
  rw [adjusted_eq,coeff_add,coeff_X_mul_zero,add_zero,previous_eq,initial_plain]

theorem parity (e : Bool) (hm : 3 ≤ m) :
    0 < (det e m).coeff 0 ∨ ∃ r, m = index e r := by
  cases e
  · rcases Nat.even_or_odd m with ⟨s,hs⟩|⟨s,hs⟩
    · obtain ⟨r,rfl⟩ : ∃ r, m=2*r+4 := ⟨s-2,by omega⟩
      exact .inl (plain_even r)
    exact .inr ⟨s-1,show m=2*(s-1)+3 by omega⟩
  rcases Nat.even_or_odd m with ⟨s,hs⟩|⟨s,hs⟩
  · exact .inr ⟨s-2,show m=2*(s-2)+4 by omega⟩
  obtain ⟨r,rfl⟩ : ∃ r, m=2*r+3 := ⟨s-1,by omega⟩
  exact .inl (adjusted_odd r)

def reduced (e : Bool) (r : ℕ) : ℝ[X] := (middle e (index e r)).divX

theorem factor (e : Bool) (r : ℕ) (a : ℝ) :
    value e a (index e r) = a * (reduced e r).eval a := by
  have hh := X_mul_divX_add (middle e (index e r))
  rw [(singular e r).1,map_zero,add_zero] at hh
  rw [← middle_eval,reduced]
  simpa only [eval_mul,eval_X] using (congrArg (fun p : ℝ[X] => p.eval a) hh).symm

theorem reduced_zero (e : Bool) (r : ℕ) : (reduced e r).eval 0 = linear e r := by
  rw [origin,reduced,coeff_divX]
  exact (singular e r).2.1

theorem reduced_strict (e : Bool) (r : ℕ) (ha : 0 ≤ a) (hb : a < b) :
    (reduced e r).eval a < (reduced e r).eval b := by
  refine eval_strict ?_ ?_ ha hb
  · intro i
    rw [reduced,coeff_divX]
    exact middle_coeff _ _ _
  rw [reduced,coeff_divX]
  exact (singular e r).2.2

theorem reduced_pos (e : Bool) (r : ℕ) (ha : 0 ≤ a) : 0 < (reduced e r).eval a := by
  have hh := linear_pos e r
  rw [← reduced_zero] at hh
  rcases ha.eq_or_lt with rfl|hl
  · exact hh
  exact hh.trans (reduced_strict e r le_rfl hl)

end Patterns.Weighted.HermiteRate
