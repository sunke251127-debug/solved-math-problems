import PulseGaps

/-! A parity dichotomy for every pair interaction. For even n
the interaction is a multiple of 26. For odd n it is odd. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

theorem U_odd (n : ℕ) : U n%2=1 := by
  induction n using Nat.twoStepInduction with
  | zero | one => decide
  | more j p q => rw [U_step];omega

theorem F_parity (n : ℕ) : (n%2=0 → F n%26=0) ∧ (n%2=1 → F n%2=1) := by
  induction n using Nat.twoStepInduction with
  | zero | one => decide
  | more j p q => rw [F_step];omega

theorem pair_even (z : n%2=0) : impact n a b%26=0 := by
  have q := (F_parity (n-2*max a b)).1 (by omega)
  rw [impact,Int.mul_emod,q,mul_zero]
  decide

theorem pair_odd (z : n%2=1) (u : 2*a<n) (v : 2*b<n) : impact n a b%2=1 := by
  have q := (F_parity (n-2*max a b)).2 (by omega)
  rw [impact,pow_two,Int.mul_emod,Int.mul_emod (U _) (U _),U_odd,q]
  decide

def leastGap (n r : ℕ) : ℤ := if n%2=0 then 416 else if r=3 then 24 else 16

theorem leastGap_pos (n r : ℕ) : 0<leastGap n r := by
  unfold leastGap
  split_ifs <;> decide

theorem two_lower {r : ℕ} (u : 2*a<n) (v : 2*b<n)
    {x y : ℤ} (p : x=4 ∨ x= -4 ∨ x=6 ∨ x= -6)
    (q : y=4 ∨ y= -4 ∨ y=6 ∨ y= -6)
    (e : n%2=1 → r=3 → (x=4 ∨ x= -4) → (y=4 ∨ y= -4) → False) :
    leastGap n r ≤ |-(x*(y*impact n a b))| := by
  have i := impact_pos u v
  have j : n%2=0 → impact n a b%26=0 := fun t => pair_even t
  rw [abs_neg,le_abs]
  unfold leastGap
  rcases p with rfl|rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl|rfl <;>
    split_ifs <;> first | omega | exact (e (by omega) (by omega) (by decide) (by decide)).elim

theorem three_lower (x : a≠b) (y : a≠c) (z : b≠c)
    (u : 2*a<n) (v : 2*b<n) (w : 2*c<n)
    {p q t : ℤ} (h : p=4 ∨ p= -4) (i : q=4 ∨ q= -4) (j : t=4 ∨ t= -4)
    (r : ℕ) :
    leastGap n r ≤ |-(p*(q*impact n a b+t*impact n a c))| := by
  have l := impact_pos u v
  have m := impact_pos u w
  have k := impact_ne x y z u v w
  have e : n%2=0 → impact n a b%26=0 ∧ impact n a c%26=0 :=
    fun s => ⟨pair_even s,pair_even s⟩
  have f : n%2=1 → impact n a b%2=1 ∧ impact n a c%2=1 :=
    fun s => ⟨pair_odd s u v,pair_odd s u w⟩
  rw [abs_neg,le_abs]
  unfold leastGap
  rcases h with rfl|rfl <;> rcases i with rfl|rfl <;> rcases j with rfl|rfl <;>
    split_ifs <;> omega

end Hex.Honey.Radial