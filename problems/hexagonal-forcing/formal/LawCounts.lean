import Straight

/-! Two specializations of the full polynomial. The recurrences
are equalities in the natural numbers, without truncated division. -/
namespace Hex.Honey.Charge
open Polynomial

theorem map_Q {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (r n : ℕ) (z : R) : f (Q r n z)=Q r n (f z) := by
  have h : f (after r z n).a=(after r (f z) n).a ∧
      f (after r z n).b=(after r (f z) n).b := by
    induction n with
    | zero => simp [after,seed,map_ofNat]
    | succ n ih => simp [after,stride,ih,map_ofNat]
  simp [Q,h]

def total (n : ℕ) := Q 0 n (1:ℕ)
def least (r n : ℕ) := Q r n (0:ℕ)

theorem base_total : total 0=64 ∧ total 1=26880 := by decide

theorem next_total (n : ℕ) : total (n+2)+256*total n=416*total (n+1) := by
  exact recurrence 0 n (1:ℕ)

theorem base_least (r : ℕ) :
    least r 0=2^(r+4)-2 ∧ least r 1=71*2^(r+3)-64 := by
  simp only [least,Q,after,seed,stride,Nat.cast_id,pow_add]
  have h := Nat.two_pow_pos r
  norm_num
  omega

theorem next_least (r n : ℕ) :
    least r (n+2)+16*least r n=36*least r (n+1) :=
  recurrence r n (0:ℕ)

theorem total_eq (r n : ℕ) : Q r n (1:ℕ)=2^r*total n := by
  have e : (after r (1:ℕ) n).a=2^r*(after 0 (1:ℕ) n).a ∧
      (after r (1:ℕ) n).b=2^r*(after 0 (1:ℕ) n).b := by
    induction n with
    | zero =>
      have h := Nat.two_pow_pos r
      norm_num [after,seed,pow_add]
      omega
    | succ n ih =>
      simp only [after,stride,ih]
      constructor <;> ring
  unfold total Q
  rw [e.1,e.2]
  ring

variable {r n : ℕ} {A : Finset Pt}

theorem ClosedLaw.counts (l : ClosedLaw A r n) :
    (maxima A).card=2^r*total n ∧ frequency A (3+r+4*n)=least r n := by
  refine ⟨l.mass.trans (total_eq r n),?_⟩
  rw [l.bins,full,coeff_X_pow_mul',if_pos le_rfl,tsub_self]
  change constantCoeff (Q r n X)=least r n
  have h : constantCoeff (X : ℕ[X])=0 := by change coeff X 0=0; simp
  rw [map_Q,h,least]

theorem J_upper (hr : r<4) (n : ℕ) : J (3+r+4*n) ≤ 2^r*total n :=
  (J_ceiling hr n).trans (total_eq _ _).le

end Hex.Honey.Charge
