import PairPeel

/-! The first variation is symmetric in the two ends. The second
uses the exact suffix, so the identity is an equality of polynomials. -/
namespace Hex.Honey.Radial
open Finset Charge
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {R : Type} [CommRing R] {L W : List ℕ} {n k a b d r i j : ℕ}

def linearTerm (n : ℕ) (z : R) (W : List ℕ) :=
  ∑ i ∈ sites n, (code W i:R)*(blank z i (start z)).a*(blank z (n-i) (start z)).a

def crossTerm (n : ℕ) (z : R) (W : List ℕ) :=
  ∑ i ∈ sites n, (code W i:R)*(blank z i (start z)).a*
    firstTerm z (W.drop (i+1)) (joint z (tip R)) (start z)

def regular (n : ℕ) (z : R) := line z (List.replicate (n+1) 0) (start z) (start z)

theorem expansion (z : R) (l : W.length=n+1) :
    line z W (start z) (start z)=regular n z+delta z*(linearTerm n z W+
      delta z*crossTerm n z W) := by
  rw [first_expansion,l,regular,firstTerm,l,linearTerm,crossTerm]
  congr 2
  rw [mul_sum (s:=sites n),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [away_expansion,List.length_drop,l,show n+1-(i+1)=n-i by omega]
  ring

theorem away_one (W : List ℕ) (v : Vec ℤ) :
    away 1 W v=(blank 1 W.length v).a := by simp [away_expansion,delta]

theorem linear_fold (n : ℕ) (z : R) (W : List ℕ) :
    2*linearTerm n z W=∑ i ∈ sites n,
      (foldAt n (code W) i:R)*(blank z i (start z)).a*(blank z (n-i) (start z)).a := by
  rw [two_mul,linearTerm]
  nth_rw 1 [← reflect_sum n (fun i => (code W i:R)*(blank z i (start z)).a*
    (blank z (n-i) (start z)).a)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i e => ?_
  rw [Nat.sub_sub_self (in_sites.mp e),foldAt,Int.cast_add]
  ring

theorem linear_same [IsDomain R] [CharZero R] (z : R)
    (e : ∀ i, i≤n → foldAt n (code W) i=foldAt n (code L) i) :
    linearTerm n z W=linearTerm n z L := by
  apply mul_left_cancel₀ (two_ne_zero : (2:R)≠0)
  rw [linear_fold,linear_fold]
  exact sum_congr rfl fun i t => by rw [e i (in_sites.mp t)]

end Hex.Honey.Radial