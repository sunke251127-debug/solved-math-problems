import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Positive initial intervals for polynomials with natural coefficients. -/
namespace Hex.Honey.Charge
open Polynomial Finset

structure Span (p : ℕ[X]) (d a : ℕ) : Prop where
  pos : ∀ i, i ≤ d → 0 < p.coeff i
  zero : ∀ i, d < i → p.coeff i=0
  last : p.coeff d=a

namespace Span
variable {p q : ℕ[X]} {d e a b : ℕ}

theorem base (h : 0 < a) : Span (↑a) 0 a := by
  constructor
  · intro i g
    rw [Nat.eq_zero_of_le_zero g,coeff_natCast_ite]
    simpa
  · intro i g
    rw [coeff_natCast_ite,if_neg (ne_of_gt g),Nat.cast_zero]
  simp [coeff_natCast_ite]

theorem push (s : Span p d a) (h : 0 < b) :
    Span ((b : ℕ[X])+X*p) (d+1) a := by
  constructor
  · rintro (_|i) g
    · simpa [coeff_natCast_ite] using h
    simpa [coeff_natCast_ite,coeff_X_mul] using s.pos i (by omega)
  · rintro (_|i) g
    · omega
    simpa [coeff_natCast_ite,coeff_X_mul] using s.zero i (by omega)
  simpa [coeff_natCast_ite,coeff_X_mul] using s.last

theorem extra (s : Span p d a) (t : Span q e b) (h : e<d) :
    Span (p+q) d a := by
  constructor
  · intro i g
    rw [coeff_add]
    exact (s.pos i g).trans_le (Nat.le_add_right ..)
  · intro i g
    rw [coeff_add,s.zero i g,t.zero i (by omega),add_zero]
  rw [coeff_add,s.last,t.zero d h,add_zero]

theorem mul (s : Span p d a) (t : Span q e b) :
    Span (p*q) (d+e) (a*b) := by
  have outside (i j : ℕ) (h : d<i ∨ e<j) : p.coeff i * q.coeff j=0 := by
    rcases h with r|r
    · rw [s.zero i r,zero_mul]
    rw [t.zero j r,mul_zero]
  constructor
  · intro i h
    rw [coeff_mul]
    have m : (min i d,i-d) ∈ antidiagonal i := mem_antidiagonal.mpr (by dsimp;omega)
    exact (Nat.mul_pos (s.pos (min i d) (min_le_right ..)) (t.pos (i-d) (by omega))).trans_le
      (single_le_sum (f:=fun x : ℕ × ℕ => p.coeff x.1 * q.coeff x.2) (fun _ _ => Nat.zero_le _) m)
  · intro i h
    rw [coeff_mul]
    apply sum_eq_zero
    rintro ⟨u,v⟩ y
    have g : u+v=i := mem_antidiagonal.mp y
    exact outside u v (by omega)
  rw [coeff_mul,sum_eq_single_of_mem (d,e) (mem_antidiagonal.mpr rfl)]
  · exact congrArg₂ (· * ·) s.last t.last
  rintro ⟨u,v⟩ y z
  have g : u+v=d+e := mem_antidiagonal.mp y
  have l : u ≠ d ∨ v ≠ e := by by_contra! h; exact z (Prod.ext h.1 h.2)
  exact outside u v (by omega)

end Span
end Hex.Honey.Charge
