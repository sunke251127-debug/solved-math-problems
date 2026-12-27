import Patterns.SpaceWalk

/-!
# Factoring low-degree polynomials at specified real roots

Repeated subtraction at a known zero gives the full factorization.
The leading coefficient can be arbitrary. Distinctness suffices
to transfer the remaining roots to the quotient.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots

variable {A B C D E a b c d : ℝ}

def poly2 (A B C x : ℝ) := (A*x+B)*x+C
def poly3 (A B C D x : ℝ) := poly2 A B C x*x+D
def poly4 (A B C D E x : ℝ) := poly3 A B C D x*x+E

theorem factor_two (hab : a < b) (ha : poly2 A B C a=0)
    (hb : poly2 A B C b=0) (x : ℝ) :
    poly2 A B C x = A*(x-a)*(x-b) := by
  have h (y : ℝ) : poly2 A B C y=(y-a)*(A*y+(B+A*a)) := by
    rw [← sub_zero (poly2 A B C y),← ha]
    unfold poly2
    ring
  rw [h] at hb
  have he := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hab.ne')
  have he' : B+A*a= -(A*b) := by
    calc
      _ = -(A*b)+(A*b+(B+A*a)) := by ring
      _ = _ := by rw [he,add_zero]
  rw [h,he']
  ring

theorem factor_three (hab : a < b) (hbc : b < c) (ha : poly3 A B C D a=0)
    (hb : poly3 A B C D b=0) (hc : poly3 A B C D c=0) (x : ℝ) :
    poly3 A B C D x = A*(x-a)*(x-b)*(x-c) := by
  have h (y : ℝ) : poly3 A B C D y =
      (y-a)*poly2 A (B+A*a) (C+(B+A*a)*a) y := by
    rw [← sub_zero (poly3 A B C D y),← ha]
    unfold poly3 poly2
    ring
  rw [h] at hb hc
  have hb' := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hab.ne')
  have hc' := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr (hab.trans hbc).ne')
  rw [h,factor_two hbc hb' hc']
  ring

theorem factor_four (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : poly4 A B C D E a=0) (hb : poly4 A B C D E b=0)
    (hc : poly4 A B C D E c=0) (hd : poly4 A B C D E d=0) (x : ℝ) :
    poly4 A B C D E x = A*(x-a)*(x-b)*(x-c)*(x-d) := by
  have h (y : ℝ) : poly4 A B C D E y =
      (y-a)*poly3 A (B+A*a) (C+(B+A*a)*a) (D+(C+(B+A*a)*a)*a) y := by
    rw [← sub_zero (poly4 A B C D E y),← ha]
    unfold poly4 poly3 poly2
    ring
  rw [h] at hb hc hd
  have hb' := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hab.ne')
  have hc' := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr (hab.trans hbc).ne')
  have hd' := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr ((hab.trans hbc).trans hcd).ne')
  rw [h,factor_three hbc hcd hb' hc' hd']
  ring

end Patterns.Weighted.ManyRoots
