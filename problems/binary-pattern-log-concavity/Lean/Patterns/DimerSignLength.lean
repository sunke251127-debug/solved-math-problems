import Patterns.DimerSignTotal
import Patterns.DimerSignMove

/-!
# Move the tiling lengths with the binomial degrees fixed

For the two ordinary rows and for the boundary cross term,
the same weighted sum represents the coefficient difference.
The required total-mass condition holds strictly below the
top and also at an even top.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {a h i t : ℤ}

def termAt (N : ℤ) (s : ℕ) (a b t i : ℤ) := coef N s a i * coef N s b (t-i)

theorem term_out (N : ℤ) (s : ℕ) (a b : ℤ) (hi : i ∉ Icc 0 t) :
    termAt N s a b t i = 0 := by
  have he := raw_out a b hi
  unfold raw at he
  rw [termAt,coef,coef,mul_mul_mul_comm,he,zero_mul]

theorem factor_identity (N : ℤ) (s : ℕ) (a h t i : ℤ) :
    delta a h (t-h) i * factor s (N-s-a) (t-h) i =
      termAt N s (a-1) (a+h+1) t (i-1) - termAt N s a (a+h) t i := by
  rw [delta_eq,factor,termAt,termAt,raw,raw,coef,coef,coef,coef]
  rw [show N-s-(a-1)+(i-1)=N-s-a+i by omega,
    show N-s-(a+h+1)+(t-(i-1))=N-s-a+(t-h-i) by omega,
    show N-s-(a+h)+(t-i)=N-s-a+(t-h-i) by omega]
  ring

theorem lengths (hh : h=0 ∨ h=1) (ht : t ≤ a) (hd : 0 ≤ difference a h t)
    (N : ℤ) (s : ℕ) :
    convolve t (coef N s (a-1)) (coef N s (a+h+1)) ≤
      convolve t (coef N s a) (coef N s (a+h)) := by
  have hx : 0 ≤ h := by omega
  have hu := core hh ht hd s (N-s-a)
  simp only [factor_identity,sum_sub_distrib] at hu
  rw [shifted_pad (f:=termAt N s (a-1) (a+h+1) t) hx (fun _ => term_out _ _ _ _),
    pad (f:=termAt N s a (a+h) t) hx (fun _ => term_out _ _ _ _)] at hu
  exact sub_nonpos.mp hu

theorem lower (ha : 0 ≤ a) (hh : h=0 ∨ h=1) (ht : t < a)
    (N : ℤ) (s : ℕ) :
    convolve t (coef N s (a-1)) (coef N s (a+h+1)) ≤
      convolve t (coef N s a) (coef N s (a+h)) := by
  apply lengths hh ht.le
  rw [difference,mass_equal ha (by omega : 0 ≤ h) ht,sub_self]

theorem even_top (b : ℕ) (hh : h=0 ∨ h=1) (N : ℤ) (s : ℕ) :
    convolve (2*(b:ℤ)) (coef N s (2*(b:ℤ)-1)) (coef N s (2*(b:ℤ)+h+1)) ≤
      convolve (2*(b:ℤ)) (coef N s (2*(b:ℤ))) (coef N s (2*(b:ℤ)+h)) :=
  lengths hh le_rfl (mass_even (by omega) b) N s

end Patterns.Weighted.DimerSign
