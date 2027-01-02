import Patterns.AxisFlowSepRepeat

/-!
# From separated length comparisons to the score gap

This criterion has the same numerical constant as the regular-kernel
bound. It also applies to a row with a failed adjacent length comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ApartRows.slots (hp : 3 ≤ p) (h : ApartRows m p)
    (hk : k ≤ i+1) (c n : ℕ) :
    -(4*m.z*tiles m p c (i+1) n^2) ≤ (k:ℝ)^2*factor p*det m p c i n := by
  let b := i/2
  let a := i%2
  have hl := h.replace_many hp (by unfold a; omega : a ≤ 1) c b n
  rw [show a+1+2*b=i+1 by unfold a b; omega,show a+2*b=i by unfold a b; omega] at hl
  have hw : (k:ℝ) ≤ 2*((b:ℝ)+1) := by
    exact_mod_cast (show k ≤ 2*(b+1) by unfold b; omega)
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg k) hw 2
  apply le_of_mul_le_mul_left _ (show 0 < ((b:ℝ)+1)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_right hu (mul_nonneg m.hz (sq_nonneg (tiles m p c (i+1) n)))]

theorem apart_words (w : Family Z) (hp : 3 ≤ w.a+w.b)
    (h : ApartRows w.model (w.a+w.b)) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    -(4*w.z*w.words n k^2) ≤ (k:ℝ)^2*factor (w.a+w.b)*
      (w.words n k^2-w.words n (k-1)*w.words n (k+1)) := by
  rw [Dimer.words w n k hn,Dimer.words w n (k-1) hn,Dimer.words w n (k+1) hn]
  have hi := ApartRows.slots (m:=w.model) (i:=k-1+w.model.rowShift) (k:=k) hp h
    (by omega) (legs w) (n-w.offset+1)
  rw [det,show k-1+w.model.rowShift+1=k+w.model.rowShift by omega,
    show k-1+w.model.rowShift+2=k+1+w.model.rowShift by omega] at hi
  exact hi

theorem apart_gap {c : Center} (hp : 3 ≤ c.p) (hz : 0 ≤ z) (h : ApartRows (c.atWeight z hz).model c.p)
    (hi : 0 < c.row z c.k) :
    -(4*((c.k:ℝ)+1)*z) ≤ (c.k:ℝ)^2*factor c.p*c.gap z := by
  have hh : -(4*z*c.row z c.k^2) ≤ (c.k:ℝ)^2*factor c.p*
      (c.row z c.k^2-c.row z (c.k-1)*c.row z (c.k+1)) :=
    apart_words (c.atWeight z hz) hp h c.hk c.hn
  have he : c.gap z*c.row z c.k^2 = ((c.k:ℝ)+1)*
      (c.row z c.k^2-c.row z (c.k-1)*c.row z (c.k+1)) := by
    rw [Center.gap,mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hi.ne')]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hi)
  rw [mul_assoc _ (c.gap z),he]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (c.k:ℝ)+1 by positivity)]

end Patterns.Weighted.AxisFlow
