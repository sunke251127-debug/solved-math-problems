import Patterns.AxisFlowTailPairs

/-!
# From the penalty estimate to the three-column determinant

Transferring the bound to the original word counts
gives an estimate at every regular width from two on.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p c n j b i k : ℕ}

theorem weak_slots (hp : 2 ≤ p) (h : RegularPairs p m.z)
    (hk : k ≤ i+1) (c n : ℕ) :
    -(4*m.z*tiles m p c (i+1) n^2) ≤ (k:ℝ)^2*det m p c i n := by
  let b := i/2
  let a := i%2
  have hl := weak_many hp h (by unfold a; omega : a ≤ 1) c b n
  rw [show a+1+2*b=i+1 by unfold a b; omega,show a+2*b=i by unfold a b; omega] at hl
  have hw : (k:ℝ) ≤ 2*((b:ℝ)+1) := by
    exact_mod_cast (show k ≤ 2*(b+1) by unfold b; omega)
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg k) hw 2
  apply le_of_mul_le_mul_left _ (show 0 < ((b:ℝ)+1)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_right hu (mul_nonneg m.hz (sq_nonneg (tiles m p c (i+1) n)))]

theorem weak_words (w : Family Z) (hp : 2 ≤ w.a+w.b)
    (h : RegularPairs (w.a+w.b) w.z) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    -(4*w.z*w.words n k^2) ≤ (k:ℝ)^2*
      (w.words n k^2-w.words n (k-1)*w.words n (k+1)) := by
  rw [Dimer.words w n k hn,Dimer.words w n (k-1) hn,Dimer.words w n (k+1) hn]
  have hi := weak_slots (m:=w.model) (i:=k-1+w.model.rowShift) (k:=k) hp h
    (by omega) (legs w) (n-w.offset+1)
  rw [det,show k-1+w.model.rowShift+1=k+w.model.rowShift by omega,
    show k-1+w.model.rowShift+2=k+1+w.model.rowShift by omega] at hi
  exact hi

end Patterns.Weighted.AxisFlow
