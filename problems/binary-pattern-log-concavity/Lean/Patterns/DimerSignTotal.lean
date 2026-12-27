import Patterns.DimerSignCenter
import Patterns.DimerSignCassini
import Patterns.DimerSignPad

/-!
# Use the total mass comparison on the reflected interval

For fixed t the common interval is invariant under reflection
about (t-h)/2. The sum of the signed multiplicity difference
is the negative of the previously computed Cassini difference.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {a h t : ℤ}

theorem delta_eq (a h t i : ℤ) : delta a h (t-h) i =
    raw (a-1) (a+h+1) t (i-1) - raw a (a+h) t i := by
  unfold delta exchange raw W
  rw [show a-1-(i-1)=a-i by omega,
    show a+h+1-(t-(i-1))=a-(t-h-i) by omega,
    show a+h-(t-i)=a-(t-h-i) by omega,
    show t-h-i+h+1=t-(i-1) by omega,show t-h-i+h=t-i by omega]

theorem total (a t : ℤ) (hh : 0 ≤ h) :
    (∑ i ∈ span h t, delta a h (t-h) i) = -difference a h t := by
  simp only [delta_eq,sum_sub_distrib]
  rw [shifted_pad (f:=raw (a-1) (a+h+1) t) hh (t:=t) (fun _ hi => raw_out (a-1) (a+h+1) hi),
    pad (f:=raw a (a+h) t) hh (t:=t) (fun _ hi => raw_out a (a+h) hi),difference,neg_sub]
  <;> rfl

theorem core (hh : h=0 ∨ h=1) (ht : t ≤ a) (hd : 0 ≤ difference a h t)
    (s : ℕ) (p : ℤ) :
    (∑ i ∈ span h t, delta a h (t-h) i * factor s p (t-h) i) ≤ 0 := by
  apply center_sum hh (by omega) (in_span h t)
  rw [total a t (by omega : 0 ≤ h)]
  exact neg_nonpos.mpr hd

end Patterns.Weighted.DimerSign
