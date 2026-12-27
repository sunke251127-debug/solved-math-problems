import Patterns.AxisFlowReplacement
import Patterns.AxisFlowLengthMinor

/-!
# A bound uniform in the score for regular pairs

Both parities use the same replacement factor. The number
of placements of the remaining ordinary tile is at least
half the score. The gain in the comparison is squared.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} {m : Model Z} {p n j i k : ℕ}

theorem replace_many (hp : 3 ≤ p) (h : RegularPairs p m.z) (hj : j ≤ 1) (c b n : ℕ) :
    -(m.z*tiles m p c (j+1+2*b) n^2) ≤
      ((b:ℝ)+1)^2*factor p*det m p c (j+2*b) n := by
  have hl : -(m.z*ordinary m p (c+2*b) j (n-b*p)^2) ≤
      factor p*det m p (c+2*b) j (n-b*p) := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact replace_one hp h _ _
    · exact replace_two hp h _ _
  have hd := descend_many h c b j n
  have he := ordinary_lower m p c b j n
  have hn : 0 ≤ m.z^b*((b:ℝ)+1)*ordinary m p (c+2*b) j (n-b*p) :=
    mul_nonneg (mul_nonneg (pow_nonneg m.hz b) (by positivity)) (ordinary_nn _ _ _ _ _)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn he 2) m.hz,
    mul_le_mul_of_nonneg_left hl (sq_nonneg (m.z^b*((b:ℝ)+1))),
    mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg ((b:ℝ)+1)) (factor_pos hp).le)]

theorem regular_slots (hp : 3 ≤ p) (h : RegularPairs p m.z)
    (hk : k ≤ i+1) (c n : ℕ) :
    -(4*m.z*tiles m p c (i+1) n^2) ≤ (k:ℝ)^2*factor p*det m p c i n := by
  let b := i/2
  let a := i%2
  have hl := replace_many hp h (by unfold a; omega : a ≤ 1) c b n
  rw [show a+1+2*b=i+1 by unfold a b; omega,show a+2*b=i by unfold a b; omega] at hl
  have hw : (k:ℝ) ≤ 2*((b:ℝ)+1) := by
    exact_mod_cast (show k ≤ 2*(b+1) by unfold b; omega)
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg k) hw 2
  apply le_of_mul_le_mul_left _ (show 0 < ((b:ℝ)+1)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_right hu (mul_nonneg m.hz (sq_nonneg (tiles m p c (i+1) n)))]

theorem regular_words (w : Family Z) (hp : 3 ≤ w.a+w.b)
    (h : RegularPairs (w.a+w.b) w.z) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    -(4*w.z*w.words n k^2) ≤ (k:ℝ)^2*factor (w.a+w.b)*
      (w.words n k^2-w.words n (k-1)*w.words n (k+1)) := by
  rw [Dimer.words w n k hn,Dimer.words w n (k-1) hn,Dimer.words w n (k+1) hn]
  have hi := regular_slots (m:=w.model) (i:=k-1+w.model.rowShift) (k:=k) hp h
    (by omega) (legs w) (n-w.offset+1)
  rw [det,show k-1+w.model.rowShift+1=k+w.model.rowShift by omega,
    show k-1+w.model.rowShift+2=k+1+w.model.rowShift by omega] at hi
  exact hi

end Patterns.Weighted.AxisFlow
