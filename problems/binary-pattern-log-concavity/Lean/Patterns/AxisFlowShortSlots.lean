import Patterns.AxisFlowEvenSlots
import Patterns.AxisFlowOddSlots
import Patterns.AxisFlowLengthMinor

/-!
# Back to the three literal word counts

The central number of slots can exceed the score by one.
The lower neighboring score is never truncated. The resulting
cross-multiplied estimate includes zeros on any row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Dimer

variable {Z : ℝ} {m : Model Z} {p c j k n : ℕ}

theorem slots_bound (hp : p=2 ∨ p=3) (hz : 1 ≤ m.z)
    (hc : m.boundary=0 ∨ m.boundary=1 ∧ c ≤ 1) (hk : 4 ≤ k)
    (hj : k ≤ j+1) (n : ℕ) :
    -(2/3*m.z*tiles m p c (j+1) n^2) ≤ ((k:ℝ)+1)*det m p c j n := by
  let b := j/2
  have hr : j=2*b ∨ j=1+2*b := by unfold b; omega
  rcases hr with he|he
  · rw [he]
    exact odd_bound (regular_pairs hp m.hz) (by omega) c b k n hk (by omega)
  · rw [he,show 1+2*b+1=1+1+2*b by omega]
    exact even_bound hp hz hc (by omega) (by omega) n

theorem leg_cases (w : Family Z) :
    w.model.boundary=0 ∨ w.model.boundary=1 ∧ legs w ≤ 1 := by
  cases hb : w.base <;> cases hs : w.start <;> simp [Family.model,legs,hb,hs]

theorem word_bound (w : Family Z) (hp : w.a+w.b=2 ∨ w.a+w.b=3) (hz : 1 ≤ w.z)
    (hk : 4 ≤ k) (hn : 1 ≤ n) :
    -(2/3*w.z*w.words n k^2) ≤ ((k:ℝ)+1)*
      (w.words n k^2-w.words n (k-1)*w.words n (k+1)) := by
  rw [Dimer.words w n k hn,Dimer.words w n (k-1) hn,Dimer.words w n (k+1) hn]
  have hi := slots_bound (m:=w.model) (j:=k-1+w.model.rowShift) hp hz (leg_cases w) hk
    (by omega) (n-w.offset+1)
  rw [det,show k-1+w.model.rowShift+1=k+w.model.rowShift by omega,
    show k-1+w.model.rowShift+2=k+1+w.model.rowShift by omega] at hi
  exact hi

end Patterns.Weighted.AxisFlow
