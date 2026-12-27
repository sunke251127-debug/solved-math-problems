import Patterns.DimerSignDegree
import Patterns.DimerSignWeights

/-!
# Coefficient comparison with fixed tiling lengths

The sums run over the number of dimers on the left. The common
total t, the two tiling lengths a and a+d and the available length N
are all fixed. No lower bound on the slack is used.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

def coef (N : ℤ) (s : ℕ) (a i : ℤ) :=
  W a i * D s (N-s-a+i)

def convolve (t : ℤ) (f g : ℤ → ℝ) := ∑ i ∈ Icc 0 t, f i * g (t-i)

theorem move (N a t : ℤ) (s : ℕ) {d : ℤ} (hd : 0 ≤ d) :
    convolve t (coef N s a) (coef N (s+2) (a+d)) ≤
      convolve t (coef N (s+1) a) (coef N (s+1) (a+d)) := by
  let p := N-(s+1:ℕ)-a
  have hm := degree_move s p (multiplicity_covers a d t)
    (multiplicity_peaks a d t) (multiplicity_right a t hd)
  unfold convolve
  refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_))
  · refine sum_congr rfl ?_
    intro i _
    rw [coef,coef,multiplicity_cast,mul_mul_mul_comm,
      show p+i+1=N-s-a+i by unfold p; omega,
      show p+(t-d)-i-1=N-(s+2:ℕ)-(a+d)+(t-i) by unfold p; omega]
  refine sum_congr rfl ?_
  intro i _
  rw [coef,coef,multiplicity_cast,mul_mul_mul_comm,
    show p+(t-d)-i=N-(s+1:ℕ)-(a+d)+(t-i) by unfold p; omega]

end Patterns.Weighted.DimerSign
