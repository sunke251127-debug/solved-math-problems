import Patterns.DimerSignBoundary
import Patterns.DimerSignTerms
import Patterns.DimerSignSlacks

/-!
# The even penultimate coefficient is positive

The formula is obtained before substituting either orientation.
Keeping the common positive middle factor gives a direct application
of the two coefficient matrices at all nonnegative slacks.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {N l w : ℤ} {s : ℕ}

def correction (l s w : ℝ) :=
  l*(l+1)*w/(s+w)+2*l -
    s*w/((s+1)*(w+1)) * (l*(l+1)*(w-1)/(s+w)+(s+w+1)/(w+2)+l+
      (l+1)*(s+w+1)*(w-1)/((s+w)*(w+2)))

set_option maxHeartbeats 600000 in
theorem simplify_edge (l s w M : ℝ) (hs : 0 < s) (hw : 0 ≤ w) :
    2 * (l*(l+1)/2*(M*(w/(s+w)))+l*M)*M -
    (l*(M*(s/(w+1))) + M*(s*(s+w+1)/((w+1)*(w+2)))) *
      ((l+1)*(M*(w*(w-1)/((s+w)*(s+1)))) + M*(w/(s+1))) =
        M^2 * correction l s w := by
  unfold correction
  field_simp
  <;> ring

theorem edge_eq (hl : 1 ≤ l) (hw : w=N-(s+1:ℕ)-l) (hv : 0 ≤ w) :
    detAt N s (2*l) 1 (2*l-1) =
      D (s+1) w ^ 2 * correction l ((s:ℝ)+1) w := by
  have hn : 0 ≤ l := by omega
  rw [two_pairs N s 1 hl,middle_even hn hw,middle_previous hl hw,
    left_last hl hw,right_last hn hw,behind s hv,lower_shift s hv,left_two s hv,
    right_two s hv,upper_shift (s+1) w,Nat.cast_add,Nat.cast_one]
  rw [show (s:ℝ)+2=s+1+1 by ring]
  exact simplify_edge _ _ _ _ (by positivity) (by exact_mod_cast hv)

theorem edge_pos (hl : 1 ≤ l) (hw : 0 ≤ N-(s+1:ℕ)-l)
    (hs : (s:ℤ)+1=2*l ∨ (s:ℤ)+1=2*l-1) :
    0 < detAt N s (2*l) 1 (2*l-1) := by
  rw [edge_eq hl rfl hw]
  apply mul_pos (sq_pos_of_pos (D_pos _ hw))
  apply boundary_sign (by exact_mod_cast hl) (by exact_mod_cast hw)
  rcases hs with hs|hs
  · exact .inl (by exact_mod_cast hs)
  exact .inr (by exact_mod_cast hs)

end Patterns.Weighted.DimerSign
