import Patterns.PermanentHigh
import Patterns.RecoveryCeiling

/-!
# Removing every wider pattern and all scores above fourteen

Only the larger of the two remaining lengths needs the extra
bounds. At a wider pattern the ordinary ceiling suffices even
for the exceptional pairs.
-/

noncomputable section
namespace Patterns.Weighted.Permanent
open Recovery

variable {P p j k b W V T L : ℕ}

theorem relax (hw : W ≤ V) (he : (k+1)*line k*V*b*(b-1) < 4*Recovery.mass (2*k) b) :
    (k+1)*line k*W*b*(b-1) < 4*Recovery.mass (2*k) b :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw))) he

theorem cut (hk : 4 ≤ k) (hP : 5 ≤ P) (hp : P ≤ p) (hj : j ≤ 7)
    (hs : P ≤ 6 → j ≤ 5) (hi : j ≤ k+1) (he : p=b+3) (hr : ¬(p=P ∧ k<15)) :
    (k+1)*line k*((j+2)*P^2)*b*(b-1) < 4*Recovery.mass (2*k) b := by
  rcases (by omega : b=2 ∨ b=3 ∨ b=4 ∨ 5 ≤ b) with rfl|rfl|rfl|h
  · exact relax (bound_of (hs (by omega)) (by omega : P ≤ 5)) (after5 (by omega))
  · by_cases h : P=6
    · exact relax (bound_of (hs h.le) h.le) (after6 (by omega))
    have hu : (j+2)*P^2 ≤ 180 := (bound_of (hs (by omega)) (by omega : P ≤ 5)).trans (by decide)
    exact relax hu (base3 (k:=k) (by omega))
  · by_cases h : P=7
    · exact relax (bound_of hj h.le) (after7 (by omega))
    have hu : (j+2)*P^2 ≤ 49*(k+2) :=
      (bound_of (hs (by omega)) (by omega : P ≤ 6)).trans (by omega)
    exact relax hu (base4 (k:=k) (by omega))
  have hu : (j+2)*P^2 ≤ ceiling k b := by
    rw [ceiling,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact bound_of hi (by omega : P ≤ b+3)
  exact relax hu (flat_many (by omega) h)

theorem either_total (hk : 4 ≤ k) (hb : 2 ≤ b) (ht : T=2*k ∨ T=2*k+1)
    (hl : L ≤ allowance k T) (hh : (k+1)*line k*W*b*(b-1) < 4*Recovery.mass (2*k) b) :
    (k+1)*L*W*b*(b-1) < 4*Recovery.mass T b := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl))))
  rcases ht with h|h
  · rw [allowance,if_pos h,h]
    exact hh
  rw [allowance,if_neg (by omega),h]
  let u := (2*k+3)*(2*k+b+1)
  have hu : 0 < u := by unfold u; positivity
  have he := Nat.mul_le_mul_left ((k+1)*W*b*(b-1)) (odd_factor (by omega) hb (.inl hk))
  apply cancel_right (d:=(2*k+1)^2)
  calc
    _ = (k+1)*W*b*(b-1)*((line k+(k-1))*(2*k+1)^2) := by ring
    _ ≤ (k+1)*W*b*(b-1)*(line k*u) := he
    _ = (k+1)*line k*W*b*(b-1)*u := by ring
    _ < 4*Recovery.mass (2*k) b*u := Nat.mul_lt_mul_of_pos_right hh hu
    _ = 4*(u*Recovery.mass (2*k) b) := by ring
    _ = _ := by unfold u; rw [← mass_right]; ring

end Patterns.Weighted.Permanent
