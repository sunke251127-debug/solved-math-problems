import Patterns.AxisMinimum
import Patterns.AxisInteger

/-!
# A four-sign certificate for the first odd root

The integer computation takes n = j − 1 as in the loop count in
critical.py. The statement of the certificate uses j itself.
-/

namespace Patterns.Weighted.Axis.IntegerTest

variable {P j n d : ℕ}

theorem positive_iff (hp : 1 ≤ P) (ho : (n+1)%2 = 1) (N : ℕ) (hd : 1 ≤ d) :
    0 < value P n N d ↔ 0 < firstCoeff P (n+1) ((N:ℝ)/d) := by
  obtain ⟨M,hM,he⟩ := correct hp ho N hd
  rw [← Int.cast_pos (R:=ℝ), he, mul_pos_iff_of_pos_left hM]

/-- No approximation enters these hypotheses. The upper endpoint may
be the exact root. -/
def Check (P j a b d : ℕ) : Prop :=
  1 ≤ P ∧ 3 ≤ j ∧ j%2 = 1 ∧ 1 ≤ d ∧
    0 < value P (j-1) a d ∧ value P (j-1) b d ≤ 0 ∧
    0 < value P (j-3) b d ∧ 0 < value P (j+1) b d

instance (P j a b d : ℕ) : Decidable (Check P j a b d) := by unfold Check; infer_instance

theorem certify {a b : ℕ} (h : Check P j a b d) :
    ∃ w ∈ Set.Ioc ((a:ℝ)/d) ((b:ℝ)/d), SoleRoot P j w := by
  obtain ⟨hp,hj,ho,hd,ha,hb,hl,hr⟩ := h
  have main (N : ℕ) : 0 < value P (j-1) N d ↔ 0 < firstCoeff P j ((N:ℝ)/d) := by
    have e := positive_iff hp (by omega : (j-1+1)%2 = 1) N hd
    rwa [show j-1+1 = j by omega] at e
  refine bracket hp ho (by positivity) (by positivity) ((main a).mp ha)
    (le_of_not_gt fun he => hb.not_gt ((main b).mpr he)) ?_ ?_
  · have hu := (positive_iff hp (by omega : (j-3+1)%2=1) b hd).mp hl
    rwa [show j-3+1=j-2 by omega] at hu
  · exact (positive_iff hp (by omega : (j+1+1)%2=1) b hd).mp hr

end Patterns.Weighted.Axis.IntegerTest
