import Patterns.AxisFlowTailExact

/-!
# Finite tests uniform on a bounded weight interval

The long-pattern compactness theorem removes
the remaining width and length quantifiers.
The resulting bound is existential and no
enumeration of the list is required.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_bounded (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 11990) :
    ∃ N, ∀ z ∈ Set.Icc (0:ℝ) 1187190.2024,
      z ∈ valid P K ↔ LongPattern.WindowTest P K 999999999999999999 N z := by
  have hj : firstOddAtLeast K ≤ 999999999999999999 := (odd_le_succ K).trans (by omega)
  obtain ⟨N,hN⟩ := LongPattern.test_compact hp hk hj
    (isCompact_Icc (a:=(0:ℝ)) (b:=1187190.2024))
  exact ⟨N,fun z hz => (tail_window (J:=999999999999999999) hp hk hu (by norm_num) hz.1 hz.2).trans (hN z hz)⟩

theorem tail_local_pieces (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 11990)
    (ht : t ≤ 1187190.2024) (ha : IsAlgebraic ℚ t) :
    Pieces (fun z => z ≤ t ∧ z ∈ valid P K) := by
  have hj : firstOddAtLeast K ≤ 999999999999999999 := (odd_le_succ K).trans (by omega)
  exact (LongPattern.window_local hp hk hj t ha).congr fun z hz =>
    and_congr_right fun he => (tail_window (J:=999999999999999999) hp hk hu (by norm_num) hz.le (he.trans ht)).symm

end Patterns.Weighted.AxisFlow
