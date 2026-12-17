import Patterns.EventualBracket
import Patterns.EventualSwitch

/-! Examples on either side of the switch for the minimum extra lengths.
The rational endpoints bracket the **normalized** critical weight. -/

noncomputable section
namespace Patterns.Weighted.Eventual
open Low

theorem critical_1_17 {t : ℝ} (ht : 0 < t) (he : oddGap 17 t = 0) :
    0 < criterion 1 17 t := by
  have h := bracket (a:=17) (b:=18) (d:=1) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) ht he
  have e := criterion_bounds 1 17 (by positivity) h
  exact lt_of_lt_of_le (by norm_num [bound]) e.1

theorem critical_1_19 {t : ℝ} (ht : 0 < t) (he : oddGap 19 t = 0) :
    criterion 1 19 t < 0 := by
  have h := bracket (a:=204) (b:=205) (d:=10) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) ht he
  have e := criterion_bounds 1 19 (by positivity) h
  exact lt_of_le_of_lt e.2 (by norm_num [bound])

theorem critical_2_107 {t : ℝ} (ht : 0 < t) (he : oddGap 107 t = 0) :
    0 < criterion 2 107 t := by
  have h := bracket (a:=316) (b:=317) (d:=1) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) ht he
  have e := criterion_bounds 2 107 (by positivity) h
  exact lt_of_lt_of_le (by norm_num [bound]) e.1

theorem critical_2_109 {t : ℝ} (ht : 0 < t) (he : oddGap 109 t = 0) :
    criterion 2 109 t < 0 := by
  have h := bracket (a:=325) (b:=326) (d:=1) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) ht he
  have e := criterion_bounds 2 109 (by positivity) h
  exact lt_of_le_of_lt e.2 (by norm_num [bound])

theorem critical_3_755 {t : ℝ} (ht : 0 < t) (he : oddGap 755 t = 0) :
    0 < criterion 3 755 t := by
  have h := bracket (a:=8896) (b:=8897) (d:=1) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) ht he
  have e := criterion_bounds 3 755 (by positivity) h
  exact lt_of_lt_of_le (by norm_num [bound]) e.1

theorem critical_3_757 {t : ℝ} (ht : 0 < t) (he : oddGap 757 t = 0) :
    criterion 3 757 t < 0 := by
  have h := bracket (a:=8937) (b:=8938) (d:=1) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) ht he
  have e := criterion_bounds 3 757 (by positivity) h
  exact lt_of_le_of_lt e.2 (by norm_num [bound])

theorem first_open_one : FirstOpen 1 19 :=
  first_open_of_adjacent (j:=17) (by decide) critical_1_17 critical_1_19

theorem first_open_two : FirstOpen 2 109 :=
  first_open_of_adjacent (j:=107) (by decide) critical_2_107 critical_2_109

theorem first_open_three : FirstOpen 3 757 :=
  first_open_of_adjacent (j:=755) (by decide) critical_3_755 critical_3_757

end Patterns.Weighted.Eventual
