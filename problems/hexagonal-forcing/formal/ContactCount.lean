import OuterEstimate
/-! A bound for the number of cells touching a terminal, with inner
cells charged separately. Both inequalities apply to long interfaces. -/
namespace Hex.Honey.Sector
open Finset
open scoped Classical
variable {Y : Type} [Fintype Y] (Q : Sector Y)

theorem inner_extent (a : Q.y=0) : Q.extent+2*Q.dark.card ≤ Q.data.D := by
  by_cases h : Q.dark.Nonempty
  · have s (i) (m : i ∈ Q.near) :
        (Q.darkLine i).card+2*(if 2 ≤ Q.len i then 1 else 0) ≤
          lengthT Q.core (Q.T.set i) := by
      have l := Q.one_line_budget a m
      have d : 2 ≤ Q.len i → (Q.darkLine i).card+2 ≤ Q.len i := Q.endpoints a
      rw [Q.length_core a] at l ⊢
      split_ifs at * <;> omega
    have c := sum_le_sum s
    rw [sum_add_distrib,← mul_sum,← count_sum] at c
    change _+2*Q.lines ≤ Q.extent at c
    have := Q.expansion_gap a (h.mono fun _ m => Q.lies_inside m)
    have := Q.dark_cover
    have := enclosed_le Q.core
    omega
  have := (Q.long_penalty a).2.2
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  omega

theorem contact_bill (a : Q.y=0) (b : 2 ≤ Q.qnum)
    (n : ¬(Q.qnum=4 ∧ Q.data.D=0)) :
    Q.x+4*Q.dark.card+6 ≤ 2*Q.qnum+4*Q.data.D ∧
      Q.x+8*Q.dark.card+6 ≤ 2*Q.qnum+4*Q.data.D := by
  have h := Q.inner_extent a
  have e := Q.extent_eq a
  have u : Q.data.D+7*Q.qnum=4*Q.x+6*Q.y+2*Q.z+10 := Q.data.budget_eq
  by_cases d : Q.dark.Nonempty
  · have := Q.dark_gap d
    omega
  have z : Q.dark.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp d)
  have v := Q.data.budget.2
  change Q.data.D=0 → Q.y=0 ∧ Q.x=Q.qnum ∧ 2*Q.z+10=3*Q.qnum at v
  omega

end Hex.Honey.Sector
