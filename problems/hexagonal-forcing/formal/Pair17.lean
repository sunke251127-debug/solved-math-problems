import CostMoments
import Split17A
import Split17B

/-! Moment 1 fails, even at identical mass. The second factorial
moments differ by 262144. All statements refer to original cell graphs. -/
namespace Hex.Honey.Grow
open Finset

theorem pair17 :
    ∃ A B, Optimal A 17 ∧ Optimal B 17 ∧ A.card=145 ∧ B.card=145 ∧
      (maxima A).card=18552193024 ∧ (maxima B).card=18552193024 ∧
      costSum A id=443107901440 ∧ costSum B id=443107901440 ∧
      costSum A (fun j => j*(j-1))=10214964592640 ∧
      costSum B (fun j => j*(j-1))=10214964854784 ∧
      frequency A 17=2864256 ∧ frequency B 17=2864384 ∧ ¬ Congruent A B := by
  have a := split17A_example
  have b := split17B_example
  have u := Grow.Report.moments split17A_checked a.1 443107901440 10214964592640
    (by decide +kernel) (by decide +kernel)
  have v := Grow.Report.moments split17B_checked b.1 443107901440 10214964854784
    (by decide +kernel) (by decide +kernel)
  refine ⟨_,_,a.1,b.1,split17A_checked.size,split17B_checked.size,a.2.1,b.2.1,
    u.1,v.1,u.2,v.2,a.2.2,b.2.2,fun e => ?_⟩
  exact (by decide : (2864256 : ℕ) ≠ 2864384)
    (a.2.2.symm.trans ((e.frequencies _).symm.trans b.2.2))

end Hex.Honey.Grow
