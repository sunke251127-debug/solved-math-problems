import PathQuery

/-! A lower bound can use up to four distinct answer classes. It does not require a hypothesis about the form of the continuation on any other answer. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Policy
open World
variable {i j v n d m s : ℕ}

namespace Plan
variable {a : Survey} {f : ℕ → Plan} {S : Finset ℕ}

def bill (a : Survey) (f : ℕ → Plan) (S : Finset ℕ) (m v : ℕ) :=
  (f v).cost a (same a S m v)

theorem split_cost (a : Survey) (f : ℕ → Plan) (S : Finset ℕ) (m v : ℕ) :
    S.card + (bill a f S m v + bill a f S m (v+1) +
      bill a f S m (v+2) + bill a f S m (v+3)) ≤ (ask m f).cost a S := by
  let c i := ((f (a i m)).run (a i)).2
  have e (j : ℕ) : bill a f S m j=∑ i ∈ S, if a i m=j then c i else 0 := by
    rw [bill,cost,same,sum_filter]
    refine sum_congr rfl ?_
    intro i _
    split
    next h => exact congrArg (fun b => ((f b).run (a i)).2) h.symm
    rfl
  have y : (ask m f).cost a S=S.card+∑ i ∈ S, c i := by
    change ∑ i ∈ S, ((ask m f).run (a i)).2=_
    simp only [run,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.add_comm _ _
  rw [y,e,e,e,e,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply Nat.add_le_add_left
  refine sum_le_sum ?_
  intro i _
  split_ifs <;> omega

end Plan

end Books.Sections.Policy

end Hex.Honey
