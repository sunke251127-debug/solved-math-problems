import TideCriterion

/-! A single integer determines the order, total defect, negative count and all three terminal counts. Block increments 20 and 32 have different advantages for nonnegative weights. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}

theorem fast : Separates (1,1,6) := sound (by decide +kernel)

theorem small : Separates (3,3,4) := sound (by decide +kernel)

theorem signed : Separates (3,3,-2) := sound (by decide +kernel)

theorem fuller {s : Scale} (p : Separates s) (hk : 3≤k) (a : Optimal D.A k)
    (hj : 3≤j) (b : Optimal E.A j) :
    points s D.A=points s E.A ↔ k=j ∧
      (∑ i, (D.figures i).D)=(∑ i, (E.figures i).D) ∧
      D.losses.card=E.losses.card ∧
      (D.forks 1).card=(E.forks 1).card ∧ (D.forks 2).card=(E.forks 2).card ∧
      (D.forks 3).card=(E.forks 3).card := by
  constructor
  · intro e
    obtain ⟨rfl,h⟩ := p hk a hj b e
    simp only [tag,Prod.mk.injEq] at h
    have x := D.end_tally hk a
    have y := E.end_tally hj b
    omega
  rintro ⟨rfl,d,l,_,_,v⟩
  have h : tag D k=tag E k := by simp only [tag,d,l,v]
  rw [affine hk a,affine hj b,h]

theorem score_formula (A : Finset Pt) :
    points (1,1,6) A=entries A+5*(regular A-(read A 2).card) := by
  simp only [points,dot,buckets]
  omega

theorem rare_formula (A : Finset Pt) :
    points (3,3,-2) A=3*entries A-5*(regular A-(read A 2).card) := by
  simp only [points,dot,buckets]
  omega

end Shores.Grading

end Hex.Honey
