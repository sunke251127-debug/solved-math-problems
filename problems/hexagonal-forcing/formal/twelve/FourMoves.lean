import StarPairs

/-! Transfer one branch inside the common frame and reuse its index at the transformed socket. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


def Follows (g : Pose) (x y : Panel) :=
  y.ix=x.ix ∧ y.cells.toFinset=x.cells.toFinset.image g.chart.f

def MoveBoard (g : Pose) (L R : List Panel) :=
  ∀ x ∈ L, ∃ y ∈ R, Follows g x y

def moveTest (g : Pose) (L R : List Panel) :=
  L.all fun x => R.any fun y => decide (y.ix=x.ix) && aligned x.cells y.cells g

theorem follows_of_move (v : moveTest g L R=true) : MoveBoard g L R := by
  intro x m
  obtain ⟨y,n,r⟩ := List.any_eq_true.mp (List.all_eq_true.mp v _ m)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp r
  have t := same_iff.mp b
  rw [map_list] at t
  exact ⟨y,n,of_decide_eq_true a,by rw [funext g.action];exact t.symm⟩

theorem Follows.apart (m : Follows g x y) (n : Follows g z w)
    (h : Apart x.cells.toFinset z.cells.toFinset) :
    Apart y.cells.toFinset w.cells.toFinset := by
  apply Apart.back g.chart.inverse
  rw [m.2,n.2,g.chart.unimage,g.chart.unimage]
  exact h

def KeepsHub (g : Pose) := hubCells.toFinset=hubCells.toFinset.image g.chart.f

theorem keeps_of_aligned (v : aligned hubCells hubCells g=true) : KeepsHub g := by
  unfold KeepsHub
  rw [funext g.action,← map_list]
  exact (same_iff.mp v).symm

namespace Quad12

def score (i j k l : ℕ) := i*2197+j*169+k*13+l
def rank (q : Quad12) := score q.a.ix q.b.ix q.c.ix q.d.ix

def lowest (q : Quad12) :=
  decide (q.rank ≤ score q.b.ix q.a.ix q.d.ix q.c.ix ∧
    q.rank ≤ score q.d.ix q.c.ix q.b.ix q.a.ix ∧
    q.rank ≤ score q.c.ix q.d.ix q.a.ix q.b.ix)

theorem follow {a b c d : Panel} (v : KeepsHub g)
    (u : Follows g x a) (r : Follows g y b) (t : Follows g z c) (p : Follows g w d) :
    Congruent (mk x y z w).draw.toFinset (mk a b c d).draw.toFinset := by
  refine ⟨_,g.chart,?_⟩
  simp only [draw,starList,List.toFinset_append,image_union,u.2,r.2,t.2,p.2]
  rw [← show hubCells.toFinset=hubCells.toFinset.image g.chart.f from v]

end Quad12

end Hex.Honey.Grow
