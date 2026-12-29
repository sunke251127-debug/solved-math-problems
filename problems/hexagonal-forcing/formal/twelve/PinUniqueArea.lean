import ForkTraces

/-! If a region is a single cell then it is the unique region of positive defect. Every stabilizer element must fix its position. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open Frontier
variable {j : D.Area} {o p : Pt} {L : List Pt}

theorem pinned_cell (hk : 3≤k) (a : Optimal D.A k)
    (y : j.val={p}) (w : D.A=D.A.image g.map) : g.map p=p := by
  have u : D.A=D.A.image g.chart.f := by rw [funext g.action];exact w
  obtain ⟨i,e⟩ := place_area (D:=D) (E:=D) u j
  rw [y,image_singleton,funext g.action] at e
  have b := ((D.area_recognize hk a j).1 (by rw [y,card_singleton])).2
  have c := ((D.area_recognize hk a i).1 (by rw [e,card_singleton])).2
  have eq : i=j := D.positive_unique hk a (r:=j) (i:=i) (by omega) (by omega)
  subst i
  exact singleton_inj.mp (e.symm.trans y)

def CutTest (L : List Pt) (o p : Pt) :=
  p.1≤o.1 ∧ (∀ u ∈ L, 2*p.1-o.1≤u.1) ∧ ∀ j : I, ∀ b : Bool,
    (j=0 ∧ b=false) ∨ (j=3 ∧ b=false) ∨
    ∃ u ∈ L, ((target p p j b).map u).1≤o.1 ∧ (target p p j b).map u ∉ L

theorem off_balance (hk : 3≤k) (a : Optimal D.A k) (y : j.val={p}) (u : CutTest L o p)
    (left : ∀ z ∈ D.A, z.1≤o.1 → z ∈ L) (sub : ∀ z ∈ L, z ∈ D.A)
    (d : L.length<D.A.card) : Asymmetric D.A := by
  intro g w
  have h := pinned_cell hk a y w
  rcases u.2.2 g.turn g.mirror with ⟨r,b⟩|⟨r,b⟩|f
  · rw [Grow.retaining g h,r,b]
    intro x
    simp [Grow.retain,Pose.map,Chart.rot]
  · have q : IsHalfTurn g := ⟨b,r⟩
    rw [q.point] at h
    have z : D.A ⊆ L.toFinset := by
      intro x m
      apply List.mem_toFinset.mpr
      apply left x m
      by_contra! t
      have n : g.map x ∈ D.A := w.symm ▸ mem_image_of_mem _ m
      rw [q.point] at n
      have c := congrArg Prod.fst h
      rw [Prod.fst_sub] at c
      have l := u.1
      have f := u.2.1 _ (left _ n (by rw [Prod.fst_sub];omega))
      rw [Prod.fst_sub] at f
      omega
    exact False.elim ((Nat.not_le_of_lt d) ((card_le_card z).trans (List.toFinset_card_le L)))
  have v : g=target p p g.turn g.mirror := by
    simpa only [h] using mapped g p
  rw [← v] at f
  obtain ⟨x,m,n,i⟩ := f
  exact (i (left _ (w.symm ▸ mem_image_of_mem _ (sub x m)) n)).elim

end Ternary

end Hex.Honey
