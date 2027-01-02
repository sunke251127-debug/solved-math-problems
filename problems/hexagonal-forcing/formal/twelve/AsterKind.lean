import OddBooks
import LedgerSums
import ExternalPair
import StarBranch
import Post2A

/-! At order ten only row 21 has any area with four shared terminals. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
open World Books Grow

namespace Aster
variable {A B : Finset Pt} {D : World} {i j r : D.Area} {t u : D.Gate}
  {s p : Seat} {b : Bool} {F : Chart b} {X Y Z W : List Pt}

def Kind (A : Finset Pt) := Exhibits A (sheet 21)

theorem of_degree (a : Optimal D.A 10) (v : 4≤(D.joint r).card) : Kind D.A := by
  obtain ⟨x,h,w⟩ := cover_shelf D a
  obtain ⟨P,z⟩ := w
  have test : ∀ x ∈ shelf, ∀ j ∈ List.range x.1.length, 4≤degree j x.2 → x=sheet 21 :=
    by decide +kernel
  have l := degree_read P a z r
  have e := test x h (P.idx r) (List.mem_range.mpr (P.loc r)) (l.symm ▸ v)
  unfold Kind
  rw [← e]
  exact by_matching (D:=D) a h ⟨P,z⟩

theorem move (e : Congruent A B) (h : Kind A) : Kind B := by
  obtain ⟨_,g,_⟩ := Books.partition.mp (e.convey h.1)
  have v := unique_frame g h e.symm
  unfold Kind
  rw [← v]
  exact g

abbrev widths := [1,5,10,10,10]
abbrev plan : Ledger := [[(0,0),(1,1)],[(1,1),(2,0)],[(1,1),(3,0)],[(1,1),(4,0)]]

theorem identify (h : Kind D.A) :
    ∃ P : Numbering D widths, stack plan=actualBook P :=
  h.2.2 D rfl

variable (P : Numbering D widths)

theorem pivot (a : Optimal D.A 10) (h : stack plan=actualBook P) (e : P.idx r=1) :
    r ∈ D.hubs ∧ D.joint r=D.split.neighbors r := by
  have m : r.val.card=5 := by rw [← P.cell r,e];rfl
  obtain ⟨_,q,d⟩ := labels D (by decide) a r
  rw [m] at q d
  have g : r ∈ D.hubs := D.atHub.mpr ⟨q.symm,d.symm⟩
  have s := degree_read P a h r
  rw [e] at s
  refine ⟨g,eq_of_subset_of_card_le (filter_subset _ _) ?_⟩
  change (D.figures r).q≤_
  rw [← q,← s]
  decide +kernel

theorem join (a : Optimal D.A 10) (h : stack plan=actualBook P) (e : P.idx r=1)
    {s : Strip} (w : s ∈ plan) (u : stripKey s=record P t)
    (d : P.idx i ∈ s.map Prod.fst) (c : P.idx i≠1) :
    D.JoinAt r i t := by
  have m : ∀ z ∈ plan, z.length=2 ∧ 1 ∈ z.map Prod.fst ∧
      ∀ j ∈ z.map Prod.fst, j≠1 → degree j plan=1 := by decide +kernel
  obtain ⟨l,p,b⟩ := m _ w
  have v : D.numRegion t=2 := by rw [← record_length P,← u,stripKey,Multiset.coe_card,l]
  have j := (hit_iff P u i).mp d
  have z := (hit_iff P u r).mp (e.symm ▸ p)
  have f : (D.joint i).card=1 := (degree_read P a h i).symm.trans (b _ d c)
  have y : t ∈ D.joint i := D.at_joint.mpr ⟨D.at_area.mp j,by omega⟩
  exact ⟨fun g => c ((congrArg P.idx g).trans e),
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr y) (by rw [f,card_singleton])).symm,
    D.at_joint.mpr ⟨D.at_area.mp z,by omega⟩,v⟩

end Aster
end Hex.Honey
