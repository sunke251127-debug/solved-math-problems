import FrameReady

/-! A single common terminal suffices to join two regions. The
odd-sided terminal has no credit, so its clip supplies a fixed cost. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
variable {A S X Y : Finset Pt} {b : Bool} {k l : ℕ}

structure BaseCost (A S : Finset Pt) (b : Bool) (k : ℕ) : Prop where
  flat : Flat A
  one : Flat S
  sub : S ⊆ A
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧ Held P (verts S) ∧
    Permits P (verts S) b ∧ FixedCost P (verts S) k

theorem BaseCost.join (a : BaseCost A S b k) (x : Limb S X b l)
    (u : Apart (A \ S) X) (p : 1 ≤ k+l) (c : A.card+X.card=H (k+l)) :
    Optimal (A ∪ X) (k+l) := by
  obtain ⟨P,w,pf,h,z,cost⟩ := a.witness
  obtain ⟨Q,v,qf,s1,c1⟩ := x.witness
  have d := CommonDisk.meet a.one a.sub u
  have e : A ∪ (S ∪ X)=A ∪ X := by rw [← union_assoc,union_eq_left.mpr a.sub]
  have f := d.join a.flat x.flat
  rw [e] at f
  have i := d.overlap_at w v pf qf h s1
  have t := i.add (Z:=∅) z (by simpa using cost) c1 (by simp) (by simp)
  have j := overlay_cells (U:=verts S) w v
  rw [e] at j
  exact needed_optimum p (by rw [card_union_of_disjoint (disjoint_patch x.clear u),c])
    f j i.perfect t.need

namespace QuotientData
variable {h n m d : ℕ} {L : List Pt} {T : QuotientData h n m d}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i : Fin m} {s : Seat}

theorem CenterTable.base_cost (z : T.CenterTable L R hop)
    (p : T.Socket (Seat.cap s).toFinset i) (a : simple R i (!tint s.2))
    (U : List (Row m)) (v : Floor R (fullMask m) (neither i i) k U=true)
    (ls : ∀ p ∈ Seat.cap s, p ∈ L) : BaseCost L.toFinset (Seat.cap s).toFinset (tint s.2) k := by
  refine ⟨z.flat,p.flat,fun _ w => List.mem_toFinset.mpr (ls _ (List.mem_toFinset.mp w)),
    _,T.toLayout.exact_cells z.layout,T.toMesh.physical z.good.valid,
    T.socket_held z.good p,?_,?_⟩
  · simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths p a
  simpa only [union_idempotent] using T.fixed_two z.good z.law z.paths p p v

end QuotientData
end Hex.Honey
