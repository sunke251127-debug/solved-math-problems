import SmallCover
import ClipPaint

/-! Verifiable rejections by a trapped set of empty cells or by unequal
colour classes. Also includes witnesses for positive symmetry tests. -/
namespace Hex.Honey
open Finset
namespace Grow
variable {k : ℕ} {T : Stock} {B : List Pt} {U : List Seat}

def lock (L D : List Pt) (p : Pt) : Bool :=
  decide (p ∈ D ∧ p ∉ L) && D.all fun u =>
    (List.finRange 6).all fun i => decide (u+dir i ∈ L ∨ u+dir i ∈ D)

theorem hole {D p} (z : lock (Seat.model B U) D p=true) : Accept T k B U := by
  let L := Seat.model B U
  have a : p ∈ D ∧ p ∉ L := of_decide_eq_true (Bool.and_eq_true_iff.mp z).1
  intro h
  obtain ⟨q,m,g⟩ := h.1.2.2 p (fun w => a.2 (List.mem_toFinset.mp w)) D.toFinset
  have trapped {v} (w : OutsideWalk L.toFinset p v) : v ∈ D := by
    induction w with
    | start _ => exact a.1
    | @step x y _ e n ih =>
      obtain ⟨i,rfl⟩ := e
      have b := List.all_eq_true.mp (Bool.and_eq_true_iff.mp z).2 _ ih
      have r := List.all_eq_true.mp b i (List.mem_finRange _)
      exact (of_decide_eq_true r).resolve_left (fun u => n (List.mem_toFinset.mpr u))
  exact (m (List.mem_toFinset.mpr (trapped g))).elim

theorem whole_balance {A} (g : Optimal A k) : Balanced A := by
  obtain ⟨M,x⟩ := g.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr g.1,x⟩
  refine colour_eq (E:=D.pairs) ?_ (fun _ m => D.single m)
  intro e a
  exact iff_of_true (edges_ends (D.edge_sub (D.inPairs.mp a))).1
    (edges_ends (D.edge_sub (D.inPairs.mp a))).2

theorem unbalanced (v : Seat.evenTest (Seat.model B U)=false) : Accept T k B U :=
  fun g => by have := (Seat.even_iff _).mpr (whole_balance g);simp [v] at this

def same (L R : List Pt) := (L.all fun x => decide (x ∈ R)) && (R.all fun x => decide (x ∈ L))

theorem same_iff {L R : List Pt} : same L R=true ↔ L.toFinset=R.toFinset := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  rw [Subset.antisymm_iff]
  simp [Finset.subset_iff]

def aligned (L R : List Pt) (g : Pose) := same (L.map g.map) R

theorem aligned_congr {L R : List Pt} {g} (z : aligned L R g=true) :
    Congruent L.toFinset R.toFinset := by
  apply Congruent.pose_iff.mpr
  exact ⟨g,(same_iff.mp z).symm.trans (map_list ..)⟩

theorem accepted {i : ℕ} {L : List Pt} (e : T[i]?=some L)
    (g : Pose) (z : aligned L (Seat.model B U) g=true) : Accept T k B U :=
  fun _ => ⟨L,List.mem_of_getElem? e,aligned_congr z⟩

theorem ruled_out {L : List Pt} (n : ¬Optimal L.toFinset k)
    (g : Pose) (z : aligned L (Seat.model B U) g=true) : Accept T k B U :=
  fun m => (n ((aligned_congr z).symm.convey m)).elim

end Grow
end Hex.Honey
