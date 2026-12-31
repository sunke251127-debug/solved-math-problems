import SurfFans
import TreeRecovery

/-! An invariant of the weighted tree. Count the cells in regions with exactly four shared contacts. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

open Books

def mark (x p : ℕ) := if ports x=p+4 then 1 else 0

def bright (C : Finset Pt) (W : Finset (Finset Pt)) := mark C.card (pend W C)

noncomputable def lit (G : Finset Pt) (W : Finset (Finset Pt)) :=
  ∑ x ∈ G, bright (component G x) W

noncomputable def beacon (A : Finset Pt) := lit (ground A) (windows A)

def mass4 (x d : ℕ) := x * mark x (ports x-d)

theorem beacon_world (hk : 3≤k) (a : Optimal D.A k) :
    beacon D.A=∑ i : D.Area, mass4 i.val.card (D.joint i).card := by
  have e : ground D.A=(univ : Finset D.Area).biUnion (fun i => i.val) := by
    rw [ground_eq (by omega) a]
    exact (regions_all D.rest).symm
  unfold beacon lit
  conv => lhs;arg 1;rw [e]
  rw [sum_biUnion]
  · refine sum_congr rfl ?_
    intro i _
    calc
      _ = ∑ _ ∈ i.val, bright i.val (windows D.A) :=
            sum_congr rfl fun x m => by rw [pin_region (i:=i) (by omega) a m]
      _ = _ := by
        rw [sum_const,smul_eq_mul,bright,pend_eq hk a,mass4]
  exact fun i _ j _ r => apart_cells ((regions D.rest).sep r)

theorem from_book {w : List ℕ} (P : Numbering D w) (hk : 3≤k) (a : Optimal D.A k)
    (i : D.Area) :
    ((actualBook P).map (contribution (fun _ => 1) (P.idx i))).sum=(D.joint i).card := by
  rw [actualBook,Multiset.map_map]
  change (∑ t ∈ Books.both D, contribution (fun _ => 1) (P.idx i) (record P t))=_
  have e : ((Books.both D).filter fun t => i ∈ D.adjacentAreas t)=D.joint i := by
    ext t
    rw [mem_filter,Estuary.shared_iff hk a,D.at_area,D.at_joint,and_comm]
  simp_rw [single_term]
  rw [← sum_filter,e]
  simp

theorem bright_list {w : List ℕ} (hk : 3≤k) (a : Optimal D.A k) (P : Numbering D w) :
    beacon D.A=∑ p ∈ range w.length, mass4 (atSize w p)
      (((actualBook P).map (contribution (fun _ => 1) p)).sum) := by
  rw [beacon_world hk a]
  apply sum_bij (fun i _ => P.idx i)
  · exact fun i _ => mem_range.mpr (P.loc i)
  · exact fun _ _ _ _ e => P.inj e
  · intro j m
    obtain ⟨i,b⟩ := P.full j (mem_range.mp m)
    exact ⟨i,mem_univ _,b⟩
  intro i _
  rw [P.cell,from_book P hk a]

theorem beacon_tree (a : Good D.A) (b : Good E.A) (h : CommonTree D E) :
    beacon D.A=beacon E.A := by
  obtain ⟨k,hk,u⟩ := a
  obtain ⟨l,hl,v⟩ := b
  obtain ⟨w,P,Q,d⟩ := h
  rw [bright_list hk u P,bright_list hl v Q,d]

end Harbors

end Hex.Honey
