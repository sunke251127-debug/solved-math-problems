import HarborGround
import TreeRecovery

/-! An independent invariant. Count cells lying in five-cell regions. It is additive on separated sets and is determined by every numbering of the weighted tree. -/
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

noncomputable def small (A : Finset Pt) : ℕ :=
  ∑ x ∈ A, if (component A x).card=5 then 1 else 0

noncomputable def counter (A : Finset Pt) := small (ground A)

theorem Apart.left (h : Apart A B) (m : x ∈ A) :
    component (A ∪ B) x=component A x := by
  obtain ⟨a,b,c,d⟩ := flooded m
  refine flood a (b.trans subset_union_left) c ?_
  intro p u q v w
  exact d _ u _ ((mem_union.mp v).resolve_right fun l => h.2 p (b u) q l w) w

theorem Apart.add (h : Apart A B) : small (A ∪ B)=small A+small B := by
  have j : Apart B A := ⟨h.1.symm,fun p m q n w => h.2 q n p m w.symm⟩
  rw [small,sum_union h.1]
  congr 1
  · exact sum_congr rfl fun x m => by rw [h.left m]
  rw [union_comm]
  exact sum_congr rfl fun x m => by rw [j.left m]

theorem Dock.count (b : Dock A B o) (a : Good (A ∪ B)) (h : X ∈ windows (A ∪ B))
    (e : o ∈ X) (v : Good A) (y : Y ∈ windows A) (g : o ∈ Y) (i : X ∩ A=Y) :
    counter (A ∪ B)=counter A+small (Harbors.remain B X o) := by
  obtain ⟨j,w⟩ := b.rest a h e
  rw [counter,counter,j,w.add,v.rest y g,same_remain i]

def value (n : ℕ) : ℕ := if n=5 then n else 0

theorem counter_world (hk : 3≤k) (a : Optimal D.A k) :
    counter D.A=∑ i : D.Area, value i.val.card := by
  have e : ground D.A=(univ : Finset D.Area).biUnion (fun i => i.val) := by
    rw [ground_eq (by omega) a]
    exact (regions_all D.rest).symm
  unfold counter small
  conv => lhs;arg 1;rw [e]
  rw [sum_biUnion]
  · refine sum_congr rfl ?_
    intro i _
    calc
      _ = ∑ _ ∈ i.val, (if i.val.card=5 then 1 else 0 : ℕ) :=
            sum_congr rfl fun x m => by rw [pin_region (i:=i) (by omega) a m]
      _ = _ := by by_cases b : i.val.card=5 <;> simp [value,b]
  exact fun i _ j _ r => apart_cells ((regions D.rest).sep r)

theorem numbered {w : List ℕ} (hk : 3≤k) (a : Optimal D.A k) (P : Books.Numbering D w) :
    counter D.A=∑ p ∈ range w.length, value (Books.atSize w p) := by
  rw [counter_world hk a]
  apply sum_bij (fun i _ => P.idx i)
  · exact fun i _ => mem_range.mpr (P.loc i)
  · exact fun _ _ _ _ e => P.inj e
  · intro j m
    obtain ⟨i,b⟩ := P.full j (mem_range.mp m)
    exact ⟨i,mem_univ _,b⟩
  exact fun i _ => congrArg value (P.cell i).symm

end Harbors

end Hex.Honey
