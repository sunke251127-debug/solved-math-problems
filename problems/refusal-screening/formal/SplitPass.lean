import SplitClassify

/-! Passing first from a tagged subfamily to its full description, then
from that description back to the original family. -/
namespace Screening.Split.Recovery
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {X T S e f B : Finset α} {x y z : α}
  {H G A : Fam α} {m K s : ℕ} {P : Finset α → Finset α}

theorem tagged_pass (a : Groups X T P m) (cost : X.card+m=K+2) (mp : 2 ≤ m)
    (kp : 1 ≤ K) (sub : fan X T P ⊆ G) (tag : Tagged G (K-1)) : Pass G X T P := by
  intro e p
  obtain ⟨z,zp⟩ := a.some p
  have n : z ∉ X := fun zX => disjoint_left.mp (a.away _ p) zX zp
  have g := sub (mem_fan.mpr ⟨_,p,z,zp,rfl⟩)
  obtain ⟨B,q,d,h⟩ := tag _ g
  have meets : Meets G (insert z B) := by
    intro f fm
    by_cases i : f=insert z e
    · subst f
      exact ⟨z,mem_insert_self ..,mem_insert_self ..⟩
    · obtain ⟨x,xf,xb⟩ := h _ (mem_erase.mpr ⟨i,fm⟩)
      exact ⟨x,xf,mem_insert_of_mem xb⟩
  have ds : Disjoint e (insert z B) := by
    refine disjoint_left.mpr fun x xe xm => ?_
    rcases mem_insert.mp xm with rfl|k
    · exact n ((mem_eligible.mp p).1 xe)
    · exact disjoint_left.mp d (mem_insert_of_mem xe) k
  have eq := forced_proposal a cost mp p (meets.down sub) ds
    ((card_insert_le z B).trans (by omega))
  exact eq ▸ meets

theorem necessary_proposal (a : Groups X T P m) (cost : X.card+m=K+2) (mp : 2 ≤ m)
    (b : Between G X T P) (p : e ∈ eligible X T) (u : z ∈ P e)
    (hit : MinimalHit G S) (inS : z ∈ S) (k : S.card ≤ K) : S=proposal X P e := by
  obtain ⟨f,fm,zf,d⟩ := privateEdge hit inS
  rw [exclusive a b p u fm zf] at d
  have n : z ∉ e := fun m =>
    disjoint_left.mp (a.away _ p) ((mem_eligible.mp p).1 m) u
  rw [erase_insert n] at d
  exact forced_proposal a cost mp p (hit.1.down b.1) d k

theorem transfer [Fintype α] (a : Groups X T P m) (cost : X.card+m=K+2)
    (mp : 2 ≤ m) (big : 4 ≤ X.card) (kp : 1 ≤ K)
    (r : Ranked H 3) (ht : Meets H T) (g : Keeps G H (K-1))
    (tag : Tagged G (K-1)) (sub : fan X T P ⊆ G)
    (all : supp G ⊆ unionMin H K) : Between H X T P := by
  have h := tagged_pass a cost mp kp sub tag
  have b := classify a big h (fun _ p => r _ (g.1 p)) (ht.down g.1) sub
  refine classify a big ?_ r ht (sub.trans g.1)
  intro e p
  obtain ⟨z,u⟩ := a.some p
  have zG : z ∈ supp G :=
    mem_biUnion.mpr ⟨_,sub (mem_fan.mpr ⟨_,p,z,u,rfl⟩),mem_insert_self ..⟩
  obtain ⟨S,j,n,sz⟩ := mem_unionMin.mp (all zG)
  have hit := keepMinimal g j (by omega)
  have eq := necessary_proposal a cost mp b p u hit sz n
  exact eq ▸ j.1

end Screening.Split.Recovery
