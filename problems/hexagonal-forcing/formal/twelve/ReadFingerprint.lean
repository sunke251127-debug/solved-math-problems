import JointRead

/-! Read the intrinsic key directly from the finite lists of cells and shared labels. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Grow Frontier
open scoped Classical
variable {m n : ℕ} {D : World} {R : Matrix m} {L : List Pt}
variable {u v : V} {p : Pt} {f : V → Fin m}
variable {G : Patches n m} {z : Fin n ≃ D.Area} {Y : Readers n m}
variable {φ : D.Block → Fin m} {U : List Pt}
def readBit (G : Patches n m) (Y : Readers n m) : Bool :=
  (List.finRange n).any fun i =>
    (cells G i).length == 5 && (List.finRange n).any fun j =>
      ((cells G j).length == 10 && (Y j).length == 1) &&
      (Y i).any fun y => (Y j).contains y

def readKey (G : Patches n m) (Y : Readers n m) : Fingerprint :=
  (↑(List.ofFn fun i => ((cells G i).length,(Y i).length)), readBit G Y)

namespace Decoded
variable (d : Decoded z Y φ)
include d

theorem bit_value (h : ∀ i, (cells G i).length=(z i).val.card) :
    readBit G Y=true ↔ HasLeaf D := by
  simp only [readBit,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    beq_iff_eq,h,d.count,List.contains_iff_mem]
  constructor
  · rintro ⟨i,u,j,⟨v,e⟩,b⟩
    exact ⟨_,_,(d.meets (i:=i) (j:=j) (by rintro rfl;omega)).mp b,u,v,e⟩
  rintro ⟨p,q,b,u,v,e⟩
  obtain ⟨i,rfl⟩ := z.surjective p
  obtain ⟨j,rfl⟩ := z.surjective q
  exact ⟨i,u,j,⟨v,e⟩,(d.meets (fun r => b.1 (congrArg z r))).mpr b⟩

theorem unmarked (h : ∀ i, (cells G i).length=(z i).val.card) :
    readKey G Y=intrinsic D := by
  apply Prod.ext
  · have t := map_sizes univ univ z (fun i => ((cells G i).length,(Y i).length)) (dataAt D)
      (fun i _ => mem_univ _) z.injective
      (fun j _ => by obtain ⟨i,rfl⟩ := z.surjective j;exact ⟨i,mem_univ _,rfl⟩)
      (fun i _ => by simp only [h,d.count,dataAt])
    change (↑(List.ofFn fun i => ((cells G i).length,(Y i).length)) : Multiset (ℕ × ℕ))=_
    have u : (univ : Finset (Fin n)).val=(List.finRange n : Multiset (Fin n)) := by
      rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange n)]
    rw [List.ofFn_eq_map,← Multiset.map_coe,← u]
    exact t
  exact Bool.eq_iff_iff.mpr ((d.bit_value h).trans decide_eq_true_iff.symm)

end Decoded

end Hex.Honey.Books
