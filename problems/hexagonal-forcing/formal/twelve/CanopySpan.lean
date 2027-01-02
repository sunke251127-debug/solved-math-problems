import EstuaryLimit
import CanopyName
import CanopyOrder15
import CanopyOrder16
import CanopyOrder19
import CanopyOrder20
import CanopyOrder23

/-! The finite set of orders admitting reconstruction and the four arithmetic progressions in its complement. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Canopy
open Estuary
variable {r u v : D.Area} {w : List ℕ} {S : List D.Area} {n m z : ℕ}


def tests (k : ℕ) : List ℕ :=
  match k with
  | 15 => K15.assays
  | 16 => K16.assays
  | 19 => K19.assays
  | 20 => K20.assays
  | 23 => K23.assays
  | _ => readings k

theorem positive (h : 3≤k) (s : Admissible k) :
    Sufficient k (tests k) ∧ Reconstructs k := by
  rcases s with b|rfl|rfl|rfl|rfl|rfl
  · have e : tests k=readings k := by
      unfold tests
      split <;> first | rfl | omega
    rw [e]
    exact by_order h b
  · exact K15.known
  · exact K16.known
  · exact K19.known
  · exact K20.known
  exact K23.known

theorem bounds (h : 3≤k) (s : Admissible k) :
    (tests k).length≤7 ∧ (14≤k → (tests k).length≤4) := by
  rcases s with b|rfl|rfl|rfl|rfl|rfl
  · have e : tests k=readings k := by
      unfold tests
      split <;> first | rfl | omega
    rw [e]
    exact ⟨(short_queries h b).1,by omega⟩
  all_goals decide +kernel

theorem complement (g : ¬Admissible k) :
    ∃ n : ℕ, k=14+4*n ∨ k=17+4*n ∨ k=24+4*n ∨ k=27+4*n := by
  unfold Admissible at g
  have j : k%4=2 ∨ k%4=1 ∨ k%4=0 ∨ k%4=3 := by omega
  rcases j with t|t|t|t
  · exact ⟨(k-14)/4,by omega⟩
  · exact ⟨(k-17)/4,by omega⟩
  · exact ⟨(k-24)/4,by omega⟩
  exact ⟨(k-27)/4,by omega⟩

theorem no_confusion (h : 3≤k) (s : Reconstructs k) : ¬Confusion k := by
  rintro ⟨D,E,p,q,w,z⟩
  apply z
  rw [s p q,funext_iff]
  simp_rw [Shores.exact_count (D:=D) h p,Shores.exact_count (D:=E) h q] at w
  exact w

theorem no_finite (h : 3≤k) (c : Confusion k) (l : List ℕ) : ¬Sufficient k l := by
  obtain ⟨D,E,p,q,w,z⟩ := c
  simp_rw [Shores.exact_count (D:=D) h p,Shores.exact_count (D:=E) h q] at w
  exact fun s => z ((s p q).mpr (fun m _ => w m))

end Canopy

end Hex.Honey.Books
