import CanopyBook
import EstuaryDetect

/-! Proved enumeration by growth, followed by a checkable relabeling of each complete program. -/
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
variable {L : List (ℕ × ℕ)} {p : ℕ}


def batch (u : Profile) : List Frame := (enumerate u.1 u.2.1 u.2.2).map program

def generated (k : ℕ) := (profiles k).flatMap batch

theorem exhaust (h : 7≤k) (m : (k-3)%4≤1) : Covers k (generated k) := by
  intro D a
  obtain ⟨r,c,s⟩ := center a h m
  obtain ⟨S,L,v,e,n⟩ := c.complete
  refine ⟨_,List.mem_flatMap.mpr ⟨shape D r,s,?_⟩,v.realized c e n⟩
  exact List.mem_map.mpr ⟨_,v.plan c n,rfl⟩

abbrev Move := Frame × Ledger × List ℕ

def correct (R : List Frame) (t : Move) := good R t.1.1 (t.1.2,t.2.1,t.2.2)

instance (R : List Frame) (t : Move) : Decidable (correct R t) := by
  unfold correct
  infer_instance

theorem covered {R : List Frame} {U : List Move} (h : 7≤k) (m : (k-3)%4≤1)
    (e : U.map Prod.fst=generated k) (g : ∀ t ∈ U, correct R t) : Covers k R := by
  intro D a
  obtain ⟨x,b,v⟩ := exhaust h m a
  rw [← e] at b
  obtain ⟨⟨⟨w,L⟩,M,P⟩,l,rfl⟩ := List.mem_map.mp b
  obtain ⟨Q,u⟩ := v
  obtain ⟨p,t,d⟩ := (show good R w (L,M,P) from g _ l)
  exact ⟨_,p,change Q t,d.trans ((congrArg (Multiset.map (rekey P)) u).trans
    (altered Q t).symm)⟩

end Canopy

end Hex.Honey.Books
