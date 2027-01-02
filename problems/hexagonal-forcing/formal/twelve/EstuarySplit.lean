import EstuaryFilter
import FrameRelabel

/-! Disconnected records come with a nonconstant cut of the area numbers, constant on every listed terminal. Such a split contradicts connectivity of an actual system. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ}

def separated (w : List ℕ) (L : Ledger) (S : List ℕ) :=
  (∃ i ∈ List.range w.length, i ∈ S) ∧
  (∃ j ∈ List.range w.length, j ∉ S) ∧
  ∀ s ∈ L, ∀ i ∈ s.map Prod.fst, ∀ j ∈ s.map Prod.fst, i ∈ S ↔ j ∈ S

instance (w : List ℕ) (L : Ledger) (S : List ℕ) : Decidable (separated w L S) := by
  unfold separated
  infer_instance

theorem cannot_split (P : Numbering D w) (hk : 3≤k) (a : Optimal D.A k)
    (e : stack L=actualBook P) {S : List ℕ} (r : separated w L S) : False := by
  obtain ⟨⟨x,h,m⟩,⟨y,t,n⟩,r⟩ := r
  obtain ⟨i,rfl⟩ := P.full x (List.mem_range.mp h)
  obtain ⟨j,rfl⟩ := P.full y (List.mem_range.mp t)
  apply n
  apply D.all_linked (fun z => P.idx z ∈ S) _ i (mem_univ _) m j (mem_univ _)
  intro u _ v _ l p q
  obtain ⟨s,h,f⟩ := from_gate P e ((shared_iff hk a).mpr (D.at_joint.mp p).2)
  exact r s h _ ((hit_iff P f u).mpr (touches p)) _ ((hit_iff P f v).mpr (touches q))

abbrev Ticket := Ledger × Option Ledger × List ℕ

def test (R : List Frame) (w : List ℕ) (x : Ticket) : Prop :=
  match x.2.1 with
  | some L => good R w (x.1,L,x.2.2)
  | none => separated w x.1 x.2.2

instance (R : List Frame) (w : List ℕ) (x : Ticket) : Decidable (test R w x) := by
  unfold test
  split <;> infer_instance

theorem of_ticket {R : List Frame} {u : Option Ledger} {S : List ℕ} (P : Numbering D w)
    (hk : 3≤k) (a : Optimal D.A k) (e : stack L=actualBook P)
    (v : test R w (L,u,S)) : ∃ x ∈ R, Realizes D x := by
  cases u with
  | none => exact (cannot_split P hk a e (S:=S) v).elim
  | some y =>
    obtain ⟨l,t,d⟩ := (show good R w (L,y,S) from v)
    exact ⟨_,l,change P t,d.trans ((congrArg (Multiset.map (rekey S)) e).trans
      (altered P t).symm)⟩

end Estuary

end Hex.Honey.Books
