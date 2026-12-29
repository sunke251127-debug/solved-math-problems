import SideBuffer
import PortExit12
import SeatsReady

/-! Conditions on the two cells left at a socket. A short spanning order checks connectivity after their removal. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T U W X Y : Finset Pt} {P Q R : Patch} {b c d : Bool}


open Grow

structure SafePort (A S : Finset Pt) : Prop where
  n : S.card ≤ 2
  tight : World.SingleSeat S
  part : Meets (A \ S)

theorem insert_attached (a : Meets A) {x y : Pt} (u : y ∈ A) (v : Adj x y) :
    Meets (insert x A) := by
  intro P step z m p q j
  have k : ∀ r ∈ A, ∀ s ∈ A, Adj r s → P r → P s :=
    fun r h s l => step r (mem_insert_of_mem h) s (mem_insert_of_mem l)
  have w : P y := by
    rcases mem_insert.mp m with rfl|m
    · exact step _ (mem_insert_self ..) _ (mem_insert_of_mem u) v p
    exact a P k _ m p y u
  rcases mem_insert.mp j with rfl|j
  · exact step y (mem_insert_of_mem u) _ (mem_insert_self ..) v.symm w
  exact a P k _ u w _ j

def peels : List Pt → Bool
  | [] => true
  | x::xs => (xs.isEmpty || xs.any (fun y => decide (Adj x y))) && peels xs

theorem peels_linked {L : List Pt} (h : peels L=true) : Meets L.toFinset := by
  induction L with
  | nil =>
    intro P step p i
    simp at i
  | cons x L ih =>
    obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp h
    rw [List.toFinset_cons]
    rcases Bool.or_eq_true_iff.mp v with q|q
    · have eq : L=[] := List.isEmpty_iff.mp q
      subst L
      intro P step p i a y j
      simp only [List.toFinset_nil,insert_empty_eq,mem_singleton] at i j
      rwa [j,← i]
    obtain ⟨y,m,d⟩ := List.any_eq_true.mp q
    exact insert_attached (ih w) (List.mem_toFinset.mpr m) (of_decide_eq_true d)

theorem check_safe {H L : List Pt} {s : Seat} (a : peels L=true)
    (w : same L (without H (Seat.cap s))=true)
    (d : ∀ p ∈ Seat.cap s, ∀ q ∈ Seat.cap s, p=q ∨ Adj p q) :
    SafePort H.toFinset (Seat.cap s).toFinset := by
  refine ⟨?_,fun _ h _ t => d _ (List.mem_toFinset.mp h) _ (List.mem_toFinset.mp t),?_⟩
  · rw [Seat.cap_set]
    exact (card_insert_le ..).trans (by simp)
  rw [← without_set,← same_iff.mp w]
  exact peels_linked a

theorem Credit.buffer (a : Credit A S T b c 3) (x : BranchCredit S X b 4)
    (y : BranchCredit T Y c 5) (u : Apart (A \ S) X) (v : Apart (A \ T) Y)
    (h : Apart X Y) (s : SafePort A S) (t : SafePort A T)
    (l : X.card=35) (r : Y.card=44) (z : (A ∪ X ∪ Y).card=101) :
    Buffered (A ∪ X ∪ Y) A := by
  have e : T ⊆ A \ S := fun _ w => mem_sdiff.mpr ⟨a.rsub w,disjoint_right.mp a.separate.disj w⟩
  have f : S ⊆ A \ T := fun _ w => mem_sdiff.mpr ⟨a.lsub w,disjoint_left.mp a.separate.disj w⟩
  apply guard_cover
  intro p i j
  rcases mem_union.mp i with i|i
  · exact ⟨X,(mem_union.mp i).resolve_left j,guard rfl z (by omega) s.n
      (side_meets s.part y.flat.linked e a.two.1) u h⟩
  exact ⟨Y,i,guard (union_right_comm _ _ _) z r.le t.n
    (side_meets t.part x.flat.linked f a.one.1) v h.symm⟩

end Hex.Honey
