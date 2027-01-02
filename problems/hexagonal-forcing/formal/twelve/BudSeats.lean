import ShoreJoint
import BudCarry

/-! Each complete two-cell socket with only its dock occupied is an actual two-cell side. A finite list certifies several disjoint sockets at once. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Shores

theorem small_flag (s : Seat) : Flag s.1 (cap s) := by
  have h : Hooks 0 basePair.toFinset ([] : List Pt).toFinset :=
    from_print (u:=([(0,0),(0,1)],[(1,0)])) (g:=⟨(1,0),2,true⟩) (by decide +kernel)
  have e := (h.turn s).1
  simpa [turned,cap] using e

theorem links (s : Seat) : Meets (cap s) := by
  intro R v x i p y w
  have d : Adj s.lo s.hi := next_adj _ _
  have m := i
  have l := w
  simp only [cap,Seat.cap,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at i w
  rcases i with rfl|rfl <;> rcases w with rfl|rfl
  · exact p
  · exact v _ m _ l d p
  · exact v _ m _ l d.symm p
  exact p

theorem Posts.small (a : Posts D s) (m : cap s ⊆ D.toFinset) :
    cap s ∈ read D.toFinset 2 :=
  mem_read.mpr ⟨a.2.2.2.2,s.1,m,a.1,a.2.1,links _,a.2.2.2.1,small_flag _⟩

def caps (C : List Seat) := (C.map cap).toFinset

def Buds (D : List Pt) (U : Finset Pt) (n : ℕ) (C : List Seat) :=
  n≤(caps C).card ∧ U ⊆ D.toFinset ∧
  (∀ s ∈ C, Posts D s ∧ cap s ⊆ U) ∧
    ∀ S ∈ caps C, ∀ T ∈ caps C, S≠T → ∀ x ∈ S, x ∉ T

instance (D : List Pt) (C : List Seat) (U : Finset Pt) (n : ℕ) :
    Decidable (Buds D U n C) := by
  unfold Buds
  infer_instance

variable {C : List Seat}

theorem Buds.side (h : Buds D U n C) (v : S ∈ caps C) :
    S ∈ read D.toFinset 2 ∧ S ⊆ U := by
  unfold caps at v
  obtain ⟨s,i,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp v)
  obtain ⟨z,f⟩ := h.2.2.1 s i
  exact ⟨z.small (f.trans h.2.1),f⟩

theorem Buds.all (h : Buds D U n C) : Yield D.toFinset U 2 n := ⟨_,h.1,fun _ => h.side⟩

theorem Buds.two (h : Buds D D.toFinset (n+2) C) (i : s ∈ C) (j : t ∈ C) :
    Yield D.toFinset (D.toFinset \ (cap s ∪ cap t)) 2 n := by
  let V := ((caps C).erase (cap s)).erase (cap t)
  have w : n ≤ V.card := by
    unfold V
    have := h.1
    have a : cap s ∈ caps C := List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,i,rfl⟩)
    by_cases e : cap t ∈ (caps C).erase (cap s)
    · rw [card_erase_of_mem e,card_erase_of_mem a];omega
    rw [erase_eq_of_notMem e,card_erase_of_mem a]
    omega
  refine ⟨V,w,?_⟩
  intro S v
  obtain ⟨b,a⟩ := mem_erase.mp v
  obtain ⟨d,x⟩ := mem_erase.mp a
  obtain ⟨r,u⟩ := h.side x
  refine ⟨r,fun y z => mem_sdiff.mpr ⟨u z,?_⟩⟩
  intro e
  rcases mem_union.mp e with q|q
  · exact h.2.2.2 _ x _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,i,rfl⟩)) d _ z q
  exact h.2.2.2 _ x _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,j,rfl⟩)) b _ z q

end Grow.Saddle.Gauge

end Hex.Honey
