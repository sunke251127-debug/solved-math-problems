import LeafReal

/-! Enumerating the four-cell room of a two-way joint. A fixed pair is
extended twice. Either endpoint can be shared by the two visible pairs. -/
namespace Hex.Honey
open Finset
namespace Grow
open Seat

def basePair : List Pt := [(1,0),(0,1)]

def expandPair (B : List Pt) : Stock :=
  B.flatMap fun p => (List.finRange 6).filterMap fun i =>
    let q := p+dir i
    if q ∉ B ∧ q ≠ 0 ∧ ¬Adj 0 q then some (q::B) else none

def newRooms : Stock := (expandPair basePair).flatMap expandPair

structure Link where
  room : List Pt
  side : Seat
  deriving DecidableEq

def post (p : Pt) (j : I) : Seat := (p-dir j,j)
def endsAt (B : List Pt) (s : Seat) : Bool :=
  decide (tint s.2=true ∧ s.1 ≠ 0 ∧ ¬ Adj 0 s.1 ∧ s.1 ∉ B ∧ hi s ∈ B) &&
    B.all fun u => decide (Adj s.1 u → u=lo s ∨ u=hi s)

def joists (B : List Pt) : List Link :=
  if Seat.evenTest B then B.flatMap fun p => (List.finRange 6).filterMap fun j =>
    if endsAt B (post p j) then some ⟨B,post p j⟩ else none
  else []

def allLinks := newRooms.flatMap joists

variable {A : Finset Pt} {B : List Pt} {s : Seat}

theorem expand_complete (l : Meets A)
    (z : 0 ∉ A) (r : ∀ x ∈ A, Adj 0 x → x ∈ basePair)
    (n : basePair.toFinset ⊆ B.toFinset) (m : B.toFinset ⊆ A)
    (f : B.toFinset.card < A.card) :
    ∃ E ∈ expandPair B, basePair.toFinset ⊆ E.toFinset ∧ E.toFinset ⊆ A ∧
      E.toFinset.card=B.toFinset.card+1 := by
  have w : B.toFinset.Nonempty := ⟨(1,0),n (by simp [basePair])⟩
  obtain ⟨x,u,p,h,k,⟨j,a⟩⟩ := extend_core l w m (fun v => by rw [v] at f;omega)
  subst p
  have d : x+dir j ∉ B := fun v => k (List.mem_toFinset.mpr v)
  have t : x+dir j ≠ 0 := fun v => z (v ▸ h)
  have e : ¬ Adj 0 (x+dir j) := fun o => k (n (List.mem_toFinset.mpr (r _ h o)))
  refine ⟨(x+dir j)::B,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨x,List.mem_toFinset.mp u,List.mem_filterMap.mpr
      ⟨j,List.mem_finRange _,by simp [d,t,e]⟩⟩
  rw [List.toFinset_cons,card_insert_of_notMem k]
  exact ⟨n.trans (subset_insert _ _),insert_subset h m,rfl⟩

theorem room_complete (l : Meets A) (a : A.card=4) (z : 0 ∉ A)
    (e : nbr 0 ∩ A=basePair.toFinset) : ∃ B ∈ newRooms, A=B.toFinset := by
  have r (x) (h : x ∈ A) (b : Adj 0 x) : x ∈ basePair :=
    List.mem_toFinset.mp (e ▸ mem_inter.mpr ⟨mem_nbr.mpr b,h⟩)
  have n : basePair.toFinset ⊆ A := e ▸ inter_subset_right
  have s : basePair.toFinset.card=2 := by decide +kernel
  obtain ⟨B,m,y,w,x⟩ := expand_complete l z r Subset.rfl n (by omega)
  obtain ⟨C,u,_,h,g⟩ := expand_complete l z r y w (by omega)
  exact ⟨C,List.mem_flatMap.mpr ⟨B,m,u⟩,(eq_of_subset_of_card_le h (by omega)).symm⟩

theorem link_complete (l : Meets A) (a : A.card=4) (z : 0 ∉ A)
    (e : nbr 0 ∩ A=basePair.toFinset) (w : Balanced A)
    (u : tint s.2=true) (n : s.1 ≠ 0) (b : ¬Adj 0 s.1)
    (v : s.1 ∉ A) (p : nbr s.1 ∩ A={lo s,hi s}) :
    ∃ L ∈ allLinks, A=L.room.toFinset ∧ s=L.side := by
  obtain ⟨B,g,rfl⟩ := room_complete l a z e
  have y : lo s ∈ B ∧ hi s ∈ B := by
    have f : ({lo s,hi s} : Finset Pt) ⊆ B.toFinset := p ▸ inter_subset_right
    exact ⟨List.mem_toFinset.mp (f (mem_insert_self ..)),List.mem_toFinset.mp (f (by simp))⟩
  have test : endsAt B s=true := by
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨u,n,b,fun x => v (List.mem_toFinset.mpr x),y.2⟩,
      List.all_eq_true.mpr (fun d o => decide_eq_true (fun r => ?_))⟩
    have k := mem_inter.mpr ⟨mem_nbr.mpr r,List.mem_toFinset.mpr o⟩
    rwa [p,mem_insert,mem_singleton] at k
  refine ⟨⟨B,s⟩,List.mem_flatMap.mpr ⟨_,g,?_⟩,rfl,rfl⟩
  have f : post (lo s) s.2=s := Prod.ext (add_sub_cancel_right ..) rfl
  rw [joists,if_pos ((Seat.even_iff _).mpr w)]
  exact List.mem_flatMap.mpr ⟨_,y.1,List.mem_filterMap.mpr ⟨s.2,List.mem_finRange _,
    by simp [f,test]⟩⟩

end Grow
end Hex.Honey
