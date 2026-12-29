import Relative

/-! A six-cell terminal with an ordered pair of zero-defect contacts.
The two visible pairs are allowed to overlap. The trial at (1,1)
uses only the no-hole condition on the terminal. -/
namespace Hex.Honey.Grow
open Finset Seat
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

structure Triple where
  room : List Pt
  west : Seat
  east : Seat

def ringTest (B : List Pt) : Bool :=
  ((List.finRange 6).all fun i => decide ((1,1)+dir i ∈ B)) == false ||
    decide ((1,1) ∈ B)

def prongs (B : List Pt) : List Seat :=
  B.flatMap fun p => ([0,2,4] : List I).filterMap fun j =>
    let s := post p j
    if hi s ∈ B ∧ s.pose.map (2,-1) ∉ B ∧ s.pose.map (-1,2) ∉ B ∧
        endsAt B s=true then some s else none

def certifiedTriples (T : List Triple) (B : List Pt) : Bool :=
  let L := prongs B
  L.all fun s => L.all fun u =>
    if s.1 ≠ u.1 ∧ ¬Adj s.1 u.1 ∧ evenTest B=true ∧ ringTest B=true then
      T.any fun V => decide (s=V.west ∧ u=V.east) && same B V.room
    else true

def trineStep (T : List Triple) (L : List Pt) : Bool :=
  (expandPair L).all fun U => (expandPair U).all (certifiedTriples T)

structure Hook (A : Finset Pt) (s : Seat) : Prop where
  hue : tint s.2=true
  away : s.1 ≠ 0
  gap : ¬ Adj 0 s.1
  off : s.1 ∉ A
  contact : nbr s.1 ∩ A={lo s,hi s}
  wl : s.pose.map (2,-1) ∉ A
  wr : s.pose.map (-1,2) ∉ A

variable {A : Finset Pt} {B : List Pt} {s u : Seat} {T : List Triple}

theorem noRing (w : Flat B.toFinset) : ringTest B=true := by
  unfold ringTest
  cases e : (List.finRange 6).all (fun i => decide ((1,1)+dir i ∈ B)) with
  | false => rfl
  | true =>
    change decide ((1,1) ∈ B)=true
    apply decide_eq_true
    apply List.mem_toFinset.mp
    apply w.surround
    rintro _ ⟨i,rfl⟩
    exact List.mem_toFinset.mpr (of_decide_eq_true
      (List.all_eq_true.mp e i (List.mem_finRange i)))

theorem prongs_complete (h : Hook B.toFinset s) : s ∈ prongs B := by
  obtain ⟨u,n,b,v,p,r,l⟩ := h
  have y : lo s ∈ B ∧ hi s ∈ B := by
    have f : ({lo s,hi s} : Finset Pt) ⊆ B.toFinset := p ▸ inter_subset_right
    exact ⟨List.mem_toFinset.mp (f (mem_insert_self ..)),List.mem_toFinset.mp (f (by simp))⟩
  have test : endsAt B s=true := by
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨u,n,b,fun x => v (List.mem_toFinset.mpr x),y.2⟩,
      List.all_eq_true.mpr (fun d o => decide_eq_true (fun r => ?_))⟩
    have k := mem_inter.mpr ⟨mem_nbr.mpr r,List.mem_toFinset.mpr o⟩
    rwa [p,mem_insert,mem_singleton] at k
  have e : ∀ i : I, tint i=true → i ∈ ([0,2,4] : List I) := by decide +kernel
  have f : post (lo s) s.2=s := Prod.ext (add_sub_cancel_right ..) rfl
  refine List.mem_flatMap.mpr ⟨_,y.1,List.mem_filterMap.mpr ⟨s.2,e _ u,?_⟩⟩
  simp only [f,if_pos (show hi s ∈ B ∧ s.pose.map (2,-1) ∉ B ∧ s.pose.map (-1,2) ∉ B ∧
    endsAt B s=true from ⟨y.2,fun x => r (List.mem_toFinset.mpr x),
      fun x => l (List.mem_toFinset.mpr x),test⟩)]

theorem inspect_trine (w : Flat B.toFinset) (a : Balanced B.toFinset)
    (x : Hook B.toFinset s) (y : Hook B.toFinset u) (l : s.1 ≠ u.1) (g : ¬ Adj s.1 u.1)
    (c : certifiedTriples T B=true) :
    ∃ R ∈ T, B.toFinset=R.room.toFinset ∧ s=R.west ∧ u=R.east := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp c s
    (prongs_complete x)) u (prongs_complete y)
  rw [if_pos ⟨l,g,(even_iff _).mpr a,noRing w⟩] at h
  obtain ⟨R,m,n⟩ := List.any_eq_true.mp h
  obtain ⟨e,p⟩ := Bool.and_eq_true_iff.mp n
  exact ⟨R,m,same_iff.mp p,of_decide_eq_true e⟩

theorem trine_complete {S : Stock}
    (layer : (newRooms.all fun B => S.any (same B))=true)
    (check : S.all (trineStep T)=true)
    (w : Flat A) (a : A.card=6) (z : 0 ∉ A) (e : nbr 0 ∩ A=basePair.toFinset)
    (v : Balanced A) (x : Hook A s) (y : Hook A u) (l : s.1 ≠ u.1) (g : ¬ Adj s.1 u.1) :
    ∃ R ∈ T, A=R.room.toFinset ∧ s=R.west ∧ u=R.east := by
  have r (p) (h : p ∈ A) (b : Adj 0 p) : p ∈ basePair :=
    List.mem_toFinset.mp (e ▸ mem_inter.mpr ⟨mem_nbr.mpr b,h⟩)
  have n : basePair.toFinset ⊆ A := e ▸ inter_subset_right
  have b : basePair.toFinset.card=2 := by decide +kernel
  obtain ⟨B,m,y',w',x'⟩ := expand_complete w.linked z r Subset.rfl n (by omega)
  obtain ⟨C,d,f,h,t⟩ := expand_complete w.linked z r y' w' (by omega)
  obtain ⟨L,p,q⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp layer C (List.mem_flatMap.mpr ⟨B,m,d⟩))
  rw [same_iff.mp q] at f h t
  obtain ⟨P,m₁,f₁,h₁,t₁⟩ := expand_complete w.linked z r f h (by omega)
  obtain ⟨Q,m₂,_,h₂,t₂⟩ := expand_complete w.linked z r f₁ h₁ (by omega)
  have eq := (eq_of_subset_of_card_le h₂ (by omega)).symm
  subst A
  exact inspect_trine w v x y l g
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check _ p) _ m₁) _ m₂)

end Hex.Honey.Grow
