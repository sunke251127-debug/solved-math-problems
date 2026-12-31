import TrineStock

/-! A small, deliberately one-sided obstruction. In the chart of
a positive-defect region, some stamp occurs outside its clipped body. -/
namespace Hex.Honey.Grow
open Finset Seat
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

def stamps3 : Stock :=
  [[(-2,1)],[(1,-2)],[(-2,2),(4,-2)],[(-2,2),(5,-2)],
    [(-2,3),(3,-2)],[(-2,4),(2,-2)],[(-2,5),(2,-2)]]

def forkRight : List Pt := [(1,-2),(2,-2),(3,-1)]
def forkLeft : List Pt := [(-2,1),(-2,2),(-1,3)]
def forkBack : List Pt := [(2,-2),(3,-2),(3,-1),(-2,2),(-2,3),(-1,3)]

def skip3 (p q : Pt) : Bool := decide (p≠q ∧ ¬Adj p q)
def open3 (B : List Pt) (s : Seat) (p : Pt) :=
  (s.1::(0,0)::B).all (skip3 p)

def fences (B : List Pt) (s u : Seat) : Stock :=
  let K := u.1::(0,0)::B
  let G := if s.pose.map (2,0) ∈ K ∧ s.pose.map (0,2) ∈ K then [forkBack] else []
  (forkRight::forkLeft::G).map fun g => (g.map s.pose.map).filter (open3 B u)

def beyond3 (R : Triple) (p q : Pt) : List Pt :=
  p::q::R.west.1::R.east.1::R.room.filter (fun x => decide (x ∉ basePair))

def pattern3 (R : Triple) : Bool :=
  (fences R.room R.west R.east).any fun L =>
    (fences R.room R.east R.west).any fun M =>
      L.all fun p => M.all fun q =>
        if skip3 p q=true then
          stamps3.any fun S => S.all fun x => decide (x ∈ beyond3 R p q)
        else true

theorem stamp_checked : tripods.all pattern3=true := by decide +kernel

theorem stamp_applies {R : Triple} {P Q : Pt → Prop} (m : R ∈ tripods)
    (l : ∀ L ∈ fences R.room R.west R.east, ∃ p ∈ L, P p)
    (r : ∀ M ∈ fences R.room R.east R.west, ∃ q ∈ M, Q q)
    (d : ∀ p q, P p → Q q → skip3 p q=true) :
    ∃ p q, P p ∧ Q q ∧ ∃ S ∈ stamps3, ∀ x ∈ S, x ∈ beyond3 R p q := by
  obtain ⟨L,a,b⟩ := List.any_eq_true.mp (List.all_eq_true.mp stamp_checked R m)
  obtain ⟨M,u,v⟩ := List.any_eq_true.mp b
  obtain ⟨p,y,f⟩ := l _ a
  obtain ⟨q,z,g⟩ := r _ u
  have h := List.all_eq_true.mp (List.all_eq_true.mp v p y) q z
  rw [if_pos (d p q f g)] at h
  obtain ⟨S,e,j⟩ := List.any_eq_true.mp h
  exact ⟨_,_,f,g,S,e,fun x w => of_decide_eq_true (List.all_eq_true.mp j x w)⟩

end Hex.Honey.Grow
