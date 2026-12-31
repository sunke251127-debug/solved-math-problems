import SoleStamps

/-! All three components are measured from the trivalent cut outwards. Encode their excess over the minimum component sizes in units of 35. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Single
open World Delta
variable {D : World} {k r h a b c u v w x y z n m : ℕ} {X : Multiset ℕ}

def triple (h a b c : ℕ) : Multiset ℕ := {h-a,h-b,h-c}

def From (h x y z : ℕ) (X : Multiset ℕ) :=
  ∃ i j l : ℕ, h=x+35*i+(y+35*j)+(z+35*l) ∧
    X=triple h (x+35*i) (y+35*j) (z+35*l)

def Group (h r : ℕ) (X : Multiset ℕ) :=
  (r=2 ∧ From h 5 35 35 X) ∨
  (r=3 ∧ (From h 14 35 35 X ∨ From h 27 22 35 X ∨
    From h 5 44 35 X ∨ From h 5 22 57 X))

theorem swap (h a b c : ℕ) : triple h a b c=triple h a c b :=
  congrArg (Multiset.cons _) (Multiset.pair_comm _ _)

def Grows (m x : ℕ) := ∃ i : ℕ, m=x+35*i

theorem grows (p : (m%35)=(x%35)) (g : x≤m) : Grows m x := by
  exact ⟨(m-x)/35,by omega⟩

theorem departure (e : a+b+c=h+h) (d : a<h) (p : b<h) (q : c<h)
    (u : Grows (h-a) x) (v : Grows (h-b) y) (w : Grows (h-c) z) :
    From h x y z {a,b,c} := by
  obtain ⟨i,t⟩ := u
  obtain ⟨j,m⟩ := v
  obtain ⟨l,n⟩ := w
  refine ⟨i,j,l,by omega,?_⟩
  rw [triple,← t,← m,← n,Nat.sub_sub_self d.le,Nat.sub_sub_self p.le,Nat.sub_sub_self q.le]

theorem swap_read (a b c : ℕ) : ({a,b,c} : Multiset ℕ)={a,c,b} :=
  congrArg (Multiset.cons _) (Multiset.pair_comm _ _)

theorem least_form (p : Slice h r a b c) (o : (8*b)%35≤(8*c)%35) :
    Group h r {a,b,c} := by
  have i := inverse35 a
  have j := inverse35 b
  have l := inverse35 c
  have d := p.first
  have e := p.second
  have f := p.third
  have q := p.size
  have go {x y z : ℕ} := departure (x:=x) (y:=y) (z:=z) p.sum d (by omega : b<h) (by omega : c<h)
  rcases sorted_stamps p o with ⟨s,m⟩|⟨s,m|m|m|m⟩
  · obtain ⟨x,y,z⟩ := m
    rw [x] at i
    rw [y] at j
    rw [z] at l
    refine .inl ⟨s,go ?_ ?_ ?_⟩ <;> apply grows <;> omega
  · obtain ⟨x,y,z⟩ := m
    rw [x] at i
    rw [y] at j
    rw [z] at l
    refine .inr ⟨s,.inl (go ?_ ?_ ?_)⟩ <;> apply grows <;> omega
  · obtain ⟨x,y,z⟩ := m
    rw [x] at i
    rw [y] at j
    rw [z] at l
    refine .inr ⟨s,.inr (.inl (go ?_ ?_ ?_))⟩ <;> apply grows <;> omega
  · obtain ⟨x,y,z⟩ := m
    rw [x] at i
    rw [y] at j
    rw [z] at l
    refine .inr ⟨s,.inr (.inr (.inl (go ?_ ?_ ?_)))⟩ <;> apply grows <;> omega
  obtain ⟨x,y,z⟩ := m
  rw [x] at i
  rw [y] at j
  rw [z] at l
  refine .inr ⟨s,.inr (.inr (.inr ?_))⟩
  rcases p.avoid x y z with u|u
  · rw [swap_read]
    have w {x y z : ℕ} := departure (x:=x) (y:=y) (z:=z) (switch p).sum d (by omega : c<h) (by omega : b<h)
    refine w ?_ ?_ ?_ <;> apply grows <;> omega
  refine go ?_ ?_ ?_ <;> apply grows <;> omega

theorem permitted (p : Slice h r a b c) : Group h r {a,b,c} := by
  rcases le_total ((8*b)%35) ((8*c)%35) with o|o
  · exact least_form p o
  rw [swap_read]
  exact least_form (switch p) o

theorem every_group (d : 3≤k) (o : Optimal D.A k) {t : D.Gate} (v : t ∈ D.forks 3) :
    Group D.A.card ((k-3)%4) (D.widths t) := by
  obtain ⟨a,b,c,w,p⟩ := D.slice_data d o v
  rw [w]
  exact permitted p

theorem one_group (d : 3≤k) (o : Optimal D.A k) (w : variation D.A=3) :
    ∃ X, Seen D.A X ∧ Group D.A.card ((k-3)%4) X := by
  have e : (D.forks 3).card=1 := by rw [D.forks_value d o,w]
  obtain ⟨t,h⟩ := card_eq_one.mp e
  exact ⟨_,(D.lone_peaks d o h).2,every_group d o (t:=t) (by rw [h];simp)⟩

end Shores.Single
end Hex.Honey
