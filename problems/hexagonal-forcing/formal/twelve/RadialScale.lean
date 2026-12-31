import HarborMouth

/-! Reserve an arbitrary number of cells at each endpoint. A window sees exactly the reservations on the same side of its contact. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}

abbrev Loads := List (Pt × ℕ)
abbrev Gauge := Multiset ℕ → ℕ

def charge (X : Finset Pt) : Loads → ℕ
  | [] => 0
  | (p,n)::L => (if p ∈ X then n else 0) + charge X L

noncomputable def panel (A X : Finset Pt) (L : Loads) : Multiset ℕ :=
  (spots A X).val.map fun p => (basin A X p).card+charge (basin A X p) L

noncomputable def value (A : Finset Pt) (L : Loads) (t : Gauge) :=
  ∑ X ∈ windows A, t (panel A X L)

def unitHit (m : ℕ) : Gauge := fun l => l.count m

def center (l : Multiset ℕ) := l.map (fun n => n-2)

def three (r : Multiset ℕ) : Gauge :=
  fun l => if l.card=3 then (if r=center l then 1 else 0) else 0

theorem count_map {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) (n : β) :
    (s.val.map f).count n=∑ x ∈ s, if n=f x then (1 : ℕ) else 0 := by
  rw [Multiset.count_map,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  rfl

theorem unit_read (h : Good A) (m : ℕ) :
    value A [] (unitHit m)=(Shores.read A m).card := by
  rw [h.census 0,value]
  refine sum_congr rfl fun X _ => ?_
  rw [unitHit,panel,count_map,Harbors.score]
  simp only [charge,add_zero,Harbors.hit,eq_comm]

theorem separate (h : Good A) (a : X ∈ windows A) (p : o ∈ X) :
    windows A=insert X (away A o) := by
  ext Y
  rw [mem_insert,away,mem_filter]
  constructor
  · intro t
    by_cases b : o ∈ Y
    · exact .inl (h.unique t a b p)
    exact .inr ⟨t,b⟩
  rintro (rfl|t)
  · exact a
  exact t.1

theorem at_mouth (h : Good A) (a : X ∈ windows A) (p : o ∈ X) (L : Loads) (t : Gauge) :
    value A L t=t (panel A X L)+∑ U ∈ away A o, t (panel A U L) := by
  rw [value,separate h a p,sum_insert]
  exact fun b => (mem_filter.mp b).2 p

end Radial
end Hex.Honey
