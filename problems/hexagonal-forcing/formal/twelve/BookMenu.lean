import StillBooks
import GridEquivalence

/-! An intrinsic partition of order-ten optima by both weighted incidence tree and lattice stabilizer. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open World PointGroup Census16
open scoped Classical
variable {A B : Finset Pt} {x y : Frame} {u v : Label} {D : World} {i j : D.Area}

abbrev Record := Frame × Label

def bookPairs : List Record :=
  (shelf.map fun t => (t,plain)) ++
    [(sheet 4,rotation),(sheet 4,reflection),
     (sheet 6,rotation),(sheet 6,reflection),
     (sheet 30,rotation),(sheet 30,still),(sheet 30,reflection)]

def Describes (A : Finset Pt) (z : Record) := Exhibits A z.1 ∧ HasLabel A z.2

theorem thirty_nine : bookPairs.Nodup ∧ bookPairs.length=39 := by decide +kernel

theorem options_ten (m : x ∈ shelf) :
    (x,u) ∈ bookPairs ↔ u=plain ∨ (capable x ∧ (u=rotation ∨ u=reflection)) ∨
      (x=sheet 30 ∧ u=still) := by
  have p : (x,u) ∈ (shelf.map fun t => (t,plain)) ↔ u=plain := by
    rw [List.mem_map]
    constructor
    · rintro ⟨_,_,e⟩
      exact (Prod.mk.inj e).2.symm
    rintro rfl
    exact ⟨_,m,rfl⟩
  simp only [bookPairs,List.mem_append,p,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq,capable]
  tauto

variable {r t : Record}

theorem in_book (w : Describes A r) : r ∈ bookPairs := by
  obtain ⟨x,u⟩ := r
  obtain ⟨h,l⟩ := w
  change Exhibits A x at h
  change HasLabel A u at l
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  apply (options_ten h.2.1).mpr
  rcases allowed_ten h.1 l with e|e|e|e
  · exact .inl e
  · subst u
    exact .inr (.inl ⟨any_motion (D:=D) h l (by decide),.inl rfl⟩)
  · subst u
    exact .inr (.inl ⟨any_motion (D:=D) h l (by decide),.inr rfl⟩)
  subst u
  exact .inr (.inr ⟨still_only (D:=D) h l,rfl⟩)

theorem same_book (w : Describes A r) (h : Describes B t) (e : Congruent A B) : r=t :=
  Prod.ext (unique_frame w.1 h.1 e) (same_label (GridType.move w.2 e) h.2)

theorem partition_ten : Optimal A 10 ↔ ∃! t, t ∈ bookPairs ∧ Describes A t := by
  constructor
  · intro a
    obtain ⟨x,h,_⟩ := partition.mp a
    obtain ⟨r,b,s,e,v⟩ := grid_complete A
    have p : Describes A (x,r,b,s,e) := ⟨h,v⟩
    exact ⟨_,⟨in_book p,p⟩,fun _ z => same_book z.2 p (Congruent.refl _)⟩
  rintro ⟨_,⟨_,h⟩,_⟩
  exact h.1.1

end Hex.Honey.Books
