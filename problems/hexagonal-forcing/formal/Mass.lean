import Coding
import FrontPoly

/-! The sum of the distribution really counts all maximum independent sets. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
variable {h n m d k : ℕ} {A : Finset Pt} {L : List Pt} {p : Poly}

theorem zero_above (p : Poly) (j) (h : p.length ≤ j) : Poly.atD p j=0 := by
  induction p generalizing j with
  | nil => rfl
  | cons a p ih =>
    rw [List.length_cons] at h
    cases j with
    | zero => omega
    | succ j => exact ih j (by omega)

theorem poly_mass (p : Poly) : (∑ j ∈ range p.length, Poly.atD p j)=Poly.total p := by
  induction p with
  | nil => simp [Poly.total]
  | cons a p ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [Poly.atD,Poly.total,ih,Nat.add_comm]

theorem mass_of_bins {β : Type} {r : β → β → Prop} [Fintype β]
    (C : Coding A β r) (e : ∀ j, frequency A j=Poly.atD p j) :
    (maxima A).card=Poly.total p := by
  have u : maxima A=(range p.length).biUnion (bin A) := by
    ext X
    rw [in_maxima,mem_biUnion]
    constructor
    · intro m
      obtain ⟨f,y,rfl⟩ := C.decode m
      have a := in_bin.mpr ⟨m,C.price y⟩
      refine ⟨_,mem_range.mpr ?_,a⟩
      by_contra! b
      exact (show 0 < frequency A _ from card_pos.mpr ⟨_,a⟩).ne' ((e _).trans (zero_above _ _ b))
    rintro ⟨_,_,z⟩
    exact (in_bin.mp z).1
  rw [u,card_biUnion,← poly_mass p]
  · exact sum_congr rfl fun j _ => e j
  intro i _ j _ a
  rw [Function.onFun,disjoint_left]
  intro X c v
  obtain ⟨g,t⟩ := in_bin.mp c
  obtain ⟨f,y,rfl⟩ := C.decode g
  exact a (((C.price_iff y i).mp t).symm.trans ((C.price_iff y j).mp (in_bin.mp v).2))

end Hex.Honey
