import RosetteClass

/-! Counting full and orientation-preserving congruence classes by a single finite set of anchored cell sets. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
open Grow.Rosette

variable {A B X Y : Finset Pt} {C : Finset (Finset Pt)}

theorem frames_exist (l : 1≤k) (a : AmbiguousRecord k Z T) :
    ∃! C, ExactFrames k T C := by
  obtain ⟨f,b,d⟩ := N_complete k
  let U := univ.filter (fun i : Fin (N k) => Entry k T (f i))
  have h (i : ↥U) : Entry k T (f i) := (mem_filter.mp i.property).2
  choose g v using fun i : ↥U => ((h i).frame l a).exists
  let C := univ.image g
  suffices p : ExactFrames k T C from ⟨_,p,fun _ q => q.unique p⟩
  intro X
  constructor
  · intro m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact (h i).fixed l a (v i)
  rintro ⟨t,s⟩
  obtain ⟨i,u,_⟩ := (d X).mp t.1
  have r : i ∈ U := mem_filter.mpr ⟨mem_univ _,Entry.carry u.symm t⟩
  exact mem_image.mpr ⟨⟨i,r⟩,mem_univ _,((v ⟨i,r⟩).eq_iff s).mpr u⟩

theorem ExactFrames.number (p : ExactFrames k T C) (l : 1≤k) (a : AmbiguousRecord k Z T) :
    CountsClasses (Entry k T) C.card ∧ DirectCount (Entry k T) (2*C.card) := by
  suffices h : CountsClasses (Entry k T) C.card from
    ⟨h,h.doubled Entry.carry (fun _ g => (g.plain l a).no_flip)⟩
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥C=C.card by simp)
  refine ⟨fun i => (e.symm i).val,separated_complete Entry.carry
    (fun i => ((p _).mp (e.symm i).property).1) ?_ ?_⟩
  · intro i j w
    apply e.symm.injective
    apply Subtype.ext
    exact (((p _).mp (e.symm i).property).2.eq_iff
      ((p _).mp (e.symm j).property).2).mpr w
  intro A q
  obtain ⟨X,m,_⟩ := q.frame l a
  have u : X ∈ C := (p _).mpr (q.fixed l a m)
  refine ⟨e ⟨X,u⟩,?_⟩
  rw [Equiv.symm_apply_apply]
  exact m.congruent.symm

end Forests
end Hex.Honey
