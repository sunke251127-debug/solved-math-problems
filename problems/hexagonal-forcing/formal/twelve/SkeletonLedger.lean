import SkeletonEnds
import SkeletonSigns
import SkeletonBridge

/-! A labelled ordinary graph is a complete invariant of the signed incidence tree for all optimal orders at least three. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Skeleton
open Sections Estuary
variable {n m : ℕ} {u : E.Gate} {w : List ℕ}


namespace Iso
variable {s : Iso D E} {U : Finset D.Gate} {V : Finset D.Area}

noncomputable def number (s : Iso D E) (P : Numbering D w) : Numbering E w where
  idx j := P.idx (s.f.symm j)
  inj := P.inj.comp s.f.symm.injective
  loc j := P.loc (s.f.symm j)
  full j y := by
    obtain ⟨i,rfl⟩ := P.full j y
    exact ⟨s.f i,by rw [s.f.symm_apply_apply]⟩
  cell j := by rw [P.cell,s.cells,s.f.apply_symm_apply]

theorem Along.recorded (h : s.Along t u) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (P : Numbering D w) :
    record P t=record (s.number P) u := by
  rw [record,record,← h.areas,image_val_of_injOn s.f.injective.injOn,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i v
  simp only [Function.comp_apply,number,Equiv.symm_apply_apply,debit,h.weights hk a hn b v]

theorem common (s : Iso D E) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) : CommonTree D E := by
  obtain ⟨P⟩ := numbered (D:=D) (Multiset.coe_toList (sizesOf D))
  refine ⟨_,P,s.number P,?_⟩
  obtain ⟨g,r,v,e⟩ := s.gates hk a hn b
  rw [actualBook,actualBook,← e,image_val_of_injOn v,Multiset.map_map]
  exact Multiset.map_congr rfl fun t x => (r _ x).recorded hk a hn b P

theorem criterion (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) :
    CommonTree D E ↔ Nonempty (Iso D E) :=
  ⟨forget hk a hn b,fun ⟨s⟩ => s.common hk a hn b⟩

end Iso

end Skeleton

end Hex.Honey.Books
