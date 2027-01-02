import LarkCode
import AsterRoll

/-! The three lengths 33, 37 and 46 have joint bound two. All equality cases split into two disjoint classes. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

open Heron Grow.Saddle.Gauge.Reed Books.Sections

def Double (A : Finset Pt) :=
  Optimal A 10 ∧ (read A 33).card+(read A 37).card=2

def Nested (A : Finset Pt) :=
  Optimal A 10 ∧ 0<(read A 33).card ∧ 0<(read A 46).card

def Longest (A : Finset Pt) :=
  Optimal A 10 ∧ (read A 33).card+(read A 37).card+(read A 46).card=2

theorem alternatives (a : Optimal A 10) :
    (read A 37).card=0 ∨ (read A 46).card=0 := by
  have t : ∀ u ∈ album, u.2.2.count 37=0 ∨ u.2.2.count 46=0 := by decide +kernel
  obtain ⟨M,b⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,b⟩
  obtain ⟨u,w,g⟩ := exhibit_entry (D:=D) a
  have f (m) : (read A m).card=u.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) a m).trans (entry_tally w g m)
  rw [f,f]
  exact t _ w

theorem bound (a : Optimal A 10) :
    (read A 33).card+(read A 37).card+(read A 46).card≤2 := by
  have t := alternatives a
  have z := (paired_read a).1
  have g := (recognize a).1.1
  omega

theorem double_iff : Double A ↔ OfTree 6 A ∨ OfTree 7 A ∨ OfTree 30 A := by
  refine ⟨fun h => (paired_read h.1).2.2.mp h.2,fun h => ?_⟩
  have a : Optimal A 10 := h.elim (fun x => x.1)
    (fun t => t.elim (fun x => x.1) (fun x => x.1))
  exact ⟨a,(paired_read a).2.2.mpr h⟩

theorem nested_iff : Nested A ↔ OfTree 2 A ∨ OfTree 8 A ∨ OfTree 9 A ∨ OfTree 18 A := by
  refine ⟨fun h => (recognize h.1).2.1.mp h.2,fun h => ?_⟩
  have a : Optimal A 10 := h.elim (fun x => x.1) (fun t => t.elim (fun x => x.1)
    (fun u => u.elim (fun x => x.1) (fun x => x.1)))
  exact ⟨a,(recognize a).2.1.mpr h⟩

theorem long_iff : Longest A ↔ Double A ∨ Nested A := by
  have f (a : Optimal A 10) := bound a
  constructor
  · intro h
    obtain ⟨a,v⟩ := h
    have d := alternatives a
    have t := (recognize a).1.2.1
    by_cases z : (read A 46).card=0
    · exact .inl ⟨a,by omega⟩
    exact .inr ⟨a,by omega,by omega⟩
  rintro (⟨a,v⟩|⟨a,g,w⟩)
  · exact ⟨a,by have := f a;omega⟩
  exact ⟨a,by have := f a;omega⟩

theorem long_disjoint (h : Double A) (v : Nested A) : False := by
  have t := bound h.1
  have u := h.2
  have w := v.2.2
  omega

theorem sharp_long : ∃ A, Longest A := by
  obtain ⟨A,_,h⟩ := absent_witness 0
  exact ⟨A,long_iff.mpr (.inl (double_iff.mpr (.inr (.inl h))))⟩

theorem nested_index (h : Nested A) :
    OfTree (2+6*(read A 24).card+7*(read A 20).card+9*(read A 7).card) A := by
  obtain ⟨o,x,y⟩ := h
  obtain ⟨c,_,t,u,v,w⟩ := recognize o
  obtain ⟨_,_,l,g,z⟩ := c.2.2 x y
  rcases (nested_iff.mp ⟨o,x,y⟩) with h|h|h|h
  · have j := (t.mpr h).2.2
    rw [show 2+6*(read A 24).card+7*(read A 20).card+9*(read A 7).card=2 by omega]
    exact h
  · have j := (u.mpr h).2.2
    rw [show 2+6*(read A 24).card+7*(read A 20).card+9*(read A 7).card=8 by omega]
    exact h
  · obtain ⟨_,_,j,k⟩ := v.mpr h
    rw [show 2+6*(read A 24).card+7*(read A 20).card+9*(read A 7).card=9 by omega]
    exact h
  obtain ⟨_,_,j,k⟩ := w.mpr h
  rw [show 2+6*(read A 24).card+7*(read A 20).card+9*(read A 7).card=18 by omega]
  exact h

end Completion

end Hex.Honey.Grow.Saddle.Gauge
