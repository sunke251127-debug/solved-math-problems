import CrestJoin

/-! All eight rows with a side of size 46 have a partition independent of any chosen matching. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

open Books.Sections

def Has46 (A : Finset Pt) := Optimal A 10 ∧ 0<(read A 46).card

theorem profile (a : Optimal A 10) :
    (0<(read A 46).card ↔ OfTree 3 A ∨ Nested A ∨ Deep A) ∧
    (OfTree 3 A → (read A 33).card=0 ∧ (read A 24).card+(read A 20).card=1) := by
  obtain ⟨M,b⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,b⟩
  obtain ⟨u,h,g⟩ := exhibit_entry (D:=D) a
  have f (m) : (read A m).card=u.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) a m).trans (entry_tally h g m)
  have q : OfTree 3 A ↔ u.1=sheet 3 :=
    ⟨fun x => unique_frame g x (Congruent.refl _),
      fun x => by change Exhibits A (sheet 3);rw [← x];exact g⟩
  have t : ∀ x ∈ album,
      (0<x.2.2.count 46 ↔ x.1=sheet 3 ∨ (0<x.2.2.count 33 ∧ 0<x.2.2.count 46) ∨
        (0<x.2.2.count 46 ∧ x.2.2.count 24+x.2.2.count 20=2)) ∧
      (x.1=sheet 3 → x.2.2.count 33=0 ∧ x.2.2.count 24+x.2.2.count 20=1) := by
    decide +kernel
  simp only [Deep,Nested,a,true_and,q,f]
  exact t u h

theorem has46_iff : Has46 A ↔ OfTree 3 A ∨ Nested A ∨ Deep A := by
  refine ⟨fun h => (profile h.1).1.mp h.2,fun h => ?_⟩
  have a : Optimal A 10 := h.elim (fun x => x.1)
    (fun t => t.elim (fun x => x.1) (fun x => x.1))
  exact ⟨a,(profile a).1.mpr h⟩

theorem count46 (s : Frequencies 3 ⟨33872,0,0,0⟩) (n : Sizes Nested 235138 470276)
    (z : Sizes Deep 313636 627272) : Sizes Has46 582646 1165292 := by
  have u := n.merge z (by
    rintro A ⟨o,h,w⟩ ⟨_,_,e⟩
    have := ((Heron.recognize o).1.2.2 h w).2.2.1
    omega)
  have v := (sizes s).merge u (by
    intro A a h
    obtain ⟨m,x⟩ := (profile a.1).2 a
    rcases h with ⟨_,p,_⟩|⟨_,_,p⟩ <;> omega)
  exact v.copy fun _ => has46_iff

end Completion

end Hex.Honey.Grow.Saddle.Gauge
