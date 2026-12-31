import TrellisRows

/-! The three measured widths at order ten agree for two trees in each of two cases. The two other nonempty signatures each select one tree. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trellis
open World Shores Shores.Delta Books Books.Sections
variable {D : World} {A B : Finset Pt} {i j : Fin 5} {x y z : ℕ} {X : Multiset ℕ}

def Family (i : Fin 5) (A : Finset Pt) := Optimal A 10 ∧ Seen A (list i)

theorem signals : ∀ i j : Fin 5, list i=list j → i=j := by decide +kernel

theorem different (a : Family i A) (b : Family j A) : i=j :=
  signals i j (a.2.unique b.2)

theorem exists_profile (h : Optimal D.A 10) : ∃ i : Fin 5, Profile D i := by
  obtain ⟨u,v,a⟩ := exhibit_entry (D:=D) h
  obtain ⟨i,e⟩ := complete u v
  exact ⟨i,decode v a e⟩

theorem observed_iff (o : Optimal D.A 10) : D.forkSizes=book i ↔ Family i D.A := by
  obtain ⟨j,p⟩ := exists_profile o
  have w : ∀ i j : Fin 5, book i=book j → i=j := by decide +kernel
  rw [p.2]
  refine ⟨fun e => ?_,fun z => ?_⟩
  · rw [← w _ _ e]
    exact ⟨o,p.1⟩
  exact congrArg book (signals j i (p.1.unique z.2))

theorem all (o : Optimal A 10) : ∃ i, Family i A := by
  obtain ⟨M,b⟩ := o.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr o.1,b⟩
  obtain ⟨i,d⟩ := exists_profile (D:=D) o
  exact ⟨i,o,d.1⟩

theorem no_fork (A : Finset Pt) : Family 0 A ↔ Optimal A 10 ∧ ¬HasTriple A := by
  constructor
  · rintro ⟨o,v⟩
    refine ⟨o,?_⟩
    rintro ⟨D,rfl,w⟩
    have f := D.forks_value (by decide) o
    rw [v.total,show (list 0).card=0 by rfl] at f
    have := card_pos.mpr w
    omega
  rintro ⟨h,k⟩
  obtain ⟨M,b⟩ := h.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1,b⟩
  have t : D.forks 3=∅ := not_nonempty_iff_eq_empty.mp (fun e => k ⟨D,rfl,e⟩)
  exact ⟨h,(plain (D:=D) h t).1⟩

theorem row {u : Capsule} (v : u ∈ album) (h : Exhibits D.A u.1) :
    Family i D.A ↔ Pattern u.1 i := by
  obtain ⟨j,e⟩ := complete u v
  exact ⟨fun a => by rw [signals i j (a.2.unique (decode v h e).1)];exact e,
    fun b => ⟨h.1,(decode v h b).1⟩⟩

theorem rows (A : Finset Pt) :
    (Family 1 A ↔ OfTree 20 A ∨ OfTree 27 A) ∧
    (Family 2 A ↔ OfTree 28 A) ∧
    (Family 3 A ↔ OfTree 32 A) ∧
    (Family 4 A ↔ OfTree 13 A ∨ OfTree 29 A) := by
  by_cases o : Optimal A 10
  · obtain ⟨M,b⟩ := o.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr o.1,b⟩
    obtain ⟨u,v,h⟩ := exhibit_entry (D:=D) o
    have q (j) : Exhibits A (sheet j) ↔ u.1=sheet j :=
      ⟨fun y => unique_frame h y (Congruent.refl _),fun e => e ▸ (show Exhibits A u.1 from h)⟩
    simp only [OfTree,q]
    exact ⟨row (i:=1) (D:=D) v h,row (i:=2) (D:=D) v h,row (i:=3) (D:=D) v h,
      row (i:=4) (D:=D) v h⟩
  have x (i : Fin 5) : ¬Family i A := fun h => o h.1
  have y (j) : ¬OfTree j A := fun h => o h.1
  simp [x,y]

end Grow.Saddle.Gauge.Trellis
end Hex.Honey
