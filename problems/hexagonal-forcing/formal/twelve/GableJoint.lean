import ReefJoin
import GableRead

/-! All five remaining types have one six-cell terminal. This arithmetic conclusion takes one precise count per geometric catalogue. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

open Books.Sections

def everyRow := insert (6 : Fin 24) (insert 13 (insert 20 (insert 21 (insert 23 twiceRows))))

def lastRows : Finset (Fin 24) := {6,13,20,21,23}

theorem add_last_rows
    (a : CountsClasses (OfTree 13) 2038) (b : CountsClasses (OfTree 20) 42090)
    (c : CountsClasses (OfTree 27) 75310) (d : CountsClasses (OfTree 29) 25371)
    (e : CountsClasses (OfTree 32) 12370) (f : CountsClasses (Part twiceRows) 1801596) :
    CountsClasses (Part everyRow) 1958775 :=
  plus (i:=6) a (plus (i:=13) b (plus (i:=20) c
    (plus (i:=21) d (plus (i:=23) e f (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)

theorem five_last
    (a : CountsClasses (OfTree 13) 2038) (b : CountsClasses (OfTree 20) 42090)
    (c : CountsClasses (OfTree 27) 75310) (d : CountsClasses (OfTree 29) 25371)
    (e : CountsClasses (OfTree 32) 12370) :
    CountsClasses (Part lastRows) 157179 :=
  plus (i:=6) a (plus (i:=13) b (plus (i:=20) c
    (plus (i:=21) d (single (i:=23) e) (by decide))
      (by decide)) (by decide)) (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
theorem allocation :
    ∀ u ∈ album, u.1.1.length=3 ∨ u.1=sheet 28 ∨ u.1=sheet 30 ∨
      ∃ i ∈ everyRow, u.1=sheet (absentIndex i+1) := by decide +kernel

theorem exhaust (A : Finset Pt) : Part everyRow A ↔ OtherTrees A := by
  refine ⟨other,fun a => ?_⟩
  obtain ⟨M,b⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,b⟩
  obtain ⟨u,h,v⟩ := exhibit_entry (D:=D) a.1
  rcases allocation u h with g|g|g|⟨i,b,g⟩
  · exact (a.2 (.inl ((minimal_length v).mpr g))).elim
  · rw [g] at v
    exact (a.2 (.inr (.inl v))).elim
  · rw [g] at v
    exact (a.2 (.inr (.inr v))).elim
  rw [g] at v
  exact ⟨i,b,v⟩

theorem last_iff (A : Finset Pt) : Part lastRows A ↔ Tail twiceRows A := by
  have h : ∀ i : Fin 24, i ∈ lastRows ↔ i ∈ everyRow ∧ i ∉ twiceRows := by decide
  constructor
  · rintro ⟨i,v,a⟩
    refine ⟨belongs a,?_⟩
    rintro ⟨j,w,b⟩
    have e := separate a b (Congruent.refl _)
    exact ((h i).mp v).2 (e.symm ▸ w)
  rintro ⟨x,y⟩
  obtain ⟨i,v,b⟩ := (exhaust A).mpr x
  exact ⟨i,(h i).mpr ⟨v,fun e => y ⟨i,e,b⟩⟩,b⟩

theorem total_by_rows (a : CountsClasses EightTrees 252025)
    (b : CountsClasses (Part everyRow) 1958775) : Grow.N 10=2210800 := by
  have z := (unite a (b.rewrite exhaust) other_disjoint).rewrite uni_ten
  have c : CountsClasses (fun A => Optimal A 10) (Grow.N 10) := N_complete 10
  exact c.unique z

end Completion

end Hex.Honey.Grow.Saddle.Gauge
