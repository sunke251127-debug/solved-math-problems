import DeltaCases
import DeltaShortlist
import DeltaJoint

/-! Uniform recovery of trivalent signatures for entire families of optimal drawings with the same area and readings. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta
variable {D} {E : World} {l : ℕ} {s : D.Gate} {r v : E.Gate}

def SameSizes (D E : World) : Prop :=
  D.A.card=E.A.card ∧ ∀ m, (Shores.read D.A m).card=(Shores.read E.A m).card

theorem SameSizes.shift (g : SameSizes D E) :
    Shores.Delta.variation D.A=Shores.Delta.variation E.A := by
  simp only [Shores.Delta.variation,Shores.Delta.excess,g.1,g.2]

theorem SameSizes.number (g : SameSizes D E) (a : Optimal D.A k) (b : Optimal E.A l)
    (d : 3≤k) (e : 3≤l) : (D.forks 3).card=(E.forks 3).card := by
  rw [D.forks_value d a,E.forks_value e b,g.shift]

theorem SameSizes.one (g : SameSizes D E) (a : Optimal D.A k) (b : Optimal E.A l)
    (d : 3≤k) (e : 3≤l) (p : D.forks 3={t}) (q : E.forks 3={r}) :
    D.widths t=E.widths r :=
  ((D.lone_peaks d a p).2.shift g.1 g.2).unique (E.lone_peaks e b q).2

theorem SameSizes.six (g : SameSizes D E) (a : Optimal D.A k) (b : Optimal E.A l)
    (d : 3≤k) (e : 3≤l) (w : Shores.Delta.variation D.A=6)
    (i : t≠s) (j : r≠v) (p : D.forks 3={t,s}) (q : E.forks 3={r,v}) :
    (D.widths t=E.widths r ∧ D.widths s=E.widths v) ∨
    (D.widths t=E.widths v ∧ D.widths s=E.widths r) := by
  have y := g.shift
  have f := ((D.twin_peaks d a i p).resolve_right (fun x => by have := x.1; omega)).2
  have h := ((E.twin_peaks e b j q).resolve_right (fun x => by have := x.1; omega)).2
  have c := D.widths_triple d a (show t ∈ D.forks 3 by rw [p];simp)
  rw [g.1] at c
  exact ordered c (E.widths_triple e b (by rw [q];simp))
    (E.widths_triple e b (by rw [q];simp)) ((f.shift g.1 g.2).unique h)

theorem four_choices (d : 3≤k) (a : Optimal D.A k)
    (w : Shores.Delta.variation D.A=4) :
    ∃ L : Finset (Multiset (Multiset ℕ)), L.card≤3 ∧
      ∀ (E : World) (l : ℕ), 3≤l → Optimal E.A l → SameSizes D E →
        ∀ r v : E.Gate, r≠v → E.forks 3={r,v} →
          ({E.widths r,E.widths v} : Multiset (Multiset ℕ)) ∈ L := by
  have c : (D.forks 3).card=2 := by rw [D.forks_value d a,w]
  obtain ⟨t,s,i,p⟩ := card_eq_two.mp c
  obtain ⟨_,Z,c,_⟩ := (D.twin_peaks d a i p).resolve_left (fun x => by have := x.1; omega)
  have n : Z.card=4 := c.total.symm.trans w
  have y : Z≠0 := by intro z;rw [z,Multiset.card_zero] at n; omega
  obtain ⟨m,h⟩ := Multiset.exists_mem_of_ne_zero y
  obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem h
  rw [Multiset.card_cons] at n
  refine ⟨guesses D.A.card m T,small_guesses (by omega),?_⟩
  intro E l e b g r v j q
  have x := g.shift
  obtain ⟨_,U,u,h⟩ := (E.twin_peaks e b j q).resolve_left (fun z => by have := z.1; omega)
  rw [u.unique (c.shift g.1 g.2)] at h
  rw [g.1]
  exact reconstruct (E.widths_triple e b (by rw [q];simp))
    (E.widths_triple e b (by rw [q];simp)) h

end World
end Hex.Honey
