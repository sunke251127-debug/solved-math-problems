import CinderCarry

/-! At most three unordered pairs of triples survive after subtraction. -/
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

theorem delta_choices (d : 3≤k) (a : Optimal D.A k)
    (w : Shores.Delta.variation D.A=4) :
    ∃ L : Finset (Multiset (Multiset ℕ)), L.card≤3 ∧
      ∀ (E : World) (l : ℕ), 3≤l → Optimal E.A l → SameDelta D E →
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
  rw [u.unique (g.keep c)] at h
  rw [g.1]
  exact reconstruct (E.widths_triple e b (by rw [q];simp))
    (E.widths_triple e b (by rw [q];simp)) h

end World
end Hex.Honey
