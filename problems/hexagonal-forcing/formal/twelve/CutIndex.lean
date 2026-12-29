import CutMoments

/-! A single quadratic sum suffices. Linear and constant sums together take just three values. All sums are over area-to-terminal incidences, with multiplicity. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Sections
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate}
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m : ℕ}

def square (m : ℕ) := m*m
def pairLoad (m : ℕ) := (m-2)*(84-(m-2))
def pairCells (m : ℕ) := m*(84-m)

theorem by_squares (a : Optimal D.A 10) (b : Optimal E.A 10) :
    CommonTree D E ↔ score D square=score E square :=
  criterion (by decide +kernel) a b

theorem by_mass (a : Optimal D.A 10) (b : Optimal E.A 10) :
    CommonTree D E ↔ score D pairLoad=score E pairLoad :=
  criterion (by decide +kernel) a b

theorem by_cells (a : Optimal D.A 10) (b : Optimal E.A 10) :
    CommonTree D E ↔ score D pairCells=score E pairCells :=
  criterion (by decide +kernel) a b

def linear (u : Capsule) := (evalSide (fun _ => 1) u,evalSide id u)
def three : List (ℕ × ℕ) := [(22,212),(23,298),(24,384)]

theorem first_pair (a : Optimal D.A 10) : (score D (fun _ => 1),score D id) ∈ three := by
  obtain ⟨u,p,g⟩ := exhibit_entry a
  have w : ∀ u ∈ album, linear u ∈ three := by decide +kernel
  rw [score_read p g,score_read p g]
  exact w u p

theorem three_only {z : ℕ × ℕ} :
    (∃ D : World, Optimal D.A 10 ∧ (score D (fun _ => 1),score D id)=z) ↔ z ∈ three := by
  refine ⟨fun ⟨D,a,r⟩ => r ▸ first_pair a,fun h => ?_⟩
  have f : ∀ z ∈ three, z ∈ album.map linear := by decide +kernel
  obtain ⟨u,p,rfl⟩ := List.mem_map.mp (f z h)
  obtain ⟨D,d,_⟩ := asymmetric_world (show u.1 ∈ shelf by
    rw [← album_all]; exact List.mem_map_of_mem p)
  refine ⟨D,d.1,?_⟩
  rw [score_read p d,score_read p d]
  rfl

end Sections
end Hex.Honey.Books
