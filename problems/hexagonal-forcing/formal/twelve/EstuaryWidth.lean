import EstuaryDemands

/-! State the number of distinct optimal measuring sets using finite sets rather than the order of a list. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
open Sections
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ} {g : Sheet}

namespace Lagoon
variable {s : Finset ℕ} {Y : Tests} {V : List Tests} {u v : List ℕ} {C : List Capsule}


def Finest (P : Finset ℕ → Prop) (n r : ℕ) :=
  IsLeast {d : ℕ | ∃ s, P s ∧ s.card=d} n ∧
  ∃ U : Finset (Finset ℕ), U.card=r ∧ ∀ s, s ∈ U ↔ P s ∧ s.card=n

def menuSet (Q : Tests) : Finset (Finset ℕ) := (Q.map List.toFinset).toFinset

theorem number_optimal {P : Finset ℕ → Prop} {Q : Tests} {l : List ℕ}
    (a : Optimum P n Q) (m : l ∈ Q) (w : l.toFinset.card=n)
    (e : (menuSet Q).card=r) (d : ∀ t ∈ Q, t.toFinset.card=n) : Finest P n r := by
  refine ⟨smallest a m w,menuSet Q,e,?_⟩
  intro s
  rw [menuSet,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨t,y,rfl⟩
    exact ⟨((a _).mpr ⟨d t y,t,y,rfl⟩).1,d t y⟩
  rintro ⟨b,c⟩
  obtain ⟨t,y,h⟩ := ((a s).mp ⟨b,c.le⟩).2
  exact ⟨t,y,h.symm⟩

end Lagoon

end Estuary

end Hex.Honey.Books
