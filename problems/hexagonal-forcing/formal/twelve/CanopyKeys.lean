import CanopyDomain

/-! Membership in all minimum menus reduces to a subset of just one such menu. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Canopy
open Estuary
variable {r u v : D.Area} {w : List ℕ} {S : List D.Area} {n m z : ℕ}


open Estuary.Lagoon Sections

def core (Q : Tests) (l : List ℕ) :=
  l.filter (fun m => decide (∀ v ∈ Q, m ∈ v))

def Required (P : Finset ℕ → Prop) (n m : ℕ) :=
  ∀ s : Finset ℕ, P s → s.card=n → m ∈ s

theorem forced {P : Finset ℕ → Prop} {Q : Tests} {l : List ℕ} (z : Optimum P n Q)
    (f : ∀ v ∈ Q, v.toFinset.card=n) (a : l ∈ Q) (m : ℕ) :
    Required P n m ↔ m ∈ core Q l := by
  rw [core,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro x
    have g (v) (b : v ∈ Q) : m ∈ v := List.mem_toFinset.mp
      (x v.toFinset ((z _).mpr ⟨f v b,v,b,rfl⟩).1 (f v b))
    exact ⟨g l a,g⟩
  rintro ⟨_,g⟩ s h p
  obtain ⟨v,y,rfl⟩ := ((z s).mp ⟨h,p.le⟩).2
  exact List.mem_toFinset.mpr (g _ y)

end Canopy

end Hex.Honey.Books
