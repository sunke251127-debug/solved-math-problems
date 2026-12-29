import TrineCatalogue

/-! The twelve seed certificates suffice, with one attachment for
each increment of four. The shape-level property quantifies over
the underlying embedded diagram, with a matching only as witness. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {A : Finset Pt} {k h v n q : ℕ}

def ShowsMode (A : Finset Pt) (v n q : ℕ) : Prop :=
  ∃ D : World, D.A=A ∧ D.JunctionMode v n q

theorem shape_mode (D : World) (e : D.A=A) :
    ShowsMode A v n q ↔ D.JunctionMode v n q := by
  refine ⟨?_,fun w => ⟨D,e,w⟩⟩
  rintro ⟨E,f,u⟩
  exact E.mode_transfer D (f.trans e.symm) u

def HasJunction (k v n q : ℕ) := ∃ D : World, Optimal D.A k ∧ D.JunctionMode v n q

def JunctionRay (h v n q : ℕ) := ∀ j, HasJunction (h+4*j) v n q

theorem JunctionRay.at_level (s : JunctionRay h v n q) (b : h≤k) (r : k%4=h%4) :
    HasJunction k v n q := by
  have e : h+4*((k-h)/4)=k := by omega
  exact e ▸ s ((k-h)/4)

structure JunctionRays : Prop where
  emptyFive : JunctionRay 5 0 0 0
  emptySix : JunctionRay 6 0 0 0
  singleNine : JunctionRay 9 1 0 2
  lossTen : JunctionRay 10 1 1 2
  regularTen : JunctionRay 10 1 0 2
  fourTen : JunctionRay 10 1 0 4
  sevenTen : JunctionRay 10 1 0 7
  fiveThirteen : JunctionRay 13 1 0 5
  doubleFourteen : JunctionRay 14 2 0 2
  lossFourteen : JunctionRay 14 1 1 5
  regularFourteen : JunctionRay 14 1 0 5
  doubleEighteen : JunctionRay 18 2 0 4

theorem no_shared_third (T : World.TrineTables) (R : JunctionRays) (hk : 1≤k) :
    HasJunction k 0 0 0 := by
  by_cases u : trineCapacity k=0
  · exact plain_mode_if_zero T hk u
  unfold trineCapacity at u
  by_cases e : k%4=1
  · exact R.emptyFive.at_level (by split_ifs at u <;> omega) (by omega)
  exact R.emptySix.at_level (by split_ifs at u <;> omega) (by split_ifs at u <;> omega)

theorem all_modes (T : World.TrineTables) (R : JunctionRays) (hk : 1≤k)
    (m : JunctionRule k v n q) : HasJunction k v n q := by
  rcases m with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,d,h⟩|⟨rfl,d,h⟩|⟨rfl,rfl,d,h⟩
  · exact no_shared_third T R hk
  · rcases h with ⟨rfl,b⟩|⟨rfl,b⟩
    · exact R.singleNine.at_level b d
    exact R.fiveThirteen.at_level b d
  · rcases h with ⟨h,m⟩|⟨h,b,rfl⟩
    · have s : n=0 ∨ n=1 := by omega
      rcases h with ⟨rfl,b⟩|⟨rfl,b⟩ <;> rcases s with rfl|rfl
      · exact R.regularTen.at_level b d
      · exact R.lossTen.at_level b d
      · exact R.regularFourteen.at_level b d
      exact R.lossFourteen.at_level b d
    rcases h with rfl|rfl
    · exact R.fourTen.at_level b d
    exact R.sevenTen.at_level b d
  rcases h with ⟨rfl,b⟩|⟨rfl,b⟩
  · exact R.doubleFourteen.at_level b d
  exact R.doubleEighteen.at_level b d

theorem mode_classification (T : World.TrineTables) (R : JunctionRays) (hk : 1≤k) :
    (∃ A, Optimal A k ∧ ShowsMode A v n q) ↔ JunctionRule k v n q := by
  constructor
  · rintro ⟨A,u,D,rfl,b⟩
    exact D.mode_necessary T hk u b
  intro g
  obtain ⟨D,u,a⟩ := all_modes T R hk g
  exact ⟨D.A,u,D,rfl,a⟩

theorem trine_spectrum (T : World.TrineTables) (R : JunctionRays) (hk : 1≤k) :
    (∃ D : World, Optimal D.A k ∧ (D.forks 3).card=v ∧ D.losses.card=n) ↔
      TrineStatistics k v n := by
  constructor
  · rintro ⟨D,a,rfl,rfl⟩
    exact D.trine_bound T hk a
  intro e
  obtain ⟨_,y⟩ := projected_mode.mpr e
  obtain ⟨D,u,a⟩ := all_modes T R hk y
  exact ⟨D,u,a.1,a.2.1⟩

end Hex.Honey
