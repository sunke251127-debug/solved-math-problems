import CrestRoutes
import CrestRange

/-! Exact classification by the counts of private, binary and ternary terminals. Every attainable triple is also realized with no negative incidences. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {i j v d : ℕ}

def ArityRule (k i j v : ℕ) := ∃ d, Residues k d v ∧
    i+2*((k-3)/4)+d=2*k+v ∧ j+2*v=2*((k-3)/4)+d

def Distribution (D : World) (i j v : ℕ) :=
    (D.forks 1).card=i ∧ (D.forks 2).card=j ∧ (D.forks 3).card=v

theorem observed (hk : 3≤k) (a : Optimal D.A k) :
    ArityRule k (D.forks 1).card (D.forks 2).card (D.forks 3).card := by
  obtain ⟨q,b⟩ := crest_exists D
  have g : Census D (D.forks 3).card D.losses.card q := ⟨rfl,rfl,b⟩
  exact ⟨debt q,forget_valency (census_must hk ⟨D,a,g⟩),census_arities hk a g⟩

theorem attain (hk : 3≤k) (p : ArityRule k i j v) :
    ∃ D : World, Optimal D.A k ∧ Distribution D i j v ∧ D.losses=∅ := by
  obtain ⟨d,b,r,y⟩ := p
  obtain ⟨q,c,e⟩ := no_loss b
  obtain ⟨D,a,t⟩ := (census_exact hk).mpr c
  obtain ⟨l,h⟩ := census_arities hk a t
  exact ⟨_,a,⟨by omega,by omega,t.1⟩,card_eq_zero.mp t.2.1⟩

theorem arity_iff (hk : 3≤k) :
    (∃ D : World, Optimal D.A k ∧ Distribution D i j v) ↔ ArityRule k i j v := by
  constructor
  · rintro ⟨D,a,rfl,rfl,rfl⟩
    exact observed hk a
  intro h
  obtain ⟨D,a,c,_⟩ := attain hk h
  exact ⟨D,a,c⟩

theorem residual_iff (hk : 3≤k) :
    (∃ D : World, Optimal D.A k ∧ (∑ i,(D.figures i).D)=d ∧ (D.forks 3).card=v) ↔
      Residues k d v := by
  constructor
  · rintro ⟨D,a,rfl,rfl⟩
    obtain ⟨q,b⟩ := crest_exists D
    have g : Census D (D.forks 3).card D.losses.card q := ⟨rfl,rfl,b⟩
    rw [(crest_bounds hk a b).2]
    exact forget_valency (census_must hk ⟨D,a,g⟩)
  intro y
  obtain ⟨q,h,c⟩ := no_loss y
  obtain ⟨D,a,t⟩ := (census_exact hk).mpr h
  exact ⟨D,a,((crest_bounds hk a t.2.2).2.trans c),t.1⟩

end Grow.Rooms

end Hex.Honey
