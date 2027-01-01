import RadialAtlas
import SoleCensus

/-! All actual singleton groupings lie in the two explicit arithmetic lists. Singletons and length-three excess records are equivalent. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}
open Shores.Single
variable {X : Multiset ℕ}

theorem sole_width (d : 1≤k) (o : Optimal D.A k)
    (g : D.forkSizes={X}) :
    3≤k ∧ Seen D.A X ∧ Shores.Single.Group D.A.card ((k-3)%4) X := by
  have c : (D.forks 3).card=1 := by
    have b := congrArg Multiset.card g
    rw [forkSizes,Multiset.card_map,Multiset.card_singleton] at b
    exact b
  have l : 3≤k := by
    by_contra! v
    rw [(D.low_forks o d (by omega)).1,card_empty] at c
    contradiction
  obtain ⟨t,h⟩ := card_eq_one.mp c
  have e : D.widths t=X := by
    rw [forkSizes,h] at g
    have s : D.widths t ∈ ({X} : Multiset (Multiset ℕ)) := by
      rw [← g]
      exact Multiset.mem_singleton_self _
    exact Multiset.mem_singleton.mp s
  rw [← e]
  exact ⟨l,(D.lone_peaks l o h).2,every_group l o (t:=t) (by rw [h];simp)⟩

theorem sole_seen (d : 3≤k) (m : X.card=3) :
    (∃ D : World, Optimal D.A k ∧ Seen D.A X) ↔ Occurs k {X} := by
  constructor
  · rintro ⟨D,o,u⟩
    have s : (D.forks 3).card=1 := by rw [D.forks_value d o,u.total,m]
    obtain ⟨t,h⟩ := card_eq_one.mp s
    refine ⟨D,o,?_⟩
    rw [forkSizes,h,u.unique (D.lone_peaks d o h).2]
    rfl
  rintro ⟨D,o,g⟩
  exact ⟨D,o,(sole_width (by omega) o g).2.1⟩

theorem sole_bound (d : 1≤k) (a : Occurs k {X}) :
    (∃ n, k=9+4*n ∧ X∈firstList n) ∨ (∃ n, k=10+4*n ∧ X∈secondList n) := by
  obtain ⟨D,o,g⟩ := a
  obtain ⟨l,_,w⟩ := sole_width d o g
  have z := o.2.2.2.trans (main_result.2.2 k l).1
  rcases w with ⟨p,q⟩|⟨p,q⟩
  · have r : 75≤D.A.card := by obtain ⟨i,j,r,b,_⟩ := q;omega
    refine .inl ⟨(k-9)/4,by omega,first_mem.mpr (.inl ⟨rfl,?_⟩)⟩
    rwa [show 75+35*((k-9)/4)=D.A.card by omega]
  have r : 84≤D.A.card := by
    rcases q with q|q|q|q <;> obtain ⟨i,j,r,b,_⟩ := q <;> omega
  refine .inr ⟨(k-10)/4,by omega,second_mem.mpr (.inr ⟨rfl,?_⟩)⟩
  rw [show 84+35*((k-10)/4)=D.A.card by omega]
  exact q

end Radial
end Hex.Honey
