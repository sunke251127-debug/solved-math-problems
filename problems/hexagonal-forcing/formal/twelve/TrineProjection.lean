import TrineRules

/-! The classified data are independent of the perfect matching.
The two unmarked statistics are exact projections of the rule. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {k v n q : ℕ}

namespace World
variable (D E : World)

theorem mode_transfer (e : D.A=E.A) (h : D.JunctionMode v n q) : E.JunctionMode v n q := by
  refine ⟨(D.forks_same E e 3).symm.trans h.1,(D.losses_same E e).symm.trans h.2.1,?_⟩
  rcases h.2.2 with u|⟨b,i,p,f⟩
  · exact .inl u
  exact .inr ⟨b,D.areaEquiv E e i,by rw [D.intrinsic_figures E e];exact p,
    by rw [D.intrinsic_figures E e];exact f⟩

theorem mode_iff (e : D.A=E.A) : D.JunctionMode v n q ↔ E.JunctionMode v n q :=
  ⟨D.mode_transfer E e,E.mode_transfer D e.symm⟩

end World

def trineCapacity (k : ℕ) :=
  if k%4=2 ∧ 14≤k then 2 else if (k%4=1 ∨ k%4=2) ∧ 9≤k then 1 else 0

def TrineStatistics (k v n : ℕ) :=
  v≤trineCapacity k ∧ (n=0 ∨ (n=1 ∧ v=1 ∧ k%4=2 ∧ 10≤k))

theorem projected_mode : (∃ q, JunctionRule k v n q) ↔ TrineStatistics k v n := by
  unfold JunctionRule TrineStatistics trineCapacity
  constructor
  · rintro ⟨q,w⟩
    split_ifs <;> omega
  intro w
  by_cases b : v=0
  · exact ⟨0,.inl ⟨b,by omega,rfl⟩⟩
  refine ⟨2,?_⟩
  split_ifs at w <;> omega

theorem trine_attains (k : ℕ) : TrineStatistics k (trineCapacity k) 0 :=
  ⟨le_rfl,.inl rfl⟩

theorem minimum_world (hk : 1≤k) : ∃ D : World, Optimal D.A k := by
  obtain ⟨A,x,y,⟨M,m⟩,z⟩ := (graph_minimum hk).1
  exact ⟨⟨A,M,flat_iff_holeFree.mpr y,m⟩,y,⟨M,m⟩,z,x⟩

theorem World.trine_bound (D : World) (T : World.TrineTables)
    (hk : 1≤k) (a : Optimal D.A k) :
    TrineStatistics k (D.forks 3).card D.losses.card := by
  obtain ⟨_,f⟩ := D.has_mode hk a
  exact projected_mode.mp ⟨_,D.mode_necessary T hk a f⟩

theorem plain_mode_if_zero (T : World.TrineTables) (hk : 1≤k)
    (e : trineCapacity k=0) : ∃ D : World, Optimal D.A k ∧ D.JunctionMode 0 0 0 := by
  obtain ⟨D,a⟩ := minimum_world hk
  have w := (D.trine_bound T hk a).1
  exact ⟨D,a,D.no_trine_mode hk a (card_eq_zero.mp (by omega))⟩

end Hex.Honey
