import NoTrineDetail
import TrineSpectrum
import GridSeason

/-! A single classification for all positive orders. It is independent of the matching and distinguishes all stabilizers up to grid conjugacy. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {r : ℕ} {b e : Bool}

def Rule (k v n q r : ℕ) (b s e : Bool) :=
  if v=0 then n=0 ∧ q=0 ∧ GridOrders k r b s e ∧ ¬(9≤k ∧ k%8=1 ∧ s=true)
  else Marked k v n q r b s e

def Joint (k v n q r : ℕ) (b s e : Bool) :=
  ∃ A, Optimal A k ∧ ShowsMode A v n q ∧ GridType A r b s e

theorem binary_grid (hk : 1≤k) : Joint k 0 0 0 r b s e ↔
    GridOrders k r b s e ∧ ¬(9≤k ∧ k%8=1 ∧ s=true) := by
  constructor
  · rintro ⟨A,a,t,d⟩
    obtain ⟨h,u⟩ := (plain_signs hk).mp ⟨A,a,t,d.1⟩
    exact ⟨⟨h,(grid_orders hk a d.1).mp d⟩,u⟩
  rintro ⟨⟨h,w⟩,t⟩
  obtain ⟨_,a,y,d⟩ := (plain_signs hk).mpr ⟨h,t⟩
  exact ⟨_,a,y,(grid_orders hk a d).mpr w⟩

theorem joint_iff (hk : 1≤k) : Joint k v n q r b s e ↔ Rule k v n q r b s e := by
  by_cases u : v=0
  · subst v
    rw [Rule,if_pos rfl,← binary_grid hk]
    constructor
    · rintro ⟨A,a,t,d⟩
      have m := (junction_exact hk).mp ⟨A,a,t⟩
      have z : n=0 ∧ q=0 := by unfold JunctionRule at m;omega
      obtain ⟨rfl,rfl⟩ := z
      exact ⟨rfl,rfl,A,a,t,d⟩
    rintro ⟨rfl,rfl,w⟩
    exact w
  rw [Rule,if_neg u]
  exact grid_iff hk (Nat.pos_of_ne_zero u)

theorem forget_grid (hk : 1≤k) :
    (∃ r b s e, Joint k v n q r b s e) ↔ JunctionRule k v n q := by
  constructor
  · rintro ⟨_,_,_,_,A,a,t,_⟩
    exact (junction_exact hk).mp ⟨A,a,t⟩
  intro y
  obtain ⟨A,a,t⟩ := (junction_exact hk).mpr y
  obtain ⟨r,b,s,e,d⟩ := grid_complete A
  exact ⟨_,_,_,_,A,a,t,d⟩

theorem forget_profile (hk : 1≤k) :
    (∃ v n q, Joint k v n q r b s e) ↔ GridOrders k r b s e := by
  constructor
  · rintro ⟨_,_,_,A,a,_,d⟩
    exact (grid_spectrum hk).mp ⟨A,a,d⟩
  intro y
  obtain ⟨A,a,d⟩ := (grid_spectrum hk).mpr y
  obtain ⟨M,u⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,u⟩
  obtain ⟨q,t⟩ := D.has_mode hk a
  exact ⟨_,_,_,A,a,⟨D,rfl,t⟩,d⟩

end Ternary

end Hex.Honey
