import RoomStart

/-! Allowed terminal types at a fixed order. This bound is uniform over all optimal shapes and all perfect matchings. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

def TerminalRule (k : ℕ) (m : ℤ) :=
  (k=1 ∧ m=0) ∨ (2≤k ∧ m=2) ∨
  (5≤k ∧ (m=16 ∨ m=26)) ∨
  (5≤k ∧ (k%4=1 ∨ k%4=2) ∧ m=34) ∨
  (9≤k ∧ (k%4=1 ∨ k%4=2) ∧ (m=168 ∨ m=94 ∨ m=136))

theorem bound (a : Optimal D.A k) (t : D.Gate) :
    TerminalRule k (inertia (D.room t.val)) := by
  unfold TerminalRule
  have l : 1≤k := a.2.2.1 ▸ D.actual_lower.1
  by_cases h : k=1
  · subst k;exact .inl ⟨rfl,one_value a t⟩
  by_cases z : k≤4
  · exact .inr (.inl ⟨by omega,small_mark a (by omega) z t⟩)
  have b : 3≤k := by omega
  rcases number b a t with ⟨v,_⟩|⟨v,n⟩|⟨v,n⟩
  · omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with v|v|v
    · have := D.bend_period b a n v
      omega
    · omega
    omega
  have := D.fork_min b a ⟨t,(D.at_fork 3).mpr n⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  omega

theorem necessary (e : RealAt k m) : TerminalRule k m := by
  obtain ⟨_,a,D,rfl,t,rfl⟩ := e
  exact bound a t

theorem regular_iff (hk : 3≤k) (a : Optimal D.A k) (t : D.Gate) :
    inertia (D.room t.val)=2 ↔ t ∈ D.forks 1 := by
  rw [D.at_fork]
  have v := number hk a t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  omega

end Grow.Rooms

end Hex.Honey
