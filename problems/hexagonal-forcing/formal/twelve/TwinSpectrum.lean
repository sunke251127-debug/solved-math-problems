import SmallTurns
import TwinBase2
import TwinBase3
import TwinBase4
import TwinBase5
import TwinBase6
import TwinExtra2
import TwinExtra3
import TwinExtra4
import TwinExtra5
import MiniHalf3
import MiniHalf4
import MiniBare4
import MiniMirror4
import MiniHalf5
import MiniBare5
import MiniMirror5
import MiniHalf6
import MiniBare6
import MiniMirror6

/-! Pure half-turn, one reflection, and no nontrivial symmetry: exact existence thresholds over all orders at least three. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow FourArms

theorem large_twins (m : 7≤k) : Twin k := by
  let n := (k-7)/8
  have h : k=7+8*n ∨ k=8+8*n ∨ k=9+8*n ∨ k=2+8*(n+1) ∨ k=3+8*(n+1) ∨
      k=4+8*(n+1) ∨ k=5+8*(n+1) ∨ k=6+8*(n+1) := by unfold n;omega
  rcases h with h|h|h|h|h|h|h|h <;> rw [h]
  · exact TwinExtra2.twin n
  · exact TwinExtra3.twin n
  · exact TwinExtra4.twin n
  · exact TwinBase2.twin _ (by omega)
  · exact TwinBase3.twin _ (by omega)
  · exact TwinBase4.twin _ (by omega)
  · exact TwinBase5.twin _ (by omega)
  exact TwinBase6.twin _ (by omega)

theorem half_only_optima (hk : 3≤k) : Realized k OnlyHalf := by
  rcases (show k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ 7≤k by omega) with rfl|rfl|rfl|rfl|u
  · exact MiniHalf3.witness
  · exact MiniHalf4.witness
  · exact MiniHalf5.witness
  · exact MiniHalf6.witness
  exact (large_twins u).1

theorem odd_only_optima (hk : 3≤k) : Realized k (SingleAxis true) ↔ 4≤k := by
  constructor
  · rintro ⟨A,a,h,_⟩
    exact h.min_order hk a
  intro u
  rcases (show k=4 ∨ k=5 ∨ k=6 ∨ 7≤k by omega) with rfl|rfl|rfl|u
  · exact MiniMirror4.witness
  · exact MiniMirror5.witness
  · exact MiniMirror6.witness
  exact (large_twins u).2

theorem mirror_only_optima (hk : 3≤k) : Realized k OnlyMirror ↔ 4≤k := by
  constructor
  · rintro ⟨A,a,h,_⟩
    exact h.min_order hk a
  intro u
  obtain ⟨A,a,w⟩ := (odd_only_optima hk).mpr u
  exact ⟨A,a,w.forget⟩

theorem asymmetric_optima (hk : 3≤k) : Realized k TrivialStabilizer ↔ 4≤k := by
  constructor
  · rintro ⟨A,a,h,_⟩
    exact h.min_order hk a
  intro u
  rcases (show k=4 ∨ k=5 ∨ k=6 ∨ 7≤k by omega) with rfl|rfl|rfl|u
  · exact MiniBare4.witness
  · exact MiniBare5.witness
  · exact MiniBare6.witness
  let n := (k-7)/4
  have h : k=7+4*n ∨ k=8+4*n ∨ k=9+4*n ∨ k=10+4*n := by unfold n;omega
  rcases h with h|h|h|h <;> rw [h]
  · exact TwinExtra2.bare n
  · exact TwinExtra3.bare n
  · exact TwinExtra4.bare n
  exact TwinExtra5.bare n

end Hex.Honey
