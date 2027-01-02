import DeltaTally
import DeltaDecode
import TrineResult

/-! Read the number of trivalent gates directly from unpaired side sizes. This needs neither the forcing number as input nor the full incidence tree. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta
variable {s : D.Gate}

theorem lone_peaks (hk : 3≤k) (a : Optimal D.A k) (z : D.forks 3={t}) :
    Shores.Delta.variation D.A=3 ∧ Seen D.A (D.widths t) := by
  have v : t ∈ D.forks 3 := by rw [z];simp
  have g := D.peaks_echo hk a
  rw [peaks,z,sum_singleton] at g
  exact Shores.Delta.single (D.widths_triple hk a v) g

theorem twin_peaks (hk : 3≤k) (a : Optimal D.A k) (n : t≠s) (z : D.forks 3={t,s}) :
    (Shores.Delta.variation D.A=6 ∧ Seen D.A (D.widths t+D.widths s)) ∨
    (Shores.Delta.variation D.A=4 ∧ ∃ Z, Seen D.A Z ∧ Torn D.A.card (D.widths t) (D.widths s) Z) := by
  have v : t ∈ D.forks 3 := by rw [z];simp
  have u : s ∈ D.forks 3 := by rw [z];simp
  have g := D.peaks_echo hk a
  rw [peaks,z,sum_pair n] at g
  exact Shores.Delta.double (D.widths_triple hk a v) (D.widths_triple hk a u) g

theorem fork_readout (hk : 3≤k) (a : Optimal D.A k) :
    ((D.forks 3).card=0 ∧ Shores.Delta.variation D.A=0) ∨
    ((D.forks 3).card=1 ∧ Shores.Delta.variation D.A=3) ∨
    ((D.forks 3).card=2 ∧ (Shores.Delta.variation D.A=4 ∨ Shores.Delta.variation D.A=6)) := by
  have v : (D.forks 3).card ≤ 2 := by
    have w := (maximum_triples (show 1≤k by omega)).1 D a
    unfold trineCapacity at w
    split_ifs at w <;> omega
  by_cases u : (D.forks 3).card=0
  · have e := D.peaks_echo hk a
    rw [peaks,card_eq_zero.mp u,sum_empty] at e
    exact .inl ⟨u,(Shores.Delta.empty e).total.trans Multiset.card_zero⟩
  by_cases w : (D.forks 3).card=1
  · obtain ⟨t,d⟩ := card_eq_one.mp w
    exact .inr (.inl ⟨w,(D.lone_peaks hk a d).1⟩)
  have f : (D.forks 3).card=2 := by omega
  obtain ⟨t,s,n,d⟩ := card_eq_two.mp f
  exact .inr (.inr ⟨f,(D.twin_peaks hk a n d).elim (fun h => .inr h.1) (fun h => .inl h.1)⟩)

theorem forks_value (hk : 3≤k) (a : Optimal D.A k) :
    (D.forks 3).card=(Shores.Delta.variation D.A+2)/3 := by
  have h := D.fork_readout hk a
  omega

end World
end Hex.Honey
