import DeltaEighteen
import DeltaSpectrum

/-! The three signature pairs are all attained on actual optimal systems of order eighteen. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta

theorem book18_exact {W : Multiset (Multiset ℕ)} :
    (∃ D : World, Optimal D.A 18 ∧ (D.forks 3).card=2 ∧ D.forkSizes=W) ↔ W ∈ book18 := by
  constructor
  · rintro ⟨D,a,c,rfl⟩
    obtain ⟨t,i⟩ := card_pos.mp (show 0<(D.forks 3).card by omega)
    obtain ⟨r,p,_⟩ := D.ternary_root (by decide) a i
    exact (D.eighteen_form a c r p).1
  intro g
  simp only [book18,mem_insert,mem_singleton] at g
  rcases g with rfl|rfl|rfl
  · obtain ⟨D,t,s,a,_,n,v,b,c⟩ := six_ray 1
    exact ⟨D,a,by rw [v];simp [n],by rw [D.pair_sizes n v,b,c];decide +kernel⟩
  · obtain ⟨D,t,s,a,_,n,v,b,c⟩ := four_ray 0
    exact ⟨D,a,by rw [v];simp [n],by rw [D.pair_sizes n v,b,c];decide +kernel⟩
  obtain ⟨D,a,b⟩ := TrineW18x4.profile_ray trine_tables 0
  have c := b.1
  obtain ⟨_,r,p,z⟩ := b.2.2.resolve_left (by rintro ⟨y,_⟩;omega)
  exact ⟨D,a,c,(D.eighteen_form a c r p).2 z⟩

end World
end Hex.Honey
