import BoughDecode
import BoughPair
import GroveCounts

/-! Show that listed geometric examples exhaust the abstract upper bound. A short list of positive multiplicities suffices for pairwise distinction. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
def sampleKey (d : ℕ) (L : List ℕ) :=
  (List.range d).map fun i => L.count (i+1)

variable {Q : List (List ℕ)} {d : ℕ}

def samples (n x y z : ℕ) (Q : List (List ℕ)) :=
  Q.map fun L : List ℕ => sheet (cells n) x y z (↑L)

theorem sampleKey_const {L M : List ℕ}
    (h : sheet (cells n) x y z (↑L)=sheet (cells n) x y z (↑M)) :
    sampleKey d L=sampleKey d M := by
  apply List.map_congr_left
  intro i _
  simpa only [Multiset.coe_count] using sheet_pick h (show 1≤i+1 by omega)

theorem samples_distinct (h : (Q.map (sampleKey d)).Nodup) (n x y z : ℕ) :
    (samples n x y z Q).Nodup := by
  rw [List.Nodup,List.pairwise_map] at h
  rw [samples,List.Nodup,List.pairwise_map]
  exact h.imp fun m e => m (sampleKey_const e)

theorem samples_in (v : Shores.Five.Valid x y z) (o : n=total x y z)
    (p : ∀ L ∈ Q, Produced n x y z (↑L) ∧ Produced n x z y (↑L)) :
    (samples n x y z Q).toFinset ⊆ census n := by
  intro T m
  obtain ⟨L,t,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  exact census_in.mpr ⟨_,paired v o (p L t).1 (p L t).2⟩

theorem samples_count (h : (Q.map (sampleKey d)).Nodup) (n x y z : ℕ) :
    (samples n x y z Q).toFinset.card=Q.length := by
  rw [List.toFinset_card_of_nodup (samples_distinct h n x y z),samples,List.length_map]

theorem samples_complete (v : Shores.Five.Valid x y z) (o : n=total x y z)
    (p : ∀ L ∈ Q, Produced n x y z (↑L) ∧ Produced n x z y (↑L))
    (h : (Q.map (sampleKey d)).Nodup) (u : (census n).card≤Q.length) :
    census n=(samples n x y z Q).toFinset :=
  (eq_of_subset_of_card_le (samples_in v o p) (u.trans_eq (samples_count h n x y z).symm)).symm

end Forests
end Hex.Honey
