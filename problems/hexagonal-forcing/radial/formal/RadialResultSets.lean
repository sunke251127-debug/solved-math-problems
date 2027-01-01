import RadialProject
import RadialOrders
import RadialFibers
import RadialClimb

/-! From any complete finite grouping catalogue, identify the reduced records and the finite fibers over them. Precisely the large fibers contribute to the count difference. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}

variable {U V : Multiset ℕ} {r : ℕ}

def Complete (k : ℕ) (S : Finset (Multiset (Multiset ℕ))) :=
  ∀ F, F∈S ↔ Occurs k F

variable {S : Finset (Multiset (Multiset ℕ))}

theorem Complete.fiber_exact (b : Complete k S) (d : 3≤k) :
    F ∈ fiber S (projectRecord k) Z ↔ Recorded k Z F := by
  rw [fiber_mem,b,recorded_iff d]

theorem Complete.image_exact (b : Complete k S) (d : 3≤k) :
    Z ∈ S.image (projectRecord k) ↔ ∃ D : World, Optimal D.A k ∧ Seen D.A Z := by
  constructor
  · intro p
    obtain ⟨F,q⟩ := fiber_nonempty p
    obtain ⟨D,a,c,_⟩ := (b.fiber_exact d).mp q
    exact ⟨D,a,c⟩
  rintro ⟨D,a,c⟩
  have h := (b.fiber_exact d).mpr (show Recorded k Z D.forkSizes from ⟨D,a,c,rfl⟩)
  exact mem_image.mpr ⟨_,fiber_mem.mp h⟩

theorem Complete.at_least (b : Complete k S) (d : 3≤k) :
    Choices k r Z ↔ r≤(fiber S (projectRecord k) Z).card := by
  constructor
  · rintro ⟨L,u,p⟩
    have e : L=fiber S (projectRecord k) Z := by
      ext G
      rw [p,b.fiber_exact d]
    rwa [← e]
  intro u
  exact ⟨_,u,fun _ => b.fiber_exact d⟩

theorem Complete.high_exact (b : Complete k S) (d : 3≤k) (c : 1≤r) :
    Z ∈ high S (projectRecord k) r ↔ Choices k r Z := by
  rw [high,mem_filter,b.at_least d]
  refine ⟨And.right,fun u => ⟨?_,u⟩⟩
  obtain ⟨F,q⟩ := card_pos.mp (c.trans u)
  exact mem_image.mpr ⟨F,fiber_mem.mp q⟩

theorem Complete.count (b : Complete k S) (d : 3≤k) :
    S.card=(S.image (projectRecord k)).card+
      (high S (projectRecord k) 2).card+(high S (projectRecord k) 3).card := by
  apply triple_count
  intro Z _
  by_contra! a
  exact never_four (by omega : 1≤k) ⟨Z,(b.at_least d).mpr a⟩

theorem Complete.unique (b : Complete k S) (d : 3≤k) (e : k%4≠2) :
    (S.image (projectRecord k)).card=S.card := by
  have h (r) (u : 2≤r) : high S (projectRecord k) r=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro Z p
    have a := (b.high_exact d (by omega : 1≤r)).mp p
    exact e (first_order (by omega : 1≤k) u ⟨Z,a⟩).2
  have t := b.count d
  rw [h 2 le_rfl,h 3 (by decide),card_empty] at t
  exact t.symm

theorem Complete.saving (b : Complete (degree n) S) (l : 1≤n) :
    (S.card:ℤ)=((S.image (projectRecord (degree n))).card:ℤ)+
      (Shores.Annual.ways 7 [5,3,2,1] n+Shores.Annual.ways 9 [5,4,2,1] n) := by
  have d : 3≤degree n := by unfold degree;omega
  have h (r) (u : 2≤r) : high S (projectRecord (degree n)) r=observationSet n r := by
    ext X
    rw [b.high_exact d (by omega : 1≤r),multiple_records l u]
  have t := b.count d
  rw [h 2 le_rfl,h 3 (by decide)] at t
  rw [← discount]
  omega

end Radial
end Hex.Honey
