import RadialPacking
import CinderCensus

/-! Increment the third gap by one. The zero slice and its complement account for both terms of the second correction. -/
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

def liftKey (l : TrioKey) : TrioKey := (l.1,l.2.1,l.2.2+1)

theorem liftKey_inj : Function.Injective liftKey := by
  rintro ⟨i,j,u⟩ ⟨a,b,c⟩ e
  simpa [liftKey] using e

theorem gap_sum (n : ℕ) :
    (wall n).card + (box n 11 5 4 2).card=(box n 9 5 4 2).card := by
  have e : box n 9 5 4 2=wall n ∪ (box n 11 5 4 2).image liftKey := by
    ext ⟨i,j,c⟩
    rw [mem_union,wall,mem_filter,box_mem,box_mem,mem_image]
    change _ ↔ (_ ∧ c=0) ∨ _
    constructor
    · intro h
      by_cases t : c=0
      · left;omega
      right
      exact ⟨(i,j,c-1),(box_mem ..).mpr (by omega),by simp [liftKey,show c-1+1=c by omega]⟩
    rintro (p|⟨⟨u,v,w⟩,s,t⟩)
    · omega
    rw [box_mem] at s
    simp only [liftKey,Prod.mk.injEq] at t
    omega
  have d : Disjoint (wall n) ((box n 11 5 4 2).image liftKey) := by
    rw [disjoint_left]
    rintro a h m
    obtain ⟨b,_,rfl⟩ := mem_image.mp m
    exact Nat.succ_ne_zero _ (mem_filter.mp h).2
  rw [e,card_union_of_disjoint d,card_image_of_injective _ liftKey_inj]

theorem discount (n : ℕ) :
    ((observationSet n 2).card:ℤ)+(observationSet n 3).card =
      Shores.Annual.ways 7 [5,3,2,1] n+Shores.Annual.ways 9 [5,4,2,1] n := by
  rw [(exact_counts n).2.1,(exact_counts n).2.2,← packingE,← packingF]
  have := gap_sum n
  omega

end Radial
end Hex.Honey
