import GaugeRead
import GaugeNeed
import GaugeChannel

/-! Every distinct pair differs on two panels. The omission family attains each of those supports. -/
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
variable {R S U V : Multiset ℕ} {K : Rows} {a b c d e m : ℕ}
open Channel
variable {P J L : Finset ℕ} {q : ℕ → ℕ} {r t : ℕ}

noncomputable def packets (n x y z : ℕ) := fiber n (Shores.Five.trace (cells n) x y z)

theorem packet_size (p : Shores.Five.Valid x y z) (s : n=total x y z) :
    x+z-1≤(packets n x y z).card := by
  have a : (indices x z).image (caseTable n x y z) ⊆ packets n x y z := by
    intro T h
    obtain ⟨i,w,rfl⟩ := mem_image.mp h
    exact omitted p s (mem_Ico.mp w).1 (mem_Ico.mp w).2
  rw [← indices_card,← card_image_of_injOn (omitted_inj p s)]
  exact card_le_card a

theorem panel_pair (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (a : T ∈ packets n x y z) (b : U ∈ packets n x y z) (f : T≠U) :
    ∃ i ∈ indices x z, ∃ j ∈ indices x z, i≠j ∧
      ∀ m, m ∈ panel n i ∨ m ∈ panel n j → query m T≠query m U := by
  obtain ⟨R,g,h,rfl⟩ := remainder_form p s (fiber_in.mp a)
  obtain ⟨S,l,w,rfl⟩ := remainder_form p s (fiber_in.mp b)
  have e : R.card=S.card := by omega
  have d : R≠S := fun z => f (by rw [z])
  obtain ⟨i,u,o⟩ := strict_bin e d
  obtain ⟨j,v,c⟩ := strict_bin e.symm (Ne.symm d)
  have r : i ∈ indices x z := mem_Ico.mpr (h _ u)
  have t : j ∈ indices x z := mem_Ico.mpr (w _ v)
  refine ⟨i,r,j,t,?_,?_⟩
  · intro a
    subst j
    omega
  intro m g q
  rcases g with g|g
  · exact o.ne' ((local_read p s h w e r g).mp q)
  exact c.ne ((local_read p s h w e t g).mp q)

def picks (P : Finset ℕ) (q : ℕ → ℕ) (n i : ℕ) :=
  P.filter fun a => q a ∈ panel n i

def mass (P : Finset ℕ) (q : ℕ → ℕ) (n i : ℕ) := (picks P q n i).card

def signal (q : ℕ → ℕ) (T : Multiset ℕ) (a : ℕ) := query (q a) T

theorem cheap_pair (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (u : i ∈ indices x z) (v : j ∈ indices x z) (h : i≠j) (P : Finset ℕ) (q : ℕ → ℕ) :
    Disjoint (picks P q n i) (picks P q n j) :=
  disjoint_left.mpr fun _ f g => disjoint_left.mp (panel_split p s u v h)
    (mem_filter.mp f).2 (mem_filter.mp g).2

theorem sharp_pair (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (u : i ∈ indices x z) (v : j ∈ indices x z) (h : i≠j) (P : Finset ℕ) (q : ℕ → ℕ) :
    (differing P (signal q (caseTable n x y z i)) (signal q (caseTable n x y z j))).card=
    mass P q n i + mass P q n j := by
  unfold mass
  rw [← card_union_of_disjoint (cheap_pair p s u v h P q)]
  apply congrArg Finset.card
  ext m
  simp only [differing,signal,picks,mem_filter,mem_union,omitted_support p s u v h,and_or_left]

end Forests
end Hex.Honey
