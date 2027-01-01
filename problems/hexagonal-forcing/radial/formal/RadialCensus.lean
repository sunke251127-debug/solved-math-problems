import RadialAtlas
import CinderCensus

/-! The weighted partition counts describe completions by actual systems. For multiplicity at least two, no promise on the input trace is needed. -/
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

def Reduced (Z : Multiset ℕ) := Z.card=4 ∧ ∀ i ∈ Z, i%35≠22

def Choices (k r : ℕ) (Z : Multiset ℕ) :=
  ∃ L : Finset (Multiset (Multiset ℕ)), r≤L.card ∧ ∀ F, F∈L ↔ Recorded k Z F

theorem reduced_trace (_p : Shores.Five.Fits n x y z) :
    Reduced (Shores.Five.trace (cells n) x y z) := by
  constructor
  · simp [Shores.Five.trace]
  intro m e
  simp only [Shores.Five.trace,Multiset.mem_cons,Multiset.notMem_zero,or_false,cells] at e
  omega

theorem at_degree (d : 1≤n) (a : Reduced Z) :
    Recorded (degree n) Z F ↔ Listing n Z F := by
  rw [listing_iff (by unfold degree;omega) a.1 a.2]
  refine ⟨?_,fun h => ⟨_,rfl,h⟩⟩
  rintro ⟨j,e,u⟩
  have : j=n := by unfold degree at e;omega
  rwa [this] at u

theorem actual_records (d : 1≤n) (b : 1≤r) :
    Z∈observationSet n r ↔ Reduced Z ∧ Choices (degree n) r Z := by
  rw [observationSet_mem b]
  constructor
  · rintro ⟨L,s,t⟩
    obtain ⟨u,w⟩ := card_pos.mp (by omega : 0<L.card)
    have a : Reduced Z := by
      obtain ⟨x,y,z,p,q,_⟩ := (t u).mp w
      rw [q]
      exact reduced_trace p
    exact ⟨a,L,s,fun F => (t F).trans (at_degree d a).symm⟩
  rintro ⟨a,L,s,t⟩
  exact ⟨L,s,fun F => (t F).trans (at_degree d a)⟩

theorem multiple_reduced (d : 3≤k) (b : 2≤r) (h : Choices k r Z) : Reduced Z := by
  obtain ⟨L,s,t⟩ := h
  obtain ⟨F,i⟩ := card_pos.mp (by omega : 0<L.card)
  have a : (L.erase F).Nonempty := card_pos.mp (by rw [card_erase_of_mem i];omega)
  obtain ⟨G,j⟩ := a
  obtain ⟨m,n⟩ := mem_erase.mp j
  obtain ⟨D,o,p,rfl⟩ := (t _).mp i
  obtain ⟨E,u,v,rfl⟩ := (t _).mp n
  have g : SameDelta D E :=
    ⟨o.2.2.2.trans u.2.2.2.symm,fun x => (p x).trans (v x).symm⟩
  obtain ⟨l,w⟩ := g.dull o u d d (Ne.symm m)
  refine ⟨p.total.symm.trans l,?_⟩
  exact fun x f e => w ⟨x,by rw [p x];exact Multiset.count_pos.mpr f,e⟩

theorem multiple_records (d : 1≤n) (b : 2≤r) :
    Z∈observationSet n r ↔ Choices (degree n) r Z := by
  rw [actual_records d (by omega : 1≤r)]
  exact ⟨And.right,fun h => ⟨multiple_reduced (by unfold degree;omega) b h,h⟩⟩

theorem count_real (d : 1≤n) :
    ∃ A B C : Finset (Multiset ℕ),
      (∀ Z, Z∈A ↔ Reduced Z ∧ Choices (degree n) 1 Z) ∧
      (∀ Z, Z∈B ↔ Choices (degree n) 2 Z) ∧
      (∀ Z, Z∈C ↔ Choices (degree n) 3 Z) ∧
      A.card=(box n 5 5 3 1).card ∧
      B.card=(box n 7 5 3 2).card+(wall n).card ∧
      C.card=(box n 11 5 4 2).card := by
  exact ⟨observationSet n 1,observationSet n 2,observationSet n 3,
    fun _ => actual_records d le_rfl,fun _ => multiple_records d le_rfl,
    fun _ => multiple_records d (by decide),exact_counts n⟩

end Radial
end Hex.Honey
