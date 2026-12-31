import CinderCanonical

/-! The finite family of reduced observationSet with a prescribed minimum number of distinct listings. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

abbrev TrioKey := ℕ×ℕ×ℕ

def cube (n : ℕ) : Finset TrioKey :=
  (range (n+1)) ×ˢ ((range (n+1)) ×ˢ (range (n+1)))

noncomputable def records (n r : ℕ) : Finset TrioKey :=
  (cube n).filter fun a =>
    SortedFit n a.1 a.2.1 a.2.2 ∧ r ≤ (selectList n a.1 a.2.1 a.2.2).card

def recordTrace (n : ℕ) (a : TrioKey) := trace (cells n) a.1 a.2.1 a.2.2

noncomputable def observationSet (n r : ℕ) : Finset (Multiset ℕ) :=
  (records n r).image (recordTrace n)

def Frequent (n r : ℕ) (Z : Multiset ℕ) : Prop :=
  ∃ L : Finset (Multiset (Multiset ℕ)), r ≤ L.card ∧ ∀ F, F∈L ↔ Listing n Z F

variable {r : ℕ} {Z : Multiset ℕ}

theorem cube_mem : (x,y,z) ∈ cube n ↔ x≤n ∧ y≤n ∧ z≤n := by
  simp [cube,Nat.lt_succ_iff]

theorem records_mem : (x,y,z) ∈ records n r ↔
    SortedFit n x y z ∧ r≤(decoded n x y z).card := by
  rw [records,mem_filter,cube_mem]
  by_cases p : SortedFit n x y z
  · rw [decoder_size p.real]
    have e := p
    unfold SortedFit at e
    exact ⟨fun a => a.2,fun b => ⟨by omega,b⟩⟩
  simp [p]

theorem observationSet_card (n r : ℕ) :
    (observationSet n r).card=(records n r).card := by
  apply card_image_of_injOn
  rintro ⟨x,y,z⟩ p ⟨u,v,w⟩ q e
  obtain ⟨rfl,rfl,rfl⟩ := sorted_ext (records_mem.mp p).1 (records_mem.mp q).1 e
  rfl

theorem observationSet_mem (d : 1≤r) :
    Z ∈ observationSet n r ↔ Frequent n r Z := by
  constructor
  · intro u
    obtain ⟨⟨x,y,z⟩,p,rfl⟩ := mem_image.mp u
    obtain ⟨g,h⟩ := records_mem.mp p
    exact ⟨decoded n x y z,h,fun _ => decode_iff g.real⟩
  rintro ⟨L,u,t⟩
  obtain ⟨F,h⟩ := card_pos.mp (lt_of_lt_of_le (Nat.zero_lt_one) (d.trans u))
  obtain ⟨x,y,z,p,rfl,_⟩ := (t F).mp h
  obtain ⟨i,j,k,q,a⟩ := sorted_exists (h:=cells n) p
  refine mem_image.mpr ⟨(i,j,k),records_mem.mpr ⟨q,?_⟩,a.symm⟩
  have e : decoded n i j k=L := by
    ext G
    rw [decode_iff q.real,← a,t]
  rwa [e]

end Shores.Five
end Hex.Honey
