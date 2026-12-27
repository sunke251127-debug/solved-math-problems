import ChartMIS

/-! The distribution is defined on the actual maximum independent sets
of the graph. It is independent of the chosen perfect matching. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A : Finset Pt} {X : Finset V} {j : ℕ}

def PinPrice (A : Finset Pt) (X : Finset V) (j : ℕ) : Prop :=
  (∃ S, Chart.compels A X S ∧ S.card=j) ∧
  ∀ S, Chart.compels A X S → j ≤ S.card

noncomputable def maxima (A : Finset Pt) :=
  (verts A).powerset.filter fun X => Maximum (· ∈ A) X
noncomputable def bin (A : Finset Pt) (j : ℕ) :=
  (maxima A).filter fun X => PinPrice A X j
noncomputable def frequency (A : Finset Pt) (j : ℕ) := (bin A j).card

theorem in_maxima : X ∈ maxima A ↔ Maximum (· ∈ A) X :=
  ⟨fun h => (mem_filter.mp h).2,fun h =>
    mem_filter.mpr ⟨mem_powerset.mpr (independent_touch.mp h.1).1,h⟩⟩

theorem in_bin : X ∈ bin A j ↔ Maximum (· ∈ A) X ∧ PinPrice A X j := by
  rw [bin,mem_filter,in_maxima]

theorem forcing_bin (A : Finset Pt) : 0 < frequency A (forcing A) := by
  obtain ⟨X,S,m,s,c,u,b⟩ := forcing_minimum A
  exact card_pos.mpr ⟨X,in_bin.mpr ⟨m,⟨S,⟨s,u⟩,c⟩,fun R h => c ▸ b X R m h.1 h.2⟩⟩

theorem forcing_le_bin (h : 0 < frequency A j) : forcing A ≤ j := by
  obtain ⟨X,m⟩ := card_pos.mp h
  obtain ⟨a,⟨S,g,b⟩,_⟩ := in_bin.mp m
  exact (witness_iff A _).mp ⟨X,S,a,g.1,b.le,g.2⟩

theorem forcing_of_bins (p : 0 < frequency A j) (z : ∀ i < j, frequency A i=0) :
    forcing A=j :=
  le_antisymm (forcing_le_bin p) (by_contra fun e =>
    (forcing_bin A).ne' (z _ (lt_of_not_ge e)))

namespace Chart
variable {c : Bool} (F : Chart c)

theorem unpoint_set (X : Finset V) : (X.image F.point).image F.inverse.point=X := by
  rw [image_image]
  simp [Function.comp_def,F.unpoint]

theorem repoint_set (X : Finset V) : (X.image F.inverse.point).image F.point=X := by
  rw [image_image]
  simp [Function.comp_def,F.repoint]

theorem pin_price (a : PinPrice A X j) : PinPrice (A.image F.f) (X.image F.point) j := by
  obtain ⟨⟨S,h,b⟩,t⟩ := a
  refine ⟨⟨_,F.compel h,(card_image_of_injective _ F.point_inj).trans b⟩,?_⟩
  intro R r
  have g := F.inverse.compel r
  rw [F.unimage,F.unpoint_set] at g
  exact (t _ g).trans card_image_le

theorem bin_map (A : Finset Pt) (j : ℕ) :
    bin (A.image F.f) j=(bin A j).image (image F.point) := by
  ext X
  constructor
  · intro u
    obtain ⟨m,g⟩ := in_bin.mp u
    have t := F.inverse.maximum m
    have w := F.inverse.pin_price g
    rw [F.unimage] at t w
    exact mem_image.mpr ⟨_,in_bin.mpr ⟨t,w⟩,F.repoint_set X⟩
  intro u
  obtain ⟨Y,g,rfl⟩ := mem_image.mp u
  exact in_bin.mpr ⟨F.maximum (in_bin.mp g).1,F.pin_price (in_bin.mp g).2⟩

end Chart
theorem Congruent.frequencies {B} (h : Congruent A B) (j) : frequency B j=frequency A j := by
  obtain ⟨_,F,rfl⟩ := h
  rw [frequency,frequency,F.bin_map,card_image_of_injective _ (image_injective F.point_inj)]

end Hex.Honey
