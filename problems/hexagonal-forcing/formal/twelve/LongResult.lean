import StepLaw
import DeepKeys

/-! Joint optima at the first two orders with two hubs.
The chart statements hold for every choice of perfect matching. -/
namespace Hex.Honey
open Finset Charge Radial Grow World
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
variable {A : Finset Pt}

namespace Grow

theorem eleven_band :
    JointCatalogue line000 11 651 ∧ jointMultiplicity 11 (readout 11 [0,0,0])=651 :=
  divide_eleven heavy_tables defect_tables single_six J_9_to_16.2.2.1.ge book000 unique_long11

theorem twelve_bands :
    TwoBands 12 line100 line010 (readout 12 [1,0,0]) (readout 12 [0,1,0]) 3694 1898 :=
  divide_twelve heavy_tables defect_tables single_six J_9_to_16.2.2.2.1.ge
    book100 book010 unique_long12

theorem complete_joint11 : JointCatalogue line000 11 651 := eleven_band.1

theorem complete_joint12 : JointCatalogue (line100++line010) 12 5592 := twelve_bands.all

theorem multiplicities11 : jointMultiplicity 11 (Charge.shifted 11 list000)=651 := by
  rw [← read000]
  exact eleven_band.2

theorem multiplicities12 :
    jointMultiplicity 12 (Charge.shifted 12 list100)=3694 ∧
    jointMultiplicity 12 (Charge.shifted 12 list010)=1898 := by
  rw [← read100,← read010]
  exact twelve_bands.numbers

theorem spectra11 (a : JointOptimal A 11) : frequency A=Charge.shifted 11 list000 := by
  rw [← read000]
  exact (eleven_only heavy_tables defect_tables single_six book000 a).2

theorem spectra12 (a : JointOptimal A 12) :
    frequency A=Charge.shifted 12 list100 ∨ frequency A=Charge.shifted 12 list010 := by
  rw [← read100,← read010]
  exact twelve_bands.spectra a

end Grow

theorem World.assembly11 (D : World) (a : JointOptimal D.A 11) :
    Within line000 D.A ∧ D.Reading 2 [0,0,0] := by
  refine ⟨complete_joint11.covers.mpr a,(joint_decode D (by decide) a).mpr ⟨?_,?_⟩⟩
  · exact words_iff.mpr (by decide)
  rw [read000]
  exact spectra11 a

theorem World.assembly12 (D : World) (a : JointOptimal D.A 12) :
    (Within line100 D.A ↔ D.Reading 2 [1,0,0]) ∧
    (Within line010 D.A ↔ D.Reading 2 [0,1,0]) := by
  have d (W : List ℕ) (m : W ∈ words 3 1) :
      D.Reading 2 W ↔ frequency D.A=readout 12 W :=
    (joint_decode D (by decide) a).trans (and_iff_right m)
  rw [twelve_bands.left,twelve_bands.right,and_iff_right a,and_iff_right a,
    d [1,0,0] (words_iff.mpr (by decide)),d [0,1,0] (words_iff.mpr (by decide))]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem World.bottom12 (D : World) (a : JointOptimal D.A 12) :
    (frequency D.A 12=38112 ↔ D.Reading 2 [1,0,0]) ∧
    (frequency D.A 12=37888 ↔ D.Reading 2 [0,1,0]) := by
  obtain ⟨x,y⟩ := D.assembly12 a
  rw [← x,← y,twelve_bands.left,twelve_bands.right,and_iff_right a,and_iff_right a]
  rcases twelve_bands.spectra a with h|h
  · rw [h,word_bottom]
    exact ⟨iff_of_true (by decide +kernel) rfl,iff_of_false (by decide +kernel) two_twelve⟩
  rw [h,word_bottom]
  exact ⟨iff_of_false (by decide +kernel) two_twelve.symm,iff_of_true (by decide +kernel) rfl⟩

theorem jointN_eleven_twelve : jointN 11=651 ∧ jointN 12=5592 :=
  ⟨complete_joint11.number,complete_joint12.number⟩

theorem jointN_to_twelve :
    jointN 1=1 ∧ jointN 2=1 ∧ jointN 3=1 ∧ jointN 4=3 ∧ jointN 5=4 ∧
    jointN 6=11 ∧ jointN 7=17 ∧ jointN 8=80 ∧ jointN 9=364 ∧ jointN 10=1428 ∧
    jointN 11=651 ∧ jointN 12=5592 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := jointN_to_ten
  exact ⟨a,b,c,d,e,f,g,h,i,j,jointN_eleven_twelve⟩

end Hex.Honey
