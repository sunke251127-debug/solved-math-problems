import MomentLaw
import WingDivision
import PriceTest
import PairTables
import LongLeaf5
import LongLeaf6
import ReviewJ10
import ReviewJ12
import WingGroups9
import WingGroups10

/-! All joint minima at nine and ten, separated into their spectral bands. -/
namespace Hex.Honey
open Finset Charge Grow World
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
variable {A : Finset Pt} {d e k : ℕ}

namespace Grow

theorem nine_bands :
    TwoBands 9 group53 group44 (readout 9 [2,0]) (readout 9 [1,1]) 234 130 :=
  divide_wings heavy_tables defect_tables single_six (by decide) (by decide)
    J_9_to_16.1.ge (by intros;omega) two_nine group53_ok group44_ok unique9
    ten_leaves short_side next_side next_side
    addJ10_checked addJ6_checked addJ8_checked addJ8_checked

theorem ten_bands :
    TwoBands 10 group63 group54 (readout 10 [3,0]) (readout 10 [2,1]) 732 696 :=
  divide_wings heavy_tables defect_tables single_six (by decide) (by decide)
    J_9_to_16.2.1.ge (by intros;omega) two_ten group63_ok group54_ok unique10
    (dozen_leaves single_six) short_side ten_leaves next_side
    addJ12_checked addJ6_checked addJ10_checked addJ8_checked

theorem complete_joint9 : JointCatalogue wingSet9 9 364 := nine_bands.all

theorem complete_joint10 : JointCatalogue wingSet10 10 1428 := ten_bands.all

theorem multiplicities9 :
    jointMultiplicity 9 (Charge.shifted 9 list20)=234 ∧ jointMultiplicity 9 (Charge.shifted 9 list11)=130 := by
  rw [← read20,← read11]
  exact nine_bands.numbers

theorem multiplicities10 :
    jointMultiplicity 10 (Charge.shifted 10 list30)=732 ∧ jointMultiplicity 10 (Charge.shifted 10 list21)=696 := by
  rw [← read30,← read21]
  exact ten_bands.numbers

theorem spectra9 (a : JointOptimal A 9) :
    frequency A=Charge.shifted 9 list20 ∨ frequency A=Charge.shifted 9 list11 := by
  rw [← read20,← read11]
  exact nine_bands.spectra a

theorem spectra10 (a : JointOptimal A 10) :
    frequency A=Charge.shifted 10 list30 ∨ frequency A=Charge.shifted 10 list21 := by
  rw [← read30,← read21]
  exact ten_bands.spectra a

end Grow

theorem World.price_pair_iff (D : World) (g : 7≤k) (l : k≤10) (a : JointOptimal D.A k) :
    D.PricePair d e ↔ k=7+d+e ∧ frequency D.A=readout k [d,e] :=
  D.pair_test heavy_tables defect_tables single_six g l a

theorem World.assembly9 (D : World) (a : JointOptimal D.A 9) :
    (Within group53 D.A ↔ D.PricePair 2 0) ∧ (Within group44 D.A ↔ D.PricePair 1 1) := by
  simp only [nine_bands.left,nine_bands.right,
    D.price_pair_iff (by decide) (by decide) a,a,true_and,Nat.reduceAdd]

theorem World.assembly10 (D : World) (a : JointOptimal D.A 10) :
    (Within group63 D.A ↔ D.PricePair 3 0) ∧ (Within group54 D.A ↔ D.PricePair 2 1) := by
  simp only [ten_bands.left,ten_bands.right,
    D.price_pair_iff (by decide) (by decide) a,a,true_and,Nat.reduceAdd]

theorem jointN_nine_ten : jointN 9=364 ∧ jointN 10=1428 :=
  ⟨complete_joint9.number,complete_joint10.number⟩

theorem jointN_to_ten :
    jointN 1=1 ∧ jointN 2=1 ∧ jointN 3=1 ∧ jointN 4=3 ∧ jointN 5=4 ∧
    jointN 6=11 ∧ jointN 7=17 ∧ jointN 8=80 ∧ jointN 9=364 ∧ jointN 10=1428 := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := jointN_to_eight
  exact ⟨a,b,c,d,e,f,g,h,jointN_nine_ten⟩

end Hex.Honey
