import NineCoverage
import NineKeys
import QuarticReport

/-! All area minimizers of order nine, including exact symmetry
types and short complete invariants for the two notions of equivalence. -/
namespace Hex.Honey.Grow
open Quartic
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
variable {A B : Finset Pt}

theorem report9 : FullReport NineBook.family 9 82017 154 156 :=
  NineBook.witness.report NineBook.unique NineBook.coverage

theorem complete9 : Catalogue NineBook.family 9 82017 := report9.catalogue

theorem N_nine : N 9=82017 := complete9.number

theorem direct_nine : DirectCount (fun A => Optimal A 9) 163880 :=
  report9.symmetry_counts.2.2.2

theorem mirror_nine :
    CountsClasses (fun A => Optimal A 9 ∧ ParityMotion true A A) 154 :=
  report9.symmetry_counts.1

theorem half_nine :
    CountsClasses (fun A => Optimal A 9 ∧ HalfTurn A) 156 :=
  report9.symmetry_counts.2.1

theorem rigid_nine :
    CountsClasses (fun A => Optimal A 9 ∧ Asymmetric A) 81707 :=
  report9.symmetry_counts.2.2.1

theorem nine_symmetries (x : Optimal A 9) :
    (ParityMotion true A A ↔ hand (moment A)=0) ∧
    (Turning A ↔ moment3 A=0) ∧ (Turning A ↔ HalfTurn A) ∧
    (Asymmetric A ↔ hand (moment A)≠0 ∧ moment3 A≠0) :=
  report9.tests x

theorem mirror_or_half (x : Optimal A 9) :
    Asymmetric A ∨ (ParityMotion true A A ∧ ¬HalfTurn A) ∨
      (HalfTurn A ∧ ¬ParityMotion true A A) :=
  (report9.analysis.signs x).either

theorem classify_nine (x : Optimal A 9) (y : Optimal B 9) :
    Congruent A B ↔ residue A=residue B := report9.free x y

theorem classify_nine_direct (x : Optimal A 9) (y : Optimal B 9) :
    Direct A B ↔ signedLabel A=signedLabel B := report9.direct x y

end Hex.Honey.Grow
