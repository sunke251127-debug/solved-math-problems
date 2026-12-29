import End12
import Middle12Data

/-! Unconditional counts for the central eight-port class, and for every symmetric system in the five classes combined. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


namespace Middle12

theorem count : CountsClasses (Class12 .middle8) 114144 :=
  report.count

theorem count_iff (n : ℕ) : CountsClasses (Class12 .middle8) n ↔ n=114144 :=
  ⟨fun t => t.unique count,fun e => e.symm ▸ count⟩

theorem breakdown :
    CountsClasses (fun A => Class12 .middle8 A ∧ Twofold A) 479 ∧
    CountsClasses (fun A => Class12 .middle8 A ∧ AxisSign false A) 73 ∧
    CountsClasses (fun A => Class12 .middle8 A ∧ AxisSign true A) 258 ∧
    CountsClasses (fun A => Class12 .middle8 A ∧ ParityMotion true A A) 331 ∧
    CountsClasses (fun A => Class12 .middle8 A ∧ ¬Asymmetric A) 810 ∧
    CountsClasses (fun A => Class12 .middle8 A ∧ Asymmetric A) 113334 ∧
    DirectCount (Class12 .middle8) 227957 :=
  ⟨report.half,report.keep,report.swap,report.mirror,report.symmetric,report.rigid,report.direct⟩

end Middle12

open Saddle

theorem exact_symmetries12 :
    CountsClasses (fun A => Optimal A 12 ∧ Twofold A) 489 ∧
    CountsClasses (fun A => Optimal A 12 ∧ AxisSign false A) 73 ∧
    CountsClasses (fun A => Optimal A 12 ∧ AxisSign true A) 258 ∧
    CountsClasses (fun A => Optimal A 12 ∧ ParityMotion true A A) 331 ∧
    CountsClasses (fun A => Optimal A 12 ∧ ¬Asymmetric A) 820 :=
  ⟨half_twelve Middle12.report,keep_twelve Middle12.report,exchange_twelve Middle12.report,
    mirrors_twelve Middle12.report,symmetries_twelve Middle12.report⟩

theorem two_classes12 :
    CountsClasses (fun A => Class12 .star4 A ∨ Class12 .middle8 A) 114199 ∧
    DirectCount (fun A => Class12 .star4 A ∨ Class12 .middle8 A) 228067 :=
  ⟨two_cases Middle12.report,two_direct Middle12.report⟩

end Hex.Honey.Grow
