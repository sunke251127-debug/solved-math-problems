import StarSigns
import Calculate12

/-! The global symmetry census at twelve depends only on the two symmetric subfamilies. No assumption on the sizes of the other three is used. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}


variable (p : Complete Z ⟨114144,479,73,258⟩)
include p

theorem half_twelve : CountsClasses (fun A => Optimal A 12 ∧ Twofold A) 489 :=
  combine_symmetric (fun _ a h => (Test.symmetry a).mp (Test.moved_iff.mpr (.inl h)))
    StarSigns.count_half p.half

theorem keep_twelve : CountsClasses (fun A => Optimal A 12 ∧ AxisSign false A) 73 :=
  combine_symmetric (fun _ _ x b => b.no_flip x.mirror) (StarSigns.count_axis false) p.keep

theorem exchange_twelve : CountsClasses (fun A => Optimal A 12 ∧ AxisSign true A) 258 :=
  combine_symmetric (fun _ _ x b => b.no_flip x.mirror) (StarSigns.count_axis true) p.swap

theorem mirrors_twelve : CountsClasses (fun A => Optimal A 12 ∧ ParityMotion true A A) 331 :=
  combine_symmetric (fun _ _ x b => b.no_flip x) Star12.breakdown.1 p.mirror

theorem symmetries_twelve : CountsClasses (fun A => Optimal A 12 ∧ ¬Asymmetric A) 820 :=
  combine_symmetric (fun _ _ x => x) StarSigns.symmetric p.symmetric

theorem two_cases : CountsClasses (fun A => Class12 .star4 A ∨ Class12 .middle8 A) 114199 :=
  unite Star12.count p.count fun _ => star_apart

theorem two_direct :
    DirectCount (fun A => Class12 .star4 A ∨ Class12 .middle8 A) 228067 :=
  direct_union Star12.breakdown.2.2.2 p.direct (fun e x => e.class12 x) middle_stable
    (fun _ => star_apart)

end Saddle
end Grow
end Hex.Honey
