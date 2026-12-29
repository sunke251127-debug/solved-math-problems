import Rates12
import BookTwins

/-! Recover each orbit count, both for a test and for its complement, without materializing a second catalogue. -/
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
variable {c : Tally}

theorem middle_stable : Stable (Class12 .middle8) := fun e x => e.class12 x

namespace Complete
variable (p : Complete Z c)
include p

theorem count : CountsClasses (Class12 .middle8) c.n :=
  p.roster.number middle_stable p.census.length

theorem subset (f : Test) : CountsClasses (fun A => Class12 .middle8 A ∧ f.holds A) (f.amount c) :=
  p.roster.select middle_stable f.stable (f:=chosen f) (fun _ _ => decide_eq_true_iff)
    (p.census.count f)

theorem rest (f : Test) : CountsClasses (fun A => Class12 .middle8 A ∧ ¬f.holds A)
    (c.n-f.amount c) := by
  apply p.roster.select middle_stable (fun e x y => x (f.stable e.symm y))
    (f:=fun E => !chosen f E)
  · intro E _
    simp [chosen]
  have t := (List.filter_append_perm (chosen f) Z).length_eq
  rw [List.length_append,p.census.count,p.census.length] at t
  omega

theorem half : CountsClasses (fun A => Class12 .middle8 A ∧ Twofold A) c.half :=
  (p.subset .half).rewrite fun _ => and_congr_right fun _ => Test.half_iff

theorem keep : CountsClasses (fun A => Class12 .middle8 A ∧ AxisSign false A) c.keep :=
  (p.subset .keep).rewrite fun _ => and_congr_right fun _ => Test.keep_iff

theorem swap : CountsClasses (fun A => Class12 .middle8 A ∧ AxisSign true A) c.swap :=
  (p.subset .swap).rewrite fun _ => and_congr_right fun _ => Test.swap_iff

theorem mirror : CountsClasses (fun A => Class12 .middle8 A ∧ ParityMotion true A A)
    (c.keep+c.swap) :=
  (p.subset .mirror).rewrite fun _ => and_congr_right fun _ => Test.mirror_iff

theorem symmetric : CountsClasses (fun A => Class12 .middle8 A ∧ ¬Asymmetric A)
    (c.half+c.keep+c.swap) :=
  (p.subset .nontrivial).rewrite fun _ => and_congr_right fun a => Test.symmetry a.1

theorem rigid : CountsClasses (fun A => Class12 .middle8 A ∧ Asymmetric A)
    (c.n-(c.half+c.keep+c.swap)) :=
  (p.rest .nontrivial).rewrite fun _ => and_congr_right fun a =>
    (not_congr (Test.symmetry a.1)).trans not_not

theorem direct : DirectCount (Class12 .middle8) (c.keep+c.swap+2*(c.n-(c.keep+c.swap))) :=
  count_hands p.mirror (p.rest .mirror) middle_stable

end Complete

end Saddle
end Grow
end Hex.Honey
