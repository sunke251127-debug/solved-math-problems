import SummitSymmetry

/-! Frequencies by lattice stabilizer for all symmetric order-ten optima, including the count modulo orientation-preserving motions. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Books Census16 PointGroup

structure ThreeTallies (Z W U : Stock) : Prop where
  four : Result (OfTree 4) Z ⟨35430,403,0,120⟩
  six : Result (OfTree 6) W ⟨13398,261,0,85⟩
  thirty : Result (OfTree 30) U ⟨72437,324,47,272⟩

def SymmetricTen (A : Finset Pt) := Optimal A 10 ∧ ¬Asymmetric A

theorem stable_symmetry : Stable SymmetricTen := by
  intro A B e h
  have w := e.convey h.1
  exact ⟨w,(symmetry_ten w).mp (Test.nontrivial.stable e ((symmetry_ten h.1).mpr h.2))⟩

variable {Y₀ : Stock}
namespace ThreeTallies
variable (doc : ThreeTallies Z W Y₀)
include doc

theorem all : CountsClasses SymmetricTen 1512 := by
  apply (by_three (doc.four.test .nontrivial) (doc.six.test .nontrivial)
    (doc.thirty.test .nontrivial)).rewrite
  exact fun _ => and_congr_right symmetry_ten

theorem half : CountsClasses (fun A => Optimal A 10 ∧ Twofold A) 988 := by
  apply (by_three (doc.four.test .half) (doc.six.test .half) (doc.thirty.test .half)).rewrite
  exact fun _ => and_congr_right (fun _ => Test.half_iff)

theorem preserve : CountsClasses (fun A => Optimal A 10 ∧ AxisSign false A) 47 := by
  apply (by_three (doc.four.test .keep) (doc.six.test .keep) (doc.thirty.test .keep)).rewrite
  exact fun _ => and_congr_right (fun _ => Test.keep_iff)

theorem exchange : CountsClasses (fun A => Optimal A 10 ∧ AxisSign true A) 477 := by
  apply (by_three (doc.four.test .swap) (doc.six.test .swap) (doc.thirty.test .swap)).rewrite
  exact fun _ => and_congr_right (fun _ => Test.swap_iff)

theorem mirrors : CountsClasses (fun A => Optimal A 10 ∧ ParityMotion true A A) 524 := by
  exact by_three (doc.four.test .mirror) (doc.six.test .mirror) (doc.thirty.test .mirror)

theorem direct : DirectCount SymmetricTen 2500 := by
  apply count_hands (k:=524) (n:=988) _ _ stable_symmetry
  · apply doc.mirrors.rewrite
    exact fun _ => ⟨fun h => ⟨⟨h.1,(symmetry_ten h.1).mp
      (Test.moved_iff.mpr (.inr h.2))⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  apply doc.half.rewrite
  intro A
  constructor
  · rintro ⟨a,w⟩
    have z := (turn_label a).mpr w
    exact ⟨⟨a,(symmetry_ten a).mp (Test.moved_iff.mpr (.inl w))⟩,
      ((half_only_iff (by decide) a).mp z.1.1).2⟩
  rintro ⟨⟨a,h⟩,x⟩
  exact ⟨a,(Test.moved_iff.mp ((symmetry_ten a).mpr h)).resolve_right x⟩

end ThreeTallies

end Grow.Saddle.Gauge

end Hex.Honey
