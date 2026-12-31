import Rates12
import Star12
import BookParts

/-! Recover all five symmetry counts in the four-arm class. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}


namespace StarSigns

theorem no_mirror (a : Class12 .star4 A) : ¬ParityMotion true A A :=
  fun x => no_entries Star12.breakdown.1 ⟨a,x⟩

theorem count_axis (s : Bool) : CountsClasses (fun A => Class12 .star4 A ∧ AxisSign s A) 0 := by
  apply Star12.breakdown.1.rewrite
  intro A
  exact and_congr_right fun h => ⟨fun x => (no_mirror h x).elim,AxisSign.mirror⟩

theorem count_half : CountsClasses (fun A => Class12 .star4 A ∧ Twofold A) 10 :=
  Star12.breakdown.2.1.rewrite fun _ => and_congr_right fun _ => Test.old_half

theorem symmetric : CountsClasses (fun A => Class12 .star4 A ∧ ¬Asymmetric A) 10 := by
  apply count_half.rewrite
  intro A
  refine and_congr_right fun h => ?_
  rw [← Test.symmetry h.1,Test.moved_iff,or_iff_left (no_mirror h)]

end StarSigns

theorem star_apart (a : Class12 .star4 A) (b : Class12 .middle8 A) : False := by
  have x := (partition12.mp a.1).unique a b
  contradiction

theorem combine_symmetric {P : Finset Pt → Prop}
    (z : ∀ A, Optimal A 12 → P A → ¬Asymmetric A)
    (s : CountsClasses (fun A => Class12 .star4 A ∧ P A) n)
    (t : CountsClasses (fun A => Class12 .middle8 A ∧ P A) k) :
    CountsClasses (fun A => Optimal A 12 ∧ P A) (n+k) := by
  apply (unite s t (fun _ x y => star_apart x.1 y.1)).rewrite
  intro A
  constructor
  · rintro (⟨a,h⟩|⟨a,h⟩) <;> exact ⟨a.1,h⟩
  rintro ⟨a,h⟩
  obtain ⟨j,u,_⟩ := partition12.mp a
  rcases u.symmetric (z A a h) with rfl|rfl
  · exact .inl ⟨u,h⟩
  exact .inr ⟨u,h⟩

end Saddle
end Grow
end Hex.Honey
