import TwelveReport
import PathAnchor12

/-! The three rigid families and the two possibly symmetric families form a disjoint union. Full and orientation-preserving counts use different equivalences. -/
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


namespace Census12

def Centered (A : Finset Pt) := Class12 .star4 A ∨ Class12 .middle8 A

def Others (A : Finset Pt) := Class12 .fork6 A ∨ PathClass A

theorem fork_split (x : Class12 .fork6 A) (y : PathClass A) : False := by
  have h := (partition12.mp x.1)
  rcases y with y|y <;> cases h.unique x y

theorem separated (x : Centered A) (y : Others A) : False := by
  have h := (partition12.mp (x.elim And.left And.left))
  rcases x with x|x <;> rcases y with y|y|y <;> cases h.unique x y

theorem all : (fun A => Centered A ∨ Others A)=(fun A => Optimal A 12) := by
  funext A
  apply propext
  constructor
  · rintro ((x|x)|x|x|x) <;> exact x.1
  intro q
  obtain ⟨j,h,_⟩ := partition12.mp q
  cases j
  · exact .inl (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr h))
  exact .inl (.inr h)

theorem centered_stable : Stable Centered :=
  fun e x => x.imp e.class12 e.class12

theorem others_stable : Stable Others :=
  fun e x => x.imp e.class12 fun y => y.imp e.class12 e.class12

theorem others_rigid (x : Others A) : Asymmetric A := by
  rcases x with h|h|h
  · exact h.rigid (.inr (.inl rfl))
  · exact h.rigid (.inl rfl)
  exact h.rigid (.inr (.inr rfl))

theorem others_count (u : CountsClasses (Class12 .fork6) 32110)
    (v : CountsClasses (Class12 .path6) 380491)
    (w : CountsClasses (Class12 .end8) 265436) :
    CountsClasses Others 678037 := by
  have q : CountsClasses PathClass 645927 :=
    unite v w fun _ x y => by cases (partition12.mp x.1).unique x y
  exact unite u q fun _ => fork_split

theorem number (h : CountsClasses Others 678037) :
    CountsClasses (fun A => Optimal A 12) 792236 := by
  rw [← all]
  exact unite two_classes12.1 h fun _ => separated

theorem direct (h : CountsClasses Others 678037) :
    DirectCount (fun A => Optimal A 12) 1584141 := by
  rw [← all]
  exact direct_union two_classes12.2
    (h.doubled others_stable (fun _ x => (others_rigid x).no_flip))
    centered_stable others_stable fun _ => separated

theorem rigid (h : CountsClasses Others 678037) :
    CountsClasses (fun A => Optimal A 12 ∧ Asymmetric A) 791416 := by
  have q : CountsClasses (fun A => Centered A ∧ Asymmetric A) 113379 := by
    apply (unite Star12.breakdown.2.2.1 Middle12.breakdown.2.2.2.2.2.1
      fun _ x y => star_apart x.1 y.1).rewrite
    intro A
    unfold Centered
    tauto
  apply (unite q h fun _ x y => separated x.1 y).rewrite
  intro A
  have u : Optimal A 12 ↔ Centered A ∨ Others A :=
    Iff.of_eq (congrFun all.symm A)
  rw [u]
  have t : Others A → Asymmetric A := others_rigid
  tauto

end Census12

end Saddle
end Grow
end Hex.Honey
