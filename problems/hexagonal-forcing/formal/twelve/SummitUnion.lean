import SummitEight

/-! Sum the eight reconstructed classes under both conventions on reflection, and isolate the remaining contribution. -/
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

open Books Census16 PointGroup Shores

variable {U₁ U₂ U₃ U₄ U₅ U₆ U₃₀ : Stock}

theorem last_two (A : Finset Pt) (s : OfTree 28 A) (t : OfTree 30 A) : False :=
  disjoint_trees (by decide +kernel) s t

theorem not_three (A : Finset Pt) (s : MinimalTen A) (t : OfTree 28 A ∨ OfTree 30 A) :
    False := by
  rcases t with t|t
  · exact (by decide +kernel : (sheet 28).1.length ≠ 3) ((minimal_length t).mp s)
  exact (by decide +kernel : (sheet 30).1.length ≠ 3) ((minimal_length t).mp s)

theorem add_eight {P : Finset Pt → Prop} {i j l : ℕ}
    (a : CountsClasses (fun A => MinimalTen A ∧ P A) i)
    (b : CountsClasses (fun A => OfTree 28 A ∧ P A) j)
    (c : CountsClasses (fun A => OfTree 30 A ∧ P A) l) :
    CountsClasses (fun A => EightTrees A ∧ P A) (i+(j+l)) := by
  have t := unite b c (fun _ x y => last_two _ x.1 y.1)
  apply (unite a t (by
    rintro A h (g|g)
    · exact not_three _ h.1 (.inl g.1)
    exact not_three _ h.1 (.inr g.1))).rewrite
  simp only [EightTrees,or_and_right,implies_true]

theorem eight_counts (r : SixBooks U₁ U₂ U₃ U₄ U₅ U₆)
    (j : CountsClasses NegativeTen 1950) (d : Result (OfTree 30) U₃₀ ⟨72437,324,47,272⟩) :
    CountsClasses EightTrees 252025 ∧
    CountsClasses (fun A => EightTrees A ∧ Asymmetric A) 250513 ∧
    DirectCount EightTrees 503526 := by
  have m : CountsClasses (OfTree 28) 1950 := j.rewrite (fun _ => row28)
  have h : CountsClasses (fun A => OfTree 28 A ∧ Asymmetric A) 1950 :=
    m.rewrite (fun _ => (and_iff_left_of_imp (fun z =>
      negative_asymmetric (by decide : 1≤10) (row28.mpr z))).symm)
  have w : CountsClasses (fun A => OfTree 30 A ∧ Asymmetric A) 71794 := by
    apply (d.withoutTest .nontrivial).rewrite
    exact fun _ => and_congr_right fun z => (not_congr (symmetry_ten z.1)).trans not_not
  have g : DirectCount (OfTree 28) 3900 :=
    m.doubled stable_tree (fun _ e => negative_no_flip (by decide : 1≤10) (row28.mpr e))
  refine ⟨unite r.all (unite m d.number last_two) not_three,
    add_eight r.counts.2.1 h w,?_⟩
  have st : Stable (fun A => OfTree 28 A ∨ OfTree 30 A) := by
    intro A B e v
    exact v.imp (stable_tree e) (stable_tree e)
  exact direct_union r.hands
    (direct_union g d.count.2.2.2.2.2 stable_tree stable_tree last_two) minimal_stable st not_three

def OtherTrees (A : Finset Pt) := Optimal A 10 ∧ ¬EightTrees A

theorem plain_remainder : Stable OtherTrees ∧ ∀ A, OtherTrees A → Asymmetric A := by
  refine ⟨?_,fun _ h => outside_plain h.1 h.2⟩
  intro A B e h
  exact ⟨e.convey h.1,fun b => h.2 (eight_stable e.symm b)⟩

end Grow.Saddle.Gauge

end Hex.Honey
