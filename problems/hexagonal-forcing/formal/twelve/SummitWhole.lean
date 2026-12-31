import SummitUnion

/-! Orbit arithmetic for the complementary classes of optimal decads. The statements use the genuine total N, with no input from the numerical archives. -/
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

variable {P Q : Finset Pt → Prop}

theorem subcount (h : CountsClasses P n) (s : Stable Q) (v : ∀ A, Q A → P A) :
    ∃ j, CountsClasses Q j := by
  obtain ⟨f,z,c⟩ := h
  let I := {i : Fin n // Q (f i)}
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I,fun i => f (e.symm i).val,?_⟩
  apply separated_complete s (fun i => (e.symm i).property)
  · intro i j a
    apply e.symm.injective
    apply Subtype.ext
    exact ((c _).mp (z (e.symm j).val)).unique a (Congruent.refl _)
  intro A h
  obtain ⟨i,b⟩ := ((c A).mp (v _ h)).exists
  refine ⟨e ⟨i,s b.symm h⟩,?_⟩
  rw [Equiv.symm_apply_apply]
  exact b

theorem other_disjoint (A : Finset Pt) (h : EightTrees A) (g : OtherTrees A) : False :=
  g.2 h

theorem uni_ten (A : Finset Pt) : EightTrees A ∨ OtherTrees A ↔ Optimal A 10 :=
  ⟨fun z => z.elim eight_opt (fun x => x.1),fun x =>
    or_iff_not_imp_left.mpr fun y => ⟨x,y⟩⟩

theorem rest_counts (a : CountsClasses EightTrees 252025) :
    252025 ≤ Grow.N 10 ∧ CountsClasses OtherTrees (Grow.N 10-252025) := by
  have u : CountsClasses (fun A => Optimal A 10) (Grow.N 10) := N_complete 10
  obtain ⟨j,b⟩ := subcount u plain_remainder.1 (fun _ x => x.1)
  have c := u.unique ((unite a b other_disjoint).rewrite uni_ten)
  have e : Grow.N 10-252025=j := by omega
  rw [e]
  exact ⟨by omega,b⟩

theorem all_counts (a : CountsClasses EightTrees 252025)
    (b : CountsClasses (fun A => EightTrees A ∧ Asymmetric A) 250513)
    (d : DirectCount EightTrees 503526) :
    CountsClasses (fun A => Optimal A 10 ∧ Asymmetric A) (Grow.N 10-1512) ∧
    DirectCount (fun A => Optimal A 10) (2*Grow.N 10-524) := by
  obtain ⟨h,r⟩ := rest_counts a
  constructor
  · have y := unite b r (fun _ g v => v.2 g.1)
    rw [show 250513+(Grow.N 10-252025)=Grow.N 10-1512 by omega] at y
    apply y.rewrite
    intro A
    rw [← uni_ten,or_and_right]
    exact or_congr Iff.rfl (and_iff_left_of_imp (plain_remainder.2 A)).symm
  have m := direct_union d
    (r.doubled plain_remainder.1 (fun _ v => (plain_remainder.2 _ v).no_flip))
    eight_stable plain_remainder.1 other_disjoint
  have t : (fun A => EightTrees A ∨ OtherTrees A)=(fun A => Optimal A 10) :=
    funext fun A => propext (uni_ten A)
  rw [t,show 503526+2*(Grow.N 10-252025)=2*Grow.N 10-524 by omega] at m
  exact m

end Grow.Saddle.Gauge

end Hex.Honey
