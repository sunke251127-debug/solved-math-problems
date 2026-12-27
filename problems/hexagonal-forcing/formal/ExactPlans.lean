import Witness8
import Locate8
import Sandwich

/-! Exact bijection by squeezing. The proof also shows that avoiding
the explicit collisions is sufficient for two wings to coexist. -/
namespace Hex.Honey.Grow
open Finset Plan8 Frontier

theorem plan_bijection (v : Witnesses bank8 8 80) :
    Represents (fun A => JointOptimal A 8) exemplar8 ∧
    Represents (fun A => JointOptimal A 8) draw ∧
    ∃ e : Fin bank8.length ≃ Design, ∀ i, Congruent (exemplar8 i) (draw (e i)) := by
  refine sandwich convey_joint (fun i => (valid_joint8 v i).1) v.sep ?_ ?_
  · intro A a
    obtain ⟨p,_,t⟩ := cover_joint8 a
    exact ⟨p,t⟩
  rw [Fintype.card_fin,v.size,plan_count]

theorem all_plans (v : Witnesses bank8 8 80) :
    (∀ p : Choice, allowed p=true ↔ separated p) ∧
    (∀ p : Design, JointOptimal (draw p) 8) ∧
    ∀ A, JointOptimal A 8 ↔ ∃! p : Choice, separated p ∧ Congruent (diagram p) A := by
  obtain ⟨b,e⟩ := (plan_bijection v).2.1
  have h (p : Design) : separated p.val := by
    obtain ⟨q,c,t⟩ := cover_joint8 (b p)
    have eq : q=p := ((e _).mp (b p)).unique t (Congruent.refl _)
    exact eq ▸ c
  refine ⟨fun p => ⟨fun g => h ⟨p,g⟩,restrict p⟩,b,fun A => ⟨?_,?_⟩⟩
  · intro a
    obtain ⟨p,c,u⟩ := (e _).mp a
    refine ⟨p.val,⟨h p,c⟩,fun q m => ?_⟩
    exact congrArg Subtype.val (u ⟨q,restrict q m.1⟩ m.2)
  rintro ⟨p,⟨m,t⟩,_⟩
  exact convey_joint t (b ⟨p,restrict p m⟩)

theorem all_bins8 (v : Witnesses bank8 8 80) {A : Finset Pt}
    (a : JointOptimal A 8) : ∀ j, frequency A j=Poly.atD joint_poly8 j := by
  obtain ⟨i,c,_⟩ := ((plan_bijection v).1.2 A).mp a
  exact fun j => (c.frequencies j).trans ((valid_joint8 v i).2 j)

end Hex.Honey.Grow
