import ExactPlans
import Bank8
import JointNumber
import Complete5
import Complete7

/-! The joint catalogue at eight and exact counts across the small orders.
The two unrelated indices below are proved to classify the same graphs. -/
namespace Hex.Honey.Grow
open Finset Charge Frontier Plan8

theorem complete_joint8 : JointCatalogue (stock bank8) 8 80 :=
  joint_stock bank8_ok.size (plan_bijection bank8_ok).1

theorem designs8 :
    (∀ p : Choice, allowed p=true ↔ separated p) ∧
    (∀ p : Design, JointOptimal (draw p) 8) ∧
    ∀ A, JointOptimal A 8 ↔ ∃! p : Choice, separated p ∧ Congruent (diagram p) A :=
  all_plans bank8_ok

theorem same_joint8 : SameClass 8 80 53760 := by
  have h (i) := valid_joint8 bank8_ok i
  rw [← bank8_ok.size]
  exact ⟨exemplar8,fun i => ⟨(h i).1.1,(h i).1.2.trans J_extra_values.1⟩,
    bank8_ok.sep,fun i j t => ((h i).2 t).trans ((h j).2 t).symm⟩

theorem frequencies8 {A : Finset Pt} (a : JointOptimal A 8) :
    ∀ j, frequency A j=Poly.atD joint_poly8 j := all_bins8 bank8_ok a

theorem jointN_initial :
    jointN 1=1 ∧ jointN 2=1 ∧ jointN 3=1 ∧ jointN 4=3 ∧
    jointN 5=4 ∧ jointN 7=17 ∧ jointN 8=80 :=
  ⟨all_joint.1.number,all_joint.2.1.number,all_joint.2.2.1.number,all_joint.2.2.2.number,
    complete5.2.2.number,complete7.2.2.number,complete_joint8.number⟩

theorem jointN_lower_both {n : ℕ} (p : 0<n) :
    familyCount 0 n ≤ jointN (4*n+3) ∧ 4*6^n ≤ jointN (4*n+4) :=
  ⟨(same_joint p).joint,(same_extra p).joint⟩

end Hex.Honey.Grow
