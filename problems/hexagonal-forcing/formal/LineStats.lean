import JointMinimum
import SpecLine5
import SpecLine6
import SpecLine7
import SpecLine8
import SpecLine9
import SpecLine10
import SpecLine11
import SpecLine12

/-! Concrete bounds for the second extremal problem. Each example has
a complete, independently certified histogram. -/
namespace Hex.Honey.Grow
open Finset Frontier

def Example (L : List Pt) (k u v : ℕ) : Prop :=
  Optimal L.toFinset k ∧ (maxima L.toFinset).card=u ∧ frequency L.toFinset k=v

theorem example_of {L : List Pt} {k u v h : ℕ} {p : Poly}
    (a : Report L h p) (b : 3 ≤ k) (c : (35*k-14)/4=h) (z : Poly.first p=k)
    (t : Poly.total p=u) (g : Poly.atD p k=v) : Example L k u v :=
  ⟨a.best (((main_result.2.2 _ b).1).trans c).symm z,a.count.trans t,(a.bins k).trans g⟩

theorem example5 : Example line5 5 256 62 :=
  example_of line5_checked (by decide) rfl rfl rfl rfl

theorem example6 : Example line6 6 512 126 :=
  example_of line6_checked (by decide) rfl rfl rfl rfl

theorem example7 : Example line7 7 26880 504 :=
  example_of line7_checked (by decide) rfl rfl rfl rfl

theorem example8 : Example line8 8 53760 1072 :=
  example_of line8_checked (by decide) rfl rfl rfl rfl

theorem example9 : Example line9 9 107520 2208 :=
  example_of line9_checked (by decide) rfl rfl rfl rfl

theorem example10 : Example line10 10 215040 4480 :=
  example_of line10_checked (by decide) rfl rfl rfl rfl

theorem example11 : Example line11 11 11165696 17920 :=
  example_of line11_checked (by decide) rfl rfl rfl rfl

theorem example12 : Example line12 12 22331392 38112 :=
  example_of line12_checked (by decide) rfl rfl rfl rfl

theorem upper_of_example {L : List Pt} {k u v : ℕ}
    (p : 1 ≤ k) (h : Example L k u v) : J k ≤ u := (J_le p h.1).trans h.2.1.le

theorem J_witnesses :
    J 5 ≤ 256 ∧
    J 6 ≤ 512 ∧
    J 7 ≤ 26880 ∧
    J 8 ≤ 53760 ∧
    J 9 ≤ 107520 ∧
    J 10 ≤ 215040 ∧
    J 11 ≤ 11165696 ∧
    J 12 ≤ 22331392 :=
  ⟨upper_of_example (by decide) example5,
   upper_of_example (by decide) example6,
   upper_of_example (by decide) example7,
   upper_of_example (by decide) example8,
   upper_of_example (by decide) example9,
   upper_of_example (by decide) example10,
   upper_of_example (by decide) example11,
   upper_of_example (by decide) example12⟩

end Hex.Honey.Grow
