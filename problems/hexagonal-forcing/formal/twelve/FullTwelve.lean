import ForkReport
import PathData12
import TwelveTotals

/-! Complete order-twelve classification. Counts are predicates on arbitrary finite subsets of the lattice, independent of any chosen matching. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


open Saddle World
namespace OrderTwelve

def number : Kind12 → ℕ
  | .star4 => 55
  | .path6 => 380491
  | .fork6 => 32110
  | .end8 => 265436
  | .middle8 => 114144

def directed : Kind12 → ℕ
  | .star4 => 110
  | .path6 => 760982
  | .fork6 => 64220
  | .end8 => 530872
  | .middle8 => 227957

theorem by_type (s : Kind12) :
    CountsClasses (Class12 s) (number s) ∧ DirectCount (Class12 s) (directed s) := by
  cases s
  · exact ⟨Star12.count,Star12.breakdown.2.2.2⟩
  · exact ⟨Offset12.count.1,Offset12.oriented.1⟩
  · exact ⟨Fork12.count,Fork12.oriented⟩
  · exact ⟨Offset12.count.2,Offset12.oriented.2⟩
  exact ⟨Middle12.count,Middle12.breakdown.2.2.2.2.2.2⟩

theorem type_iff (s : Kind12) (n : ℕ) :
    (CountsClasses (Class12 s) n ↔ n=number s) ∧
    (DirectCount (Class12 s) n ↔ n=directed s) := by
  obtain ⟨h,k⟩ := by_type s
  exact ⟨⟨fun v => v.unique h,fun e => e.symm ▸ h⟩,
    ⟨fun v => v.unique k,fun e => e.symm ▸ k⟩⟩

theorem other_three : CountsClasses Census12.Others 678037 :=
  Census12.others_count Fork12.count Offset12.count.1 Offset12.count.2

theorem count : CountsClasses (fun A => Optimal A 12) 792236 :=
  Census12.number other_three

theorem oriented : DirectCount (fun A => Optimal A 12) 1584141 :=
  Census12.direct other_three

theorem count_iff (n : ℕ) :
    CountsClasses (fun A => Optimal A 12) n ↔ n=792236 :=
  ⟨fun t => t.unique count,fun e => e.symm ▸ count⟩

theorem oriented_iff (n : ℕ) :
    DirectCount (fun A => Optimal A 12) n ↔ n=1584141 :=
  ⟨fun t => t.unique oriented,fun e => e.symm ▸ oriented⟩

theorem breakdown :
    CountsClasses (fun A => Optimal A 12 ∧ Asymmetric A) 791416 ∧
    CountsClasses (fun A => Optimal A 12 ∧ Twofold A) 489 ∧
    CountsClasses (fun A => Optimal A 12 ∧ AxisSign false A) 73 ∧
    CountsClasses (fun A => Optimal A 12 ∧ AxisSign true A) 258 ∧
    CountsClasses (fun A => Optimal A 12 ∧ ParityMotion true A A) 331 ∧
    CountsClasses (fun A => Optimal A 12 ∧ ¬Asymmetric A) 820 :=
  ⟨Census12.rigid other_three,exact_symmetries12⟩

end OrderTwelve

end Hex.Honey.Grow
