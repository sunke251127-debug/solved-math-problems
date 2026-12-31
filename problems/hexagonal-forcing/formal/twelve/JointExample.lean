import JointFirst

/-! Each realized label has a representative of its minimum possible size. The cost is intrinsic to the hexagonal shape. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {x : Signature}

def carries (A : Finset Pt) (x : Signature) :=
  ShowsMode A x.1.1 x.1.2.1 x.1.2.2 ∧ GridType A x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def exhibits (A : Finset Pt) (x : Signature) :=
  1≤forcing A ∧ Optimal A (forcing A) ∧ carries A x

theorem realizes_iff (hk : 1≤k) : x∈pairsAt k ↔ ∃ A, Optimal A k ∧ carries A x := by
  obtain ⟨⟨l,j,p⟩,⟨r,b,u,f⟩⟩ := x
  exact pairs_iff hk

theorem one_label (a : exhibits A x) {y : Signature} (b : exhibits A y) : x=y := by
  apply (shape_label a.1 a.2.1).unique
  · exact ⟨(realizes_iff a.1).mpr ⟨A,a.2⟩,a.2.2⟩
  exact ⟨(realizes_iff b.1).mpr ⟨A,b.2⟩,b.2.2⟩

theorem size_strict : StrictMono sizeFormula := by
  intro i j h
  unfold sizeFormula
  split_ifs <;> omega

theorem earliest (m : x∈catalogue) :
    ∃ A, exhibits A x ∧ forcing A=debut x := by
  obtain ⟨h,_,u⟩ := debut_valid x m
  obtain ⟨A,a,t⟩ := (realizes_iff h).mp u
  refine ⟨A,⟨a.2.2.1.symm ▸ h,?_,t⟩,a.2.2.1⟩
  exact a.2.2.1.symm ▸ a

theorem min_example (t : exhibits A x) :
    sizeFormula (debut x) ≤ A.card ∧ (A.card = sizeFormula (debut x) ↔ forcing A=debut x) := by
  have h := debut_min t.1 ((realizes_iff t.1).mpr ⟨A,t.2⟩)
  rw [t.2.1.2.2.2,formula]
  exact ⟨size_strict.monotone h,size_strict.injective.eq_iff⟩

end Ternary

end Hex.Honey
