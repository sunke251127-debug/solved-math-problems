import JointLattice

/-! Executable table of the realizable pairs. The first projection records the junction data and the second the absolute symmetry class. -/
namespace Hex.Honey
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {r : ℕ} {b e : Bool}

abbrev Signature := JunctionData × Label

instance junctionDecision (k v n q : ℕ) : Decidable (JunctionRule k v n q) := by
  unfold JunctionRule
  infer_instance

instance rayDecision (k v n q : ℕ) (m s : Bool) : Decidable (Ray k v n q m s) := by
  unfold Ray
  infer_instance

instance signedDecision (k v n q r : ℕ) (b s : Bool) : Decidable (Signed k v n q r b s) := by
  unfold Signed
  infer_instance

instance ruleDecide (k v n q r : ℕ) (b s e : Bool) :
    Decidable (Rule k v n q r b s e) := by
  unfold Rule
  split
  · infer_instance
  unfold Marked IsHalfTurn.FaceOrder
  infer_instance

def pairsAt (k : ℕ) : Finset Signature :=
  ((modeList k).toFinset ×ˢ menu k).filter fun z =>
    Rule k z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

theorem pairs_iff (hk : 1≤k) :
    ((v,n,q),(r,b,s,e)) ∈ pairsAt k ↔ Joint k v n q r b s e := by
  rw [pairsAt,mem_filter,mem_product,List.mem_toFinset,mode_listed,menu_iff hk,
    grid_spectrum hk]
  change ((JunctionRule k v n q ∧ GridOrders k r b s e) ∧ Rule k v n q r b s e) ↔ _
  rw [← joint_iff hk]
  exact ⟨And.right,fun t => ⟨⟨(forget_grid hk).mp ⟨_,_,_,_,t⟩,
    (forget_profile hk).mp ⟨_,_,_,t⟩⟩,t⟩⟩

theorem shape_label (hk : 1≤k) (a : Optimal A k) :
    ∃! z : Signature, z ∈ pairsAt k ∧
      ShowsMode A z.1.1 z.1.2.1 z.1.2.2 ∧ GridType A z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  obtain ⟨M,u⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,u⟩
  obtain ⟨q,t⟩ := D.has_mode hk a
  obtain ⟨r,b,s,e,d⟩ := grid_complete A
  have p : ShowsMode A (D.forks 3).card D.losses.card q := ⟨D,rfl,t⟩
  refine ⟨((_,_,q),(r,b,s,e)),⟨(pairs_iff hk).mpr ⟨A,a,p,d⟩,p,d⟩,?_⟩
  rintro ⟨⟨i,j,l⟩,⟨x,y,z,f⟩⟩ ⟨_,m,w⟩
  obtain ⟨a₁,a₂,a₃⟩ := D.unique_mode hk a ((shape_mode D (A:=A) rfl).mp m) t
  obtain ⟨b₁,b₂,b₃,b₄⟩ := GridType.unique w d
  exact Prod.ext (Prod.ext a₁ (Prod.ext a₂ a₃)) (Prod.ext b₁ (Prod.ext b₂ (Prod.ext b₃ b₄)))

end Ternary

end Hex.Honey
