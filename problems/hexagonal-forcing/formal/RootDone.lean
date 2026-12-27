import RootCone
import MarkReduce

/-! Reconcile the height index with the original region count and
recover the exact number of maximum independent sets in the equality
case. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {r : D.Area} {d₀ : D.Gate → Branch.Mark} {w : Branch.Mark}
variable {R : Finset D.Gate} {n : ℕ}

theorem root_length (a : D.CornerLaw i) (z : D.AlignedEnds {i} d₀) :
    D.treeLength {i} d₀=2*D.targetIndex i d₀ (D.joint i)+1 := by
  have g (t) (p : t ∈ D.zeroPorts i) :
      (d₀ t).length=2*(d₀ t).height+1 := by
    simp [Mark.length,D.odd_iff z ((D.zero_sub i) p),p]
  have f (t) (p : t ∈ D.joint i \ D.zeroPorts i) :
      (d₀ t).length=2*(d₀ t).height := by
    obtain ⟨m,n⟩ := mem_sdiff.mp p
    simp [Mark.length,D.odd_iff z m,n]
  rw [treeLength,card_singleton,D.last_ends,← sum_sdiff (D.zero_sub i),
      sum_congr rfl f,sum_congr rfl g,sum_add_distrib,← mul_sum,← mul_sum,sum_const,
      nsmul_eq_mul,Nat.cast_id,mul_one,targetIndex,← sum_sdiff (D.zero_sub i)]
  have := a.even
  omega

theorem root_sum (i : D.Area) (d : D.Gate → Mark) :
    D.rootBill i d ∅ (D.joint i)=D.value {i} d := by
  rw [rootBill,value,D.last_ends]
  refine sum_congr rfl fun s _ => prod_congr rfl fun u h => ?_
  rw [entry,if_pos h]

theorem root_bound (a : D.CornerLaw i) (z : D.AlignedEnds {i} d₀)
    (g : D.treeLength {i} d₀=2*n+1) :
    2*Charge.total n ≤ D.value {i} d₀ ∧
    (D.value {i} d₀=2*Charge.total n ↔ D.Fits i (D.joint i)) := by
  have h := D.root_cone (K:=∅) (R:=D.joint i) a z (by simp) (by simp)
  have e : D.targetIndex i d₀ (D.joint i)=n := by
    rw [D.root_length a z] at g
    omega
  rwa [D.root_sum,e,card_empty,Branch.total,empty_union] at h

def SingleMinimum (r : D.Area) :=
  D.Fits r (D.joint r) ∧ D.Away r univ

theorem one_mass (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1) :
    2*Charge.total n ≤ (maxima D.A).card ∧
    ((maxima D.A).card=2*Charge.total n ↔ D.SingleMinimum r) := by
  letI : Nonempty D.Area := ⟨r⟩
  obtain ⟨m,y,w,_⟩ := D.one_root p a g
  let d := fun _ : D.Gate => Mark.mk false 0
  have z : D.AlignedEnds univ d := by rw [AlignedEnds,D.no_ends];simp
  have l : D.treeLength univ d=2*n+1 := by rw [treeLength,D.no_ends,sum_empty,card_univ,y,add_zero]
  have v : D.value univ d=(maxima D.A).card := by
    rw [D.global_mass,value,D.no_ends]
    simp [weights]
  obtain ⟨b,q,e,u,h⟩ := D.reduce_tree m w (mem_univ r) z
  obtain ⟨x,j⟩ := D.root_bound (D.root_choice p a g) q (e.trans l)
  rw [v] at u h
  rw [SingleMinimum,← j,← h]
  omega

end Hex.Honey.World
