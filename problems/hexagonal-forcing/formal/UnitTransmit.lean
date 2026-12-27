import UnitNode
import BranchCone

/-! Full transmission through a region of gap one. Its factor of
two is independent of every branch length, including the zero heights. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


theorem incoming_odd (z : D.InOrder i t d) (h : u ∈ (D.joint i).erase t) :
    (d u).odd=decide (u ∈ (D.zeroPorts i).erase t) := by
  obtain ⟨x,b⟩ := mem_erase.mp h
  rw [Bool.eq_iff_iff,decide_eq_true_iff,mem_erase,zeroPorts,mem_filter,
      and_iff_right x,and_iff_right b]
  exact (z _ h).2.symm

theorem transmit_cost (a : D.UnitNode i) (z : D.InOrder i t d) :
    D.Sends i t d ⟨D.outgoing i t,D.targetIndex i d ((D.joint i).erase t)⟩ := by
  let Z := (D.zeroPorts i).erase t
  let W := (D.joint i).erase t
  have h (u) (m : u ∈ W) :
      (d u).length=2*(d u).height+if u ∈ Z then 1 else 0 := by
    rw [Mark.length,D.incoming_odd z m]
    by_cases e : u ∈ Z
    · exact congrArg (2*(d u).height+·) (by simp [show u ∈ (D.zeroPorts i).erase t from e,e])
    exact congrArg (2*(d u).height+·) (by simp [show u ∉ (D.zeroPorts i).erase t from e,e])
  have b : W.filter (· ∈ Z)=Z := filter_mem_eq_inter.trans
    (inter_eq_right.mpr (erase_subset_erase _ (D.zero_sub i)))
  have r := D.erased_zero i t
  have e := a.root.even
  have c : (∑ u ∈ W, if u ∈ Z then 1 else 0) = Z.card := by
    have v := (sum_filter (s:=W) (p:=fun u => u ∈ Z) (f:=fun _ => (1:ℕ))).symm
    rw [b,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at v
    refine Eq.trans ?_ v
    apply sum_congr rfl
    intro u _
    by_cases b : u ∈ Z <;> simp [b]
  unfold Sends
  rw [sum_congr rfl h,sum_add_distrib,c,← mul_sum,Mark.length]
  simp only [targetIndex,W,Z]
  omega

theorem transmit_unit (a : D.UnitNode i) (p : t ∈ D.joint i) (z : D.InOrder i t d)
    (m : D.valence i t=0 ∨ D.valence i t=1) :
    ∃ w, D.Sends i t d w ∧ (D.valence i t=1 ↔ w.odd=true) ∧
      Comparison (D.reply i t (D.weights d ((D.joint i).erase t))) (times 2 w.vec)
        (D.Fits i (D.joint i)) := by
  let Z := (D.zeroPorts i).erase t
  let W := (D.joint i).erase t
  have o (u) (h : u ∈ W) := D.incoming_odd z h
  have f : D.branchWeight d Z W ∅ W=D.weights d W := by
    funext s
    refine prod_congr rfl fun u h => ?_
    rw [if_pos h]
  have positive (K) (_ : K ⊆ W) (x : D.Fits i (insert t K))
      (u) (h : u ∈ W) : 0<(d u).height := by
    have y := (z _ h).1
    rw [Mark.length,o _ h,a.root.eight x.1] at y
    simp at y
    omega
  have low (A B) (v : A ⊆ B) (h : D.Fits i (insert t B)) :
      D.Fits i (insert t A) :=
    ⟨h.1,h.2.1,D.mono_unique h.2.2 (insert_subset_insert _ v)⟩
  have g := D.branch_cone (d:=d) (P:=fun K => D.Fits i (insert t K))
    (fun _ h => D.unit_corner a p h) low o positive
    (K:=∅) (R:=W) (by simp [W]) (by simp)
  simp only [empty_union,show insert t W=D.joint i from insert_erase p,
      card_empty,output_zero,← show Z=(D.zeroPorts i).erase t from rfl,
      ← show W=(D.joint i).erase t from rfl,f] at g
  refine ⟨_,D.transmit_cost a z,?_,g⟩
  simp [outgoing,zeroPorts,p]
  omega

end Hex.Honey.World
