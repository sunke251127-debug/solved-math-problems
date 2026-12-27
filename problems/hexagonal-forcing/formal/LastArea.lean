import JointTree
import TreeAmount

/-! The last area is an original leaf. The global comparison is
therefore an ordinary dot product, with no assumption about strictness
of an exterior message. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}

theorem final_sum (p : i ∉ D.hubs) (l : D.joint i={t}) (d : D.Gate → ℕ) :
    D.amount {i} d=((D.rows i).card-(D.hot i t).card)*(X (d t)).off+
      (D.hot i t).card*(X (d t)).on ∧ D.treeIndex {i} d=d t := by
  have e : D.feed d {t}=D.receive t (X (d t)) := by
    funext s
    rw [feed,prod_singleton]
    rfl
  have z : ({i} : Finset D.Area) ∩ D.hubs=∅ := by simp [p]
  rw [amount,treeIndex,D.last_ends,l,e,z]
  exact ⟨D.one_input ..,by simp⟩

theorem last_area (a : D.Regular) (p : i ∉ D.hubs) (l : D.joint i={t}) (d : D.Gate → ℕ) :
    Charge.total (D.treeIndex {i} d) ≤ D.amount {i} d ∧
      (D.amount {i} d=Charge.total (D.treeIndex {i} d) ↔ D.MinimalOn {i}) := by
  have b : t ∈ D.joint i := by simp [l]
  have h : D.MinimalOn {i} ↔ (D.rows i).card=64 := by
    refine ⟨fun x => (x i (mem_singleton_self _) p).1,?_⟩
    intro x j m _
    obtain rfl := mem_singleton.mp m
    exact ⟨x,fun y v z w _ => by simp [l] at v w;exact v.trans w.symm⟩
  obtain ⟨r,g⟩ := D.final_sum p l d
  rw [g,h,r,← Branch.total,Y,Z,Vec.sum,Branch.M]
  dsimp only
  rcases a.big _ p with k|⟨_,e,u,v⟩
  · rw [k.1,k.2.1 t b]
    omega
  have q := v t b
  have y : 64 < (D.rows i).card-(D.hot i t).card := by omega
  have z := Nat.mul_lt_mul_of_pos_right y (show 0 < (X (d t)).off from X_pos _ false)
  have s : (X (d t)).on ≤ (X (d t)).off := by
    generalize d t=n
    cases n
    · exact le_rfl
    · rw [X,step_eq]
      dsimp only
      omega
  exact ⟨by omega,iff_of_false (by omega) (by omega)⟩

end Hex.Honey.World
