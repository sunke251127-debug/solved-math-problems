import JointTree
import PortMass

/-! Positive messages for the two possible orientations of a cut edge.
The length counts all regions already removed on that side. -/
namespace Hex.Honey.Branch

structure Mark where
  odd : Bool
  height : ℕ

def Mark.length (w : Mark) := 2*w.height+w.odd.toNat
def Mark.vec (w : Mark) := if w.odd then Y 0 w.height else X w.height

theorem Mark.positive (w : Mark) (b) : 0 < w.vec.get b := by
  rw [Mark.vec]
  split
  · have h : 0 < (X w.height).off := X_pos _ false
    cases b <;> simp only [Vec.get,Y,Z,M] <;> simp <;> omega
  exact X_pos _ b

end Hex.Honey.Branch

namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {r : D.Area} {d₀ : D.Gate → Branch.Mark} {w : Branch.Mark}

def AlignedEnds (S : Finset D.Area) (d : D.Gate → Mark) :=
  ∀ i ∈ S, ∀ t ∈ D.joint i, t ∈ D.freeEnds S →
    0 < (d t).length ∧ (D.valence i t=0 ↔ (d t).odd=true)

noncomputable def treeLength (S : Finset D.Area) (d : D.Gate → Mark) :=
  S.card + ∑ t ∈ D.freeEnds S, (d t).length

noncomputable def weights (d : D.Gate → Mark) (W : Finset D.Gate) : D.WeightFn :=
  fun s => ∏ t ∈ W, D.receive t (d t).vec s

noncomputable def value (S : Finset D.Area) (d : D.Gate → Mark) :=
  ∑ s ∈ D.forms S, D.weights d (D.freeEnds S) s

theorem weights_here {A : Finset D.Block} (d : D.Gate → Mark) (w : ∀ t ∈ W, t.val ∈ A) :
    D.LocalAt A (D.weights d W) := by
  intro s g a
  exact prod_congr rfl fun t m => congrArg (d t).vec.get (D.same_active.mpr (a _ (w _ m)))

theorem weights_pos (d : D.Gate → Mark) (W : Finset D.Gate) (s) :
    0 < D.weights d W s := prod_pos fun _ _ => Mark.positive _ _

theorem weights_fixed (d : D.Gate → Mark) (n : t ∉ W) (s) :
    D.weights d W (reverseAt t.val s)=D.weights d W s := by
  refine prod_congr rfl fun u m => congrArg (d u).vec.get (D.same_active.mpr ?_)
  exact reverse_other (fun h => n ((show u=t from Subtype.ext h) ▸ m)) _

theorem small_weights (d : D.Gate → Mark) (h : ∀ u ∈ W, (d u).odd=false) :
    D.weights d W=D.feed (fun u => (d u).height) W := by
  funext s
  refine prod_congr rfl fun u m => ?_
  rw [receive,Mark.vec,h _ m]
  rfl

theorem peel_value (m : i ∈ S) (l : D.ties S i={t})
    (b : Disjoint W (D.joint i)) (f : D.freeEnds S=W ∪ (D.joint i).erase t)
    (g : D.freeEnds (S.erase i)=insert t W) (d : D.Gate → Mark) :
    D.value S d=D.receiveSum (S.erase i) t (D.weights d W)
      (D.reply i t (D.weights d ((D.joint i).erase t))) := by
  have r : D.LocalAt (D.scope (S.erase i)) (D.weights d W) :=
    D.weights_here d fun _ v => D.end_label (g.symm ▸ mem_insert_of_mem v)
  have q : D.LocalAt (D.sites i) (D.weights d ((D.joint i).erase t)) :=
    D.weights_here d fun _ v => (D.near ..).mpr (D.at_joint.mp (mem_erase.mp v).2).1
  rw [value,f]
  simp only [weights,prod_union (b.mono_right (erase_subset t (D.joint i)))]
  refine (D.leaf_sum m l _ _ r q).trans (sum_congr rfl fun _ _ => ?_)
  exact congrArg (_ * ·) (D.reply_get ..).symm

theorem new_value (n : t ∉ W) (g : D.freeEnds S=insert t W) (d : D.Gate → Mark) (w : Mark) :
    D.value S (Function.update d t w)=D.receiveSum S t (D.weights d W) w.vec := by
  rw [value,g]
  refine sum_congr rfl fun s _ => ?_
  rw [weights,prod_insert n,Function.update_self,mul_comm]
  refine congrArg (· * _) (prod_congr rfl fun u m => ?_)
  rw [Function.update_of_ne (show u ≠ t from fun h => n (h ▸ m))]

end Hex.Honey.World
