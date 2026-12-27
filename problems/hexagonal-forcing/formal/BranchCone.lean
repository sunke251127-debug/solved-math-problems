import DoubleBill
import RootCone

/-! Interpolation for a leaf with arbitrary mark parity. Equality at
the lower corner is necessary even when the second coefficient is zero. -/
namespace Hex.Honey.Branch

theorem Comparison.choose {x y u v : Vec} {a b : ℕ} {P Q : Prop}
    (l : Comparison x y P) (r : Comparison u v Q) (p : Q → P)
    (h : 0<a) (k : P → 0<b) :
    Comparison (mix a b x u) (mix a b y v) Q := by
  refine ⟨l.lower.mix_le r.lower a b,?_⟩
  by_cases z : b=0
  · refine iff_of_false ?_ (fun q => (k (p q)).ne' z)
    intro w
    subst b
    have m := congrArg Vec.off w
    have n := congrArg Vec.on w
    simp only [mix,zero_mul,add_zero] at m n
    have bad := k (l.equal.mp (ext (Nat.eq_of_mul_eq_mul_left h m)
      (Nat.eq_of_mul_eq_mul_left h n)))
    omega
  exact (l.combine r h (Nat.pos_of_ne_zero z)).equal.trans (and_iff_right_of_imp p)

end Hex.Honey.Branch

namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


noncomputable def branchWeight (d : D.Gate → Mark) (Z W K R : Finset D.Gate) :
    D.WeightFn :=
  fun s => ∏ u ∈ W, D.receive u (if u ∈ R then (d u).vec
    else Branch.face (decide (u ∈ Z)) (decide (u ∈ K))) s

theorem branch_step {Z : Finset D.Gate} (p : u ∈ W) (x : u ∉ K) (y : u ∉ R)
    (o : (d u).odd=decide (u ∈ Z)) (s) :
    D.branchWeight d Z W K (insert u R) s =
      (coeff (d u).height).off*D.branchWeight d Z W K R s+
      (coeff (d u).height).on*D.branchWeight d Z W (insert u K) R s := by
  let L (A B : Finset D.Gate) := D.branchWeight d Z (W.erase u) A B s
  have f (A B) : D.branchWeight d Z W A B s=D.receive u (if u ∈ B then (d u).vec
      else Branch.face (decide (u ∈ Z)) (decide (u ∈ A))) s*L A B :=
    (mul_prod_erase _ _ p).symm
  have g : L K (insert u R)=L K R := by
    refine prod_congr rfl fun v m => ?_
    simp only [mem_insert,(mem_erase.mp m).1,false_or]
  have e : L (insert u K) R=L K R := by
    refine prod_congr rfl fun v m => ?_
    simp only [mem_insert,(mem_erase.mp m).1,false_or]
  rw [f,f,f,g,e]
  simp only [mem_insert_self,if_true,y,if_false,x,decide_false,decide_true]
  rw [Mark.expand,o]
  unfold receive
  cases D.activeAt u s <;>
    simp only [Vec.get,Bool.false_eq_true,if_false,if_true,Branch.mix] <;> ring

theorem branch_cone {Z : Finset D.Gate} {b : Bool} {j m : ℕ} {P : Finset D.Gate → Prop}
    (a : ∀ K ⊆ W, Comparison (D.reply i t (D.faceWeight Z K W))
      (times m (output b K.card j)) (P K))
    (s : ∀ A B, A ⊆ B → P B → P A)
    (z : ∀ u ∈ W, (d u).odd=decide (u ∈ Z))
    (pos : ∀ K ⊆ W, P K → ∀ u ∈ W, 0<(d u).height)
    (q : K ∪ R ⊆ W) (e : Disjoint K R) :
    Comparison (D.reply i t (D.branchWeight d Z W K R))
      (times m (output b K.card (j+∑ u ∈ R, (d u).height))) (P (K ∪ R)) := by
  induction R using Finset.induction_on generalizing K with
  | empty =>
    rw [union_empty] at q ⊢
    rw [sum_empty,add_zero,show D.branchWeight d Z W K ∅=D.faceWeight Z K W by
        funext g
        refine prod_congr rfl fun u _ => ?_
        rw [if_neg (notMem_empty u)]]
    exact a K q
  | @insert u R n ih =>
    have x : u ∉ K := fun h => disjoint_left.mp e h (mem_insert_self ..)
    have f : K ∪ R ⊆ K ∪ insert u R := union_subset_union (Subset.refl _) (subset_insert ..)
    have v := q (mem_union_right K (mem_insert_self u R))
    have g : insert u K ∪ R=K ∪ insert u R := by ext;simp
    have e' := e.mono_right (subset_insert u R)
    have L := ih (K:=K) (f.trans q) e'
    have H := ih (K:=insert u K) (by rw [g];exact q) (disjoint_insert_left.mpr ⟨n,e'⟩)
    rw [g,card_insert_of_notMem x] at H
    have l := coeff_pos (d u).height
    rw [D.reply_add _ _ _ _ _ (D.branch_step v x n (z _ v)),
      sum_insert n,add_comm (d u).height,← add_assoc,output_expand,times_mix]
    exact L.choose H (s _ _ f) l.1 (fun h => l.2 (pos _ (f.trans q) h _ v))

end Hex.Honey.World
