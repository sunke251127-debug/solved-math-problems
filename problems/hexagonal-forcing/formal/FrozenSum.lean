import FrozenCut

/-! Partial sum over global assignments in which every shared
terminal of the root is inactive. Positivity of the multiplier in a
weighted comparison is no longer required. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


noncomputable def freeze (r : D.Area) (d : D.Gate → Mark) (W : Finset D.Gate) : D.WeightFn :=
  fun s => if ∀ u ∈ D.joint r, ¬D.lit u s then D.weights d W s else 0

noncomputable def frozenSum (r : D.Area) (S : Finset D.Area) (d : D.Gate → Mark) :=
  ∑ s ∈ D.forms S, D.freeze r d (D.surface r S) s

theorem frozen_start (r : D.Area) (d : D.Gate → Mark) :
    D.frozenSum r univ d ≤ (maxima D.A).card := by
  letI : Nonempty D.Area := ⟨r⟩
  rw [D.global_mass,show (D.forms univ).card=∑ _s ∈ D.forms univ, (1:ℕ) by simp]
  apply sum_le_sum
  intro s _
  simp only [freeze,surface,D.no_ends,empty_sdiff,weights,prod_empty]
  split <;> decide

theorem frozen_end (r : D.Area) (d : D.Gate → Mark) :
    D.frozenSum r {r} d=(D.cold r).card := by
  simp only [frozenSum,freeze,surface,D.last_ends,show D.joint r \ D.joint r=∅ by simp,weights,prod_empty,← sum_filter,
    sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  rfl

theorem frozen_here (p : r ∈ S) (d : D.Gate → Mark)
    (h : W ⊆ D.surface r S) : D.LocalAt (D.scope S) (D.freeze r d W) := by
  intro s g e
  have y : (∀ u ∈ D.joint r, ¬D.lit u s) ↔ (∀ u ∈ D.joint r, ¬D.lit u g) := by
    refine forall_congr' fun u => forall_congr' fun hu => ?_
    unfold lit
    rw [e _ (D.in_scope.mpr ⟨r,p,(D.near ..).mpr (D.at_joint.mp hu).1⟩)]
  simp only [freeze,y]
  rw [D.weights_here d (fun _ m => D.end_label (mem_sdiff.mp (h m)).1) s g e]

theorem freeze_other (v : t ∉ D.joint r) (d : D.Gate → Mark) (h : t ∉ W) (s) :
    D.freeze r d W (reverseAt t.val s)=D.freeze r d W s := by
  have y : (∀ u ∈ D.joint r, ¬D.lit u (reverseAt t.val s)) ↔
      (∀ u ∈ D.joint r, ¬D.lit u s) := by
    refine forall_congr' fun u => forall_congr' fun hu => ?_
    unfold lit
    rw [reverse_other (show u.val ≠ t.val from fun e => v ((show u=t from Subtype.ext e) ▸ hu))]
  simp only [freeze,y,D.weights_fixed d h]

theorem frozen_peel (p : r ∈ S.erase i) (m : i ∈ S) (l : D.ties S i={t})
    (b : Disjoint W (D.joint i)) (f : D.surface r S=W ∪ (D.joint i).erase t)
    (h : W ⊆ D.surface r (S.erase i)) (d : D.Gate → Mark) :
    D.frozenSum r S d=D.receiveSum (S.erase i) t (D.freeze r d W)
      (D.reply i t (D.weights d ((D.joint i).erase t))) := by
  have q : D.LocalAt (D.sites i) (D.weights d ((D.joint i).erase t)) :=
    D.weights_here d fun _ v => (D.near ..).mpr (D.at_joint.mp (mem_erase.mp v).2).1
  have y (s) (_ : s ∈ D.forms S) :
      D.freeze r d (D.surface r S) s=D.freeze r d W s * D.weights d ((D.joint i).erase t) s := by
    simp only [freeze,f,weights,prod_union (b.mono_right (erase_subset ..))]
    split <;> simp
  rw [frozenSum,sum_congr rfl y]
  refine (D.leaf_sum m l _ _ (D.frozen_here p d h) q).trans (sum_congr rfl fun _ _ => ?_)
  exact congrArg (_ * ·) (D.reply_get ..).symm

theorem frozen_absorb (p : t ∈ D.joint r) (W S d) (x : Vec) :
    D.receiveSum S t (D.freeze r d W) x=x.off * ∑ s ∈ D.forms S, D.freeze r d W s := by
  rw [receiveSum,mul_sum]
  apply sum_congr rfl
  intro s _
  unfold freeze
  split
  next h =>
    rw [receive,D.when_cold.mpr (h _ p),mul_comm]
    rfl
  simp

theorem frozen_insert (h : t ∉ W) (g : D.surface r S=insert t W)
    (d : D.Gate → Mark) (w : Mark) :
    D.frozenSum r S (Function.update d t w)=D.receiveSum S t (D.freeze r d W) w.vec := by
  rw [frozenSum,g]
  refine sum_congr rfl fun s _ => ?_
  unfold freeze
  split
  · rw [weights,prod_insert h,Function.update_self,mul_comm]
    refine congrArg (· * _) (prod_congr rfl fun u m => ?_)
    rw [Function.update_of_ne (show u ≠ t from fun v => h (v ▸ m))]
  simp

theorem weak_collect (a : D.Separated) (m : t ∈ D.freeEnds S)
    (w : D.WeightFn) (e : ∀ s, w (reverseAt t.val s)=w s) (l : Beats x y) :
    D.receiveSum S t w y ≤ D.receiveSum S t w x := by
  let A := (D.forms S).filter (fun g => D.activeAt t g=true)
  let B := (D.forms S).filter (fun g => D.activeAt t g=false)
  let f := reverseAt t.val
  have inv : Function.Involutive f := D.reverse_twice _
  have h : A.image f ⊆ B := by
    intro g hg
    obtain ⟨r,rh,rfl⟩ := mem_image.mp hg
    exact mem_filter.mpr (D.turn_off a (D.end_label m) (mem_filter.mp rh).1 (mem_filter.mp rh).2)
  have d : D.margin S t w true≤D.margin S t w false := by
    have p := sum_le_sum_of_subset (f:=w) h
    rw [sum_image inv.injective.injOn,sum_congr rfl (fun _ _ => e _)] at p
    exact p
  obtain ⟨c,q⟩ := Nat.exists_eq_add_of_le d
  have g (v : Vec) : D.receiveSum S t w v=c*v.off + D.margin S t w true*v.sum := by
    rw [D.receive_split,q,Vec.sum]
    ring
  rw [g,g]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ l.1) (Nat.mul_le_mul_left _ l.2)

end Hex.Honey.World
