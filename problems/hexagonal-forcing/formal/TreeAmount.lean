import HubResponse
import BoundaryPorts

/-! The partition function on the remaining tree. Its two boundary
coefficients are both positive, a property needed for equality. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}

noncomputable def amount (S : Finset D.Area) (d : D.Gate → ℕ) :=
  ∑ s ∈ D.forms S, D.feed d (D.freeEnds S) s

noncomputable def treeIndex (S : Finset D.Area) (d : D.Gate → ℕ) :=
  (S ∩ D.hubs).card+∑ v ∈ D.freeEnds S, d v

noncomputable def collect (S : Finset D.Area) (t : D.Gate) (W : Finset D.Gate)
    (d : D.Gate → ℕ) (x : Vec) :=
  ∑ s ∈ D.forms S, D.feed d W s*D.receive t x s

theorem both_bits (m : t.val ∈ D.scope S) (b : Bool) :
    ∃ s ∈ D.forms S, D.activeAt t s=b := by
  let c := if b then D.hue t.val else !D.hue t.val
  have a : (fun _ => c) ∈ D.forms univ := by
    letI : Nonempty D.Area := ⟨(D.in_scope.mp m).choose⟩
    exact D.global_form.mpr fun _ _ _ => id
  refine ⟨_,D.trim_form a (subset_univ S),?_⟩
  rw [← D.same_active.mpr (D.trim_agree _ _ _ m)]
  cases b <;> simp [lit,c]

theorem collect_compare (m : u.val ∈ D.scope S) (W : Finset D.Gate)
    (d : D.Gate → ℕ) (l : ∀ b, y.get b ≤ x.get b) :
    D.collect S u W d y ≤ D.collect S u W d x ∧
    (D.collect S u W d x=D.collect S u W d y ↔ x=y) := by
  have p (s) (_ : s ∈ D.forms S) :
      D.feed d W s*D.receive u y s ≤ D.feed d W s*D.receive u x s :=
    Nat.mul_le_mul_left _ (l _)
  refine ⟨sum_le_sum p,⟨fun e => ?_,fun e => by rw [e]⟩⟩
  have eq (b : Bool) : x.get b=y.get b := by
    by_contra h
    obtain ⟨s,g,c⟩ := D.both_bits m b
    have a : D.receive u y s < D.receive u x s := by
      rw [receive,receive,c]
      exact lt_of_le_of_ne (l _) (Ne.symm h)
    exact (sum_lt_sum p ⟨s,g,Nat.mul_lt_mul_of_pos_left a (D.feed_positive d W s)⟩).ne e.symm
  exact Branch.ext (eq false) (eq true)

theorem peel_amount (p : D.Peel S i j t u) (w : D.HubRows j)
    (f : D.freeEnds S=W ∪ (D.joint i).erase t)
    (g : D.freeEnds (D.restTree S i j)=insert u W)
    (b : Disjoint W (D.joint i)) (d : D.Gate → ℕ) :
    D.amount S d=D.collect (D.restTree S i j) u W d
      (Branch.H (D.reply i t (D.feed d ((D.joint i).erase t)))) := by
  let Q := D.feed d ((D.joint i).erase t)
  have v (z) (m : z ∈ W) : z.val ∈ D.scope (D.restTree S i j) :=
    D.end_label (g.symm ▸ mem_insert_of_mem m)
  have r : D.LocalAt (D.scope (S.erase i)) (D.feed d W) := by
    apply D.feed_here
    intro z m
    obtain ⟨x,h,y⟩ := D.in_scope.mp (v z m)
    exact D.in_scope.mpr ⟨x,(mem_erase.mp h).2,y⟩
  have q : D.LocalAt (D.sites i) Q := D.feed_here d fun z m =>
    (D.near ..).mpr (D.at_joint.mp (mem_erase.mp m).2).1
  have y := D.leaf_sum p.left p.first _ _ r q
  have z := D.leaf_sum p.middle p.second _ _ (D.feed_here d v)
    (D.receive_here p.at_j (D.reply i t Q))
  have a (s) : D.receive t (D.reply i t Q) s=D.yieldAt i t Q (D.activeAt t s) :=
    D.reply_get ..
  have h (s) : D.receive u (Branch.H (D.reply i t Q)) s=
      D.yieldAt j u (D.receive t (D.reply i t Q)) (D.activeAt u s) := by
    rw [← D.hub_reply w p.at_j p.at_u p.colours]
    exact D.reply_get ..
  unfold amount collect
  rw [f]
  simp only [D.feed_sep (b.mono_right (erase_subset ..))]
  rw [y]
  simp only [← a]
  rw [z]
  simp only [← h,Q,restTree]

end Hex.Honey.World
