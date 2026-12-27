import Endpoint
import BranchWeights

/-! From one integer corner for each subset to every positive
collection of subtree sizes. Equality must persist at both corners. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i : D.Area} {t u v w : D.Gate}
variable {s : D.Block → Bool} {K R : Finset D.Gate}
variable {d : D.Gate → ℕ}

theorem through_sub (z : D.StraightThrough i t K) (g : R ⊆ K) : D.StraightThrough i t R :=
  ⟨z.1,(card_le_card g).trans z.2.1,fun _ m => z.2.2 _ (g m)⟩

theorem local_cone (a : D.SmallRows i ∨ D.LargeRows i) (p : t ∈ D.joint i)
    (q : K ∪ R ⊆ D.joint i) (n : t ∉ K ∪ R) (u : Disjoint K R)
    (h : ∀ v ∈ R, 0 < d v) :
    Comparison (D.reply i t (D.mixed d K R)) (Y K.card (∑ v ∈ R, d v))
      (D.StraightThrough i t (K ∪ R)) := by
  induction R using Finset.induction_on generalizing K with
  | empty =>
    rw [union_empty] at q n
    rw [sum_empty,union_empty,show D.mixed d K ∅=D.lowWeight K from by
      funext s; simp [mixed,feed]]
    exact a.elim (fun v => v.test p q n) (fun v => D.large_test v p q)
  | @insert v R m ih =>
    have x : v ∉ K := fun b => disjoint_left.mp u b (mem_insert_self ..)
    have y : Disjoint K R := u.mono_right (subset_insert ..)
    have o : K ∪ R ⊆ K ∪ insert v R := union_subset_union (Subset.refl _) (subset_insert ..)
    have j : insert v K ∪ R=K ∪ insert v R := by ext; simp
    have f : ∀ w ∈ R, 0<d w := fun _ b => h _ (mem_insert_of_mem b)
    have l := ih (K:=K) (o.trans q) (fun z => n (o z)) y f
    have r := ih (K:=insert v K) (by rw [j];exact q) (by rw [j];exact n)
      (disjoint_insert_left.mpr ⟨m,y⟩) f
    rw [card_insert_of_notMem x,j] at r
    obtain ⟨p₁,p₂⟩ := coeff_pos (d v)
    have z := l.combine r p₁ (p₂ (h _ (mem_insert_self ..)))
    rw [D.reply_step m x,sum_insert m,add_comm (d v),Y_expand]
    exact ⟨z.lower,z.equal.trans ⟨And.right,fun w => ⟨D.through_sub w o,w⟩⟩⟩

theorem local_compare (a : D.SmallRows i ∨ D.LargeRows i) (p : t ∈ D.joint i)
    (q : R ⊆ D.joint i) (n : t ∉ R) (h : ∀ v ∈ R, 0<d v) :
    Comparison (D.reply i t (D.feed d R)) (Y 0 (∑ v ∈ R, d v))
      (D.StraightThrough i t R) := by
  have l := D.local_cone (K:=∅) (R:=R) a p (by simpa using q) (by simpa using n) (by simp) h
  rwa [card_empty,empty_union,show D.mixed d ∅ R=D.feed d R from by
    funext s; simp [mixed,lowWeight]] at l

theorem cone (a : D.Regular) (g : i ∉ D.hubs) (p : t ∈ D.joint i)
    (q : K ∪ R ⊆ D.joint i) (n : t ∉ K ∪ R) (u : Disjoint K R)
    (h : ∀ v ∈ R, 0 < d v) :
    Comparison (D.reply i t (D.mixed d K R)) (Y K.card (∑ v ∈ R, d v))
      (D.StraightThrough i t (K ∪ R)) :=
  D.local_cone (a.big _ g) p q n u h

theorem branch_compare (a : D.Regular) (g : i ∉ D.hubs) (p : t ∈ D.joint i)
    (q : R ⊆ D.joint i) (n : t ∉ R) (h : ∀ v ∈ R, 0<d v) :
    Comparison (D.reply i t (D.feed d R)) (Y 0 (∑ v ∈ R, d v))
      (D.StraightThrough i t R) :=
  D.local_compare (a.big _ g) p q n h

end Hex.Honey.World
