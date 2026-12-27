import LargeEndpoint

/-! Sharp lower comparison at a regular six-end patch with 64 rows.
The overlap between two equal-hue active columns has size two. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i : D.Area} {t u v w : D.Gate}
variable {s : D.Block → Bool} {K R : Finset D.Gate}
namespace SmallRows
variable {D} (a : D.SmallRows i)
include a

theorem hot_bound (p : t ∈ D.joint i) (K : Finset D.Gate) :
    D.income (D.hot i t) K ≤ 8*14^K.card := by
  simpa only [a.2.1 t p] using D.income_max (D.hot i t) K

theorem agree_bound (p : t ∈ D.joint i) (q : u ∈ D.joint i) (n : t ≠ u)
    (m : D.hue t.val=D.hue u.val) (K : Finset D.Gate) (b : u ∉ K) :
    D.income (D.hot i t) (insert u K) ≤ 90*14^K.card := by
  have r := D.rebate_one (i:=i) (show D.hot i t ⊆ D.rows i from filter_subset ..) u
  rw [a.2.1 _ p,a.2.2.1 t p u q n,if_pos m] at r
  have e : D.income (D.hot i t) {u}=90 := by omega
  rw [← e,income,income,sum_mul]
  apply sum_le_sum
  intro s _
  rw [D.low_step b,show ({u} : Finset D.Gate)=insert u ∅ from rfl,D.low_step (notMem_empty u)]
  simp only [show D.lowWeight ∅ s=1 by simp [lowWeight],mul_one]
  exact Nat.mul_le_mul_left _ (D.low_max K s)

theorem zero (p : t ∈ D.joint i) : D.TestsAt i t ∅ := by
  obtain ⟨x,y⟩ := D.reply_ends i t ∅
  rw [D.cash,a.1] at x
  rw [D.cash,a.2.1 t p] at y
  have l : D.reply i t (D.lowWeight ∅)=Y (∅ : Finset D.Gate).card 0 := by
    apply Branch.ext
    · change _=56
      unfold Vec.sum at x
      omega
    exact y
  exact ⟨by rw [l];exact ⟨le_rfl,le_rfl⟩,iff_of_true l ⟨a,by simp,by simp⟩⟩

theorem single (p : t ∈ D.joint i) (q : u ∈ D.joint i) (n : t ≠ u) :
    D.TestsAt i t {u} := by
  obtain ⟨x,y⟩ := D.reply_ends i t {u}
  have g := D.cash_one i u
  rw [a.1,a.2.1 _ q] at g
  have h := D.rebate_one (i:=i) (show D.hot i t ⊆ D.rows i from filter_subset ..) u
  rw [a.2.1 _ p,a.2.2.1 t p u q n] at h
  have w : D.StraightThrough i t {u} ↔ D.hue t.val ≠ D.hue u.val := by
    simp [StraightThrough,a]
  rw [TestsAt,w,card_singleton]
  have v : (Y 1 0).off=696 ∧ (Y 1 0).sum=808 := by decide
  refine ⟨⟨?_,by omega⟩,?_⟩
  · unfold Vec.sum at x
    omega
  rw [← Branch.exact_eq,Exact]
  have : (D.reply i t (D.lowWeight {u})).off +
      (D.reply i t (D.lowWeight {u})).on=(D.reply i t (D.lowWeight {u})).sum := rfl
  by_cases b : D.hue t.val=D.hue u.val
  · rw [if_pos b] at h
    exact iff_of_false (fun y => by omega) (fun y => y b)
  rw [if_neg b] at h
  exact iff_of_true (by omega) b

theorem two (p : t ∈ D.joint i) (q : u ∈ D.joint i) (r : v ∈ D.joint i)
    (n : t ≠ u) (d : u ≠ v)
    (y : D.hue u.val=D.hue v.val ∨ D.hue t.val=D.hue u.val) : D.TestsAt i t {u,v} := by
  obtain ⟨x,z⟩ := D.reply_ends i t {u,v}
  have g := D.cash_two i d
  rw [a.1,a.2.1 _ q,a.2.1 _ r,a.2.2.1 _ q _ r d] at g
  have e : ({u,v} : Finset D.Gate).card=2 := by simp [d]
  rw [TestsAt,e]
  have j : (Y 2 0).off=8688 ∧ (Y 2 0).sum=10080 := by decide
  apply Comparison.strict _ _ (fun b => by have := b.2.1;omega)
  · unfold Vec.sum at x
    rcases y with s|s
    · have b := a.hot_bound p {u,v}
      rw [e] at b
      rw [if_pos s] at g
      omega
    have b := a.agree_bound p q n s {v} (by simp [d])
    rw [card_singleton] at b
    omega
  omega

theorem three (p : t ∈ D.joint i) (q : u ∈ D.joint i) (r : v ∈ D.joint i)
    (l : w ∈ D.joint i) (n : t ≠ u) (d : v ≠ w) (g : u ∉ ({v,w} : Finset D.Gate))
    (m : D.hue t.val=D.hue u.val) (y : D.hue v.val=D.hue w.val) :
    D.TestsAt i t {u,v,w} := by
  have e : ({v,w} : Finset D.Gate).card=2 := by simp [d]
  have b := a.hot_bound q {v,w}
  have f := a.agree_bound p q n m {v,w} g
  rw [e] at b f
  have h := D.cash_two i d
  rw [a.1,a.2.1 _ r,a.2.1 _ l,a.2.2.1 _ r _ l d,if_pos y] at h
  have c := D.rebate_full i g
  have k : ({u,v,w} : Finset D.Gate).card=3 := by rw [card_insert_of_notMem g,e]
  obtain ⟨x,z⟩ := D.reply_ends i t {u,v,w}
  have j : (Y 3 0).off=108432 ∧ (Y 3 0).sum=125808 := by decide
  rw [TestsAt,k]
  apply Comparison.strict _ _ (fun b => by have := b.2.1;omega)
  · unfold Vec.sum at x
    omega
  omega

end SmallRows
end Hex.Honey.World
