import EightRows
import JointTree

/-! Strict separation at each eight-port corner. Compare the
weighted income to twice the linear-chain prediction. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i : D.Area} {t u v w : D.Gate}
variable {s : D.Block → Bool} {K R : Finset D.Gate}

def UniqueOn (K : Finset D.Gate) :=
  ∀ t ∈ K, ∀ u ∈ K, D.hue t.val=D.hue u.val → t=u

theorem mono_unique (h : D.UniqueOn K) (p : R ⊆ K) : D.UniqueOn R :=
  fun _ m _ n => h _ (p m) _ (p n)

def BestCorner (i : D.Area) (K : Finset D.Gate) :=
  2*(Y K.card 0).sum ≤ D.income (D.rows i) K ∧
    (D.income (D.rows i) K=2*(Y K.card 0).sum ↔ D.UniqueOn K)

theorem two_unique (a : D.UniqueOn K) : K.card ≤ 2 := by
  have v := card_image_iff.mpr (show Set.InjOn (fun t : D.Gate => D.hue t.val) ↑K from
    fun _ m _ n h => a _ m _ n h)
  rw [← v]
  exact (card_le_univ _).trans (by decide)

namespace ShortEight
variable {D} (a : D.ShortEight i)
include a

theorem hot_bound (p : t ∈ D.joint i) (K : Finset D.Gate) :
    D.income (D.hot i t) K ≤ 16*14^K.card := by
  simpa only [a.2.1 t p] using D.income_max (D.hot i t) K

theorem agree_bound (p : t ∈ D.joint i) (q : u ∈ D.joint i) (n : t ≠ u)
    (m : D.hue t.val=D.hue u.val) (K : Finset D.Gate) (b : u ∉ K) :
    D.income (D.hot i t) (insert u K) ≤ 180*14^K.card := by
  have r := D.rebate_one (i:=i) (show D.hot i t ⊆ D.rows i from filter_subset ..) u
  rw [a.2.1 _ p,a.2.2.1 t p u q n,if_pos m] at r
  have e : D.income (D.hot i t) {u}=180 := by omega
  rw [← e,income,income,sum_mul]
  apply sum_le_sum
  intro s _
  rw [D.low_step b,show ({u} : Finset D.Gate)=insert u ∅ from rfl,D.low_step (notMem_empty u)]
  simp only [show D.lowWeight ∅ s=1 by simp [lowWeight],mul_one]
  exact Nat.mul_le_mul_left _ (D.low_max K s)

theorem up_to_two (q : K ⊆ D.joint i)
    (h : ∀ u ∈ K, ∀ v ∈ K, D.hue u.val=D.hue v.val) :
    K=∅ ∨ (∃ v, K={v}) ∨ ∃ v w, v ≠ w ∧ K={v,w} := by
  rcases lt_or_ge 1 K.card with m|m
  · obtain ⟨u,b,v,c,n⟩ := one_lt_card.mp m
    refine .inr (.inr ⟨_,_,n,Subset.antisymm ?_
      (insert_subset b (singleton_subset_iff.mpr c))⟩)
    intro w d
    have y := a.2.2.2 _ (q b) _ (q c) _ (q d) (h _ b _ c) (h _ b _ d)
    exact mem_insert.mpr ((y.resolve_left n).imp Eq.symm (fun e => mem_singleton.mpr e.symm))
  rcases (show K.card=0 ∨ K.card=1 by omega) with b|b
  · exact .inl (card_eq_zero.mp b)
  exact .inr (.inl (card_eq_one.mp b))

theorem nil : D.BestCorner i ∅ := by
  rw [BestCorner,D.cash,a.1,card_empty]
  exact ⟨by decide,iff_of_true (by decide) (by simp [UniqueOn])⟩

theorem one (p : t ∈ D.joint i) : D.BestCorner i {t} := by
  have g := D.cash_one i t
  rw [a.1,a.2.1 _ p] at g
  rw [BestCorner,card_singleton]
  have : (Y 1 0).sum=808 := by decide
  exact ⟨by omega,iff_of_true (by omega) (by simp [UniqueOn])⟩

theorem two (p : u ∈ D.joint i) (q : v ∈ D.joint i) (n : u ≠ v) : D.BestCorner i {u,v} := by
  have g := D.cash_two i n
  rw [a.1,a.2.1 _ p,a.2.1 _ q,a.2.2.1 _ p _ q n] at g
  rw [BestCorner,show ({u,v} : Finset D.Gate).card=2 by simp [n]]
  have h : D.UniqueOn {u,v} ↔ D.hue u.val ≠ D.hue v.val := by
    refine ⟨fun f e => n (f _ (by simp) _ (by simp) e),fun b => ?_⟩
    simp [UniqueOn,b,Ne.symm b]
  rw [h]
  have : (Y 2 0).sum=10080 := by decide
  split at g <;> rename_i z
  · exact ⟨by omega,iff_of_false (by omega) (fun h => h z)⟩
  exact ⟨by omega,iff_of_true (by omega) z⟩

end ShortEight
end Hex.Honey.World
