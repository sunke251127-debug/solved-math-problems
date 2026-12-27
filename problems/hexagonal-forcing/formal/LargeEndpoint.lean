import DiscountRows

/-! For the two larger clips use only the union bound on up to three
coordinates, and the count of fully inactive rows after that. -/
namespace Hex.Honey.Branch

structure Comparison (x y : Vec) (p : Prop) : Prop where
  lower : Beats x y
  equal : x=y ↔ p

theorem Comparison.strict {x y : Vec} {p : Prop} (a : y.off<x.off)
    (b : y.sum ≤ x.sum) (c : ¬p) : Comparison x y p :=
  ⟨⟨a.le,b⟩,iff_of_false (fun g => a.ne (congrArg Vec.off g.symm)) c⟩

end Hex.Honey.Branch

namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i : D.Area} {t u v w : D.Gate}
variable {s : D.Block → Bool} {K R : Finset D.Gate}

def StraightThrough (i : D.Area) (t : D.Gate) (K : Finset D.Gate) :=
  D.SmallRows i ∧ K.card ≤ 1 ∧ ∀ v ∈ K, D.hue t.val ≠ D.hue v.val

def TestsAt (i : D.Area) (t : D.Gate) (K : Finset D.Gate) :=
  Comparison (D.reply i t (D.lowWeight K)) (Y K.card 0) (D.StraightThrough i t K)

noncomputable def asleep (i : D.Area) (K : Finset D.Gate) :=
  D.rows i \ K.biUnion (D.hot i)

theorem in_asleep : s ∈ D.asleep i K ↔ s ∈ D.rows i ∧ ∀ t ∈ K, ¬ D.lit t s := by
  simp only [asleep,mem_sdiff,mem_biUnion,hot,mem_filter]
  refine ⟨fun x => ⟨x.1,fun t m n => x.2 ⟨t,m,x.1,n⟩⟩,?_⟩
  rintro ⟨x,y⟩
  exact ⟨x,fun ⟨t,m,_,n⟩ => y t m n⟩

theorem reply_min (i : D.Area) (t : D.Gate) (K : Finset D.Gate) :
    (D.asleep i (insert t K)).card*14^K.card ≤ (D.reply i t (D.lowWeight K)).off := by
  have r : D.asleep i (insert t K) ⊆ D.rows i \ D.hot i t :=
    fun _ m => mem_sdiff.mpr ⟨(D.in_asleep.mp m).1,fun y =>
      (D.in_asleep.mp m).2 t (mem_insert_self ..) (mem_filter.mp y).2⟩
  have h := sum_le_sum_of_subset (f:=D.lowWeight K) r
  have q (s) (b : s ∈ D.asleep i (insert t K)) :
      D.lowWeight K s=14^K.card :=
    D.low_cold fun _ n => (D.in_asleep.mp b).2 _ (mem_insert_of_mem n)
  rw [sum_congr rfl q,sum_const,nsmul_eq_mul,Nat.cast_id,← D.yield_cold] at h
  exact h

theorem large_income (a : D.LargeRows i) (p : t ∈ D.joint i) (q : K ⊆ D.joint i) :
    (Y K.card 0).sum < (D.reply i t (D.lowWeight K)).off := by
  obtain ⟨g,e,m,h⟩ := a
  have inc := insert_subset p q
  have u := D.reply_min i t K
  by_cases n : 3 ≤ K.card
  · have sub : D.cold i ⊆ D.asleep i (insert t K) := by
      intro s v
      obtain ⟨x,y⟩ := mem_filter.mp v
      exact D.in_asleep.mpr ⟨x,fun _ b => y _ (inc b)⟩
    exact (Y_three _ n).trans_le ((Nat.mul_le_mul_right _ (g.trans (card_le_card sub))).trans u)
  let J := insert t K
  have b : (J.biUnion (D.hot i)).card ≤ J.card*e := by
    refine card_biUnion_le.trans ?_
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      sum_le_sum (s:=J) (fun _ l => h _ (inc l))
  have z : J.card ≤ 3 := (card_insert_le ..).trans (by omega)
  have l := b.trans (Nat.mul_le_mul_right e z)
  have y : 64<(D.asleep i J).card := by
    unfold asleep
    have := card_sdiff_add_card_inter (D.rows i) (J.biUnion (D.hot i))
    have : (D.rows i ∩ J.biUnion (D.hot i)).card ≤ (J.biUnion (D.hot i)).card :=
      card_le_card inter_subset_right
    omega
  exact ((Y_off_bound K.card).2.trans_lt
    (Nat.mul_lt_mul_of_pos_right y (by positivity))).trans_le u

theorem large_test (a : D.LargeRows i) (p : t ∈ D.joint i) (q : K ⊆ D.joint i) :
    D.TestsAt i t K := by
  have l := D.large_income a p q
  have n : ¬ D.StraightThrough i t K := by
    rintro ⟨⟨e,_⟩,_⟩
    obtain ⟨_,_,y,_⟩ := a
    omega
  apply Comparison.strict _ _ n
  · exact (Nat.le_add_right _ _).trans_lt l
  exact l.le.trans (Nat.le_add_right _ _)

end Hex.Honey.World
