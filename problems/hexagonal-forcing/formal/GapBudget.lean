import GapWings

/-! Budget accounting on the strict half of the path. Any
unspent units come in pairs, except possibly at a central site. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

variable {p q : ℕ → ℤ}

structure Split (n : ℕ) (W : List ℕ) (p q : ℕ → ℤ) : Prop where
  len : W.length=n+1
  small : W.sum≤3
  disj : Disjoint (wing n p) (wing n q)
  whole : ∀ i, i ∈ wing n p ∪ wing n q ↔ 2*i<n ∧ feeAt W i≠feeAt W (n-i)
  one : ∀ i ∈ wing n p, p i=code W i-code W (n-i)
  two : ∀ i ∈ wing n q, q i=code W i-code W (n-i)

theorem swap_split (l : W.length=n+1) (l' : L.length=n+1)
    (u : W.sum≤3) (v : L.sum≤3) (e : parallel n W L) :
    Split n W (leftDiff n W L) (rightDiff n W L) := by
  have t := (parallel_fold n u v).mp e
  refine ⟨l,u,pair_disjoint (code_sparse l u) (code_sparse l' v) t,
    fun _ => swap_alt e u v,?_,?_⟩
  · intro i x
    obtain ⟨h,j⟩ := in_wing.mp x
    simp only [leftDiff,Pi.sub_apply,code] at j ⊢
    rcases e i (by omega) with z|z
    · rw [z.1,sub_self] at j
      contradiction
    rw [z.2]
  intro i x
  obtain ⟨h,j⟩ := in_wing.mp x
  simp only [rightDiff,Pi.sub_apply,rev,code] at j ⊢
  rcases e i (by omega) with z|z
  · rw [z.2]
  rw [z.1,sub_self] at j
  contradiction

namespace Split
variable (s : Split n W p q)
include s

theorem other : Split n W q p :=
  ⟨s.len,s.small,s.disj.symm,by rw [union_comm];exact s.whole,s.two,s.one⟩

theorem content (i : ℕ) (x : i ∈ wing n p ∪ wing n q) : 1≤massAt n W i := by
  have := ((s.whole i).mp x).2
  unfold massAt
  omega

theorem budget :
    ∃ t : ℕ, W.sum=(∑ i ∈ wing n p ∪ wing n q, massAt n W i)+2*t+
      (if n%2=0 then feeAt W (n/2) else 0) := by
  let J := wing n p ∪ wing n q
  have z : J ⊆ leftHalf n := fun i h => in_left.mpr ((s.whole i).mp h).1
  refine ⟨∑ i ∈ leftHalf n \ J, feeAt W i,?_⟩
  have w : ∑ i ∈ leftHalf n \ J, massAt n W i=2*∑ i ∈ leftHalf n \ J, feeAt W i := by
    rw [mul_sum]
    refine sum_congr rfl fun i h => ?_
    obtain ⟨b,g⟩ := mem_sdiff.mp h
    have e : feeAt W i=feeAt W (n-i) := by
      by_contra q
      exact g ((s.whole i).mpr ⟨in_left.mp b,q⟩)
    rw [massAt,← e,two_mul]
  rw [← mass_half W s.len,← w,add_comm (∑ i ∈ wing n p ∪ wing n q, massAt n W i),
    sum_sdiff z]

theorem size : (wing n p).card+(wing n q).card≤3 ∧
    ((wing n p).card+(wing n q).card=3 →
      ∀ i ∈ wing n p ∪ wing n q, massAt n W i=1) := by
  have v := sum_le_sum s.content
  have h : ∑ _i ∈ wing n p ∪ wing n q, 1=(wing n p).card+(wing n q).card := by
    simp [card_union_of_disjoint s.disj]
  obtain ⟨_,e⟩ := s.budget
  have := s.small
  exact ⟨by omega,fun t _ y => ((sum_eq_sum_iff_of_le s.content).mp (by omega) _ y).symm⟩

end Split

theorem diff_amount (w : i≠j) (t : i+j≤2) :
    (amount i-amount j=4 ∨ amount i-amount j= -4) ∧ i+j=1 ∨
    (amount i-amount j=6 ∨ amount i-amount j= -6) ∧ i+j=2 := by
  rcases show i=0 ∧ j=1 ∨ i=1 ∧ j=0 ∨ i=0 ∧ j=2 ∨ i=2 ∧ j=0 by omega with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

end Hex.Honey.Radial