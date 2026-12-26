import Prune
import Sector

namespace Hex.Honey.Sector
open Finset
variable {Y : Type} [Fintype Y] (Q : Sector Y) {p : Pt} {i j : Y}
def core := Q.A.filter (fun p => ∀ i ∈ Q.tags p, 2 ≤ Q.len i)
def long := Q.near.filter (fun i => 2 ≤ Q.len i)
abbrev lines := Q.long.card
def extent := ∑ i ∈ Q.near, lengthT Q.core (Q.T.set i)
def band := Q.T.merge Q.near

theorem kept : p ∈ Q.core ↔ p ∈ Q.A ∧ ∀ i ∈ Q.tags p, 2 ≤ Q.len i := mem_filter
theorem csub : Q.core ⊆ Q.A := filter_subset ..
theorem is_long : i ∈ Q.long ↔ 2 ≤ Q.len i := by
  rw [long,mem_filter,Q.tagged]
  omega
theorem omitted (m : p ∈ Q.A) (n : p ∉ Q.core) : ∃ i ∈ Q.tags p, Q.len i=1 := by
  rw [Q.kept,and_iff_right m] at n
  push Not at n
  obtain ⟨i,u,a⟩ := n
  have := Q.tagged.mp (Q.incident m u)
  exact ⟨i,u,by omega⟩

theorem slim (p) (m : p ∈ Q.A) (n : p ∉ Q.core) : Slim Q.A p := by
  obtain ⟨i,g,h⟩ := Q.omitted m n
  exact (Q.regular i).slim (Q.tag_eq.mpr ⟨m,g⟩) h

theorem retain (a : Q.y=0) (m : p ∈ Q.A) (t : i ∈ Q.tags p) :
    p ∈ Q.core ↔ 2 ≤ Q.len i := by
  rw [Q.kept,and_iff_right m]
  refine ⟨fun e => e _ t,fun g j s => ?_⟩
  rwa [card_le_one.mp (Q.none_double a m) _ s _ t]

theorem length_core (a : Q.y=0) (i) :
    lengthT Q.core (Q.T.set i)=if 2 ≤ Q.len i then Q.len i else 0 := by
  have e : contact Q.core (Q.T.set i) =
      if 2 ≤ Q.len i then contact Q.A (Q.T.set i) else ∅ := by
    ext p
    rw [contact,mem_filter,← Q.tag]
    split
    next s =>
      rw [Q.tag_eq]
      exact ⟨fun ⟨h,t⟩ => ⟨Q.csub h,t⟩,
        fun ⟨m,t⟩ => ⟨(Q.retain a m t).mpr s,t⟩⟩
    next s =>
      simp only [notMem_empty,iff_false]
      exact fun ⟨m,t⟩ => s ((Q.kept.mp m).2 i t)
  rw [lengthT,e]
  split <;> rfl

theorem extent_ge (a : Q.y=0) : 2*Q.lines ≤ Q.extent := by
  have z (i) (_ : i ∈ Q.near) :
      2*(if 2 ≤ Q.len i then 1 else 0) ≤ lengthT Q.core (Q.T.set i) := by
    rw [Q.length_core a]
    split <;> omega
  have q := sum_le_sum z
  rw [← mul_sum,← count_sum] at q
  exact q

theorem extent_eq (a : Q.y=0) : Q.x+Q.lines=Q.qnum+Q.extent := by
  have c (i) (h : i ∈ Q.near) :
      Q.len i+(if 2 ≤ Q.len i then 1 else 0) = 1+lengthT Q.core (Q.T.set i) := by
    have g := Q.tagged.mp h
    rw [Q.length_core a]
    split <;> omega
  have h := sum_congr (s₁:=Q.near) rfl c
  have t : (∑ i ∈ Q.near, Q.len i)=Q.x := by
    have r := Q.counts.2
    rw [a,mul_zero,add_zero] at r
    rw [← r]
    exact sum_subset (subset_univ _) (fun i _ n => Nat.eq_zero_of_not_pos (mt Q.tagged.mpr n))
  rw [sum_add_distrib,sum_add_distrib,t,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← count_sum] at h
  exact h

theorem core_size (a : Q.y=0) : Q.core.card=Q.z+Q.extent := by
  have weight : (∑ p ∈ Q.core, (Q.tags p).card)=Q.extent := by
    have u : (∑ i ∈ Q.near, lengthT Q.core (Q.T.set i)) =
        ∑ i, lengthT Q.core (Q.T.set i) := by
      refine sum_subset (subset_univ _) (fun i _ n => ?_)
      rw [Q.length_core a]
      have m := mt Q.tagged.mpr n
      split <;> omega
    rw [extent,u]
    exact (double univ Q.core (fun i p => 0 < degreeA (Q.T.set i) p)).symm
  have g (p) (m : p ∈ Q.core) :
      1 = (if (Q.tags p).card=0 then 1 else 0)+(Q.tags p).card := by
    have := Q.none_double a (Q.csub m)
    split <;> omega
  have f := sum_congr (s₁:=Q.core) rfl g
  have eq : Q.core.filter (fun p => (Q.tags p).card=0)=Q.layer 0 := by
    ext p
    rw [mem_filter,Q.at_layer]
    refine ⟨fun t => ⟨Q.csub t.1,t.2⟩,fun t => ⟨Q.kept.mpr ⟨t.1,?_⟩,t.2⟩⟩
    simp [card_eq_zero.mp t.2]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,weight,
      ← count_sum,eq] at f
  exact f

theorem empty_case (a : Q.y=0) (n : ¬Q.core.Nonempty) :
    Q.z=0 ∧ Q.qnum=Q.x ∧ Q.qnum ≤ 3 := by
  have h := Q.core_size a
  rw [not_nonempty_iff_eq_empty.mp n,card_empty] at h
  have g := clique_size Q.flat.linked (fun p m => Q.slim p m (fun t => n ⟨_,t⟩))
  have u := Q.area
  have b := Q.extent_eq a
  have t := Q.extent_ge a
  omega
end Hex.Honey.Sector
