import Masks
namespace Hex.Honey
open Finset

def turn (m : Mask) (i : I) := m i && m (i+1)
def flag (m : Mask) (i : I) := m i || m (i+1)
def skip (m : Mask) (i : I) := freeAt m (i-1) && freeAt m i
def runs (m : Mask) (c : Bool) : Prop :=
  (∃ i, m i=false) ∧
  (∀ i, m (i-1)=true → m (i+1)=true → m i=true) ∧
  (∀ i, m i ≠ m (i+1) → tint i=c)
instance (m : Mask) (c : Bool) : Decidable (runs m c) := by unfold runs;infer_instance

set_option maxHeartbeats 7000000 in
theorem checked_runs (m : Mask) (c : Bool) (h : runs m c) :
    six m=0 ∨ ((six m=2 ∨ six m=4) ∧ six (turn m)+1=six m ∧
      ∃ i, turn m i=true) := by
  revert c
  refine cases6 (P:=fun s => ∀ t, runs s t → six s=0 ∨ ((six s=2 ∨ six s=4) ∧
    six (turn s)+1=six s ∧ ∃ i, turn s i=true)) ?_ m
  decide +kernel

theorem skip_pair (m : Mask) (i : I) (t : turn m i=true)
    {j : I} (a : skip m j=true) : j=i+3 ∨ j=i+4 := by
  simp only [turn,Bool.and_eq_true] at t
  simp only [skip,freeAt,Bool.and_eq_true,Bool.not_eq_true',
     Bool.or_eq_false_iff] at a
  have b : i ≠ j ∧ i ≠ j-1 ∧ i ≠ j+1 ∧ i+1 ≠ j ∧ i+1 ≠ j-1 ∧ i+1 ≠ j+1 := by
    rw [show j-1+1=j from (show ∀ k : I, k-1+1=k by decide +kernel) _] at a
    grind
  exact (show ∀ i j : I, i ≠ j ∧ i ≠ j-1 ∧ i ≠ j+1 ∧ i+1 ≠ j ∧ i+1 ≠ j-1 ∧
    i+1 ≠ j+1 → j=i+3 ∨ j=i+4 by decide +kernel) _ _ b

theorem tint_flip (i : I) : tint (i+3)= !tint i :=
  (show ∀ i : I, tint (i+3)= !tint i by decide +kernel) _

variable {A D : Finset Pt} {p : Pt} {v : V}
def contact (A D : Finset Pt) := A.filter (fun p => 0 < degreeA D p)
def lengthT (A D : Finset Pt) := (contact A D).card
theorem degree_pos : 0 < degreeA D p ↔ ∃ q ∈ D, Adj p q := card_pos.trans links_non
theorem in_contact : p ∈ contact A D ↔ p ∈ A ∧ ∃ q ∈ D, Adj p q := by
  rw [contact,mem_filter,degree_pos]
theorem contact_pos (d : Disjoint A D) : 0 < lengthT A D ↔ 0 < segs A D := by
  rw [lengthT,card_pos,adjacent_segs d]
  simp only [Finset.Nonempty,in_contact]

theorem hit_corner (n : p ∉ D) (i) :
    corner p i ∈ verts D ↔ flag (ringBits D p) i=true := by
  rw [corner_verts]
  simp [n,flag]
theorem hit_adj (n : p ∉ D) (i : I) (a : corner p i ∈ verts D) :
    0 < degreeA D p := by
  rw [corner_verts] at a
  apply degree_pos.mpr
  exact (a.resolve_left n).elim (fun t => ⟨_,t,i,rfl⟩) fun t => ⟨_,t,i+1,rfl⟩

theorem star_out (n : p ∉ D) (i : I) :
    starV D (corner p i) =
      (if p+dir i ∈ D then 1 else 0) + (if p+dir (i+1) ∈ D then 1 else 0) := by
  have x := star_size (mem_union_left D (mem_singleton_self p)) i
  have a : p+dir i ≠ p := (Adj.ne ⟨i,rfl⟩).symm
  have b : p+dir (i+1) ≠ p := (Adj.ne ⟨i+1,rfl⟩).symm
  rw [star_union (disjoint_singleton_left.mpr n),star_single,if_pos (has_corner ..)] at x
  simp only [mem_union,mem_singleton,a,b,false_or] at x
  omega

def bends (A D : Finset Pt) := (verts A ∩ verts D).filter (fun v => starV D v=2)
theorem in_bends : v ∈ bends A D ↔ v ∈ verts A ∧ starV D v=2 := by
  rw [bends,mem_filter,mem_inter,← star_pos,← star_pos]
  omega

theorem bends_eq (h : p ∈ A) (n : p ∉ D) :
    (corners p ∩ bends A D).card = six (turn (ringBits D p)) := by
  rw [visits_six]
  apply congrArg six
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [true_visits,in_bends,and_iff_right (has_vertex h i),star_out n]
  by_cases a : p+dir i ∈ D <;> by_cases b : p+dir (i+1) ∈ D <;>
    simp [turn,ringBits,a,b]

theorem twice_sum (d : Disjoint A D) :
    ∑ p ∈ A, six (turn (ringBits D p))=twice A D := by
  have t (v) (m : v ∈ bends A D) : starV A v=1 := by
    have a := joint_stars d (mem_filter.mp m).1
    have b := (in_bends.mp m).2
    omega
  rw [sum_congr (s₁:=A) rfl (fun p m => (bends_eq m (disjoint_left.mp d m)).symm),
    ← star_sum,sum_congr rfl t,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  rfl

theorem twice_one (n : p ∉ D) : twice {p} D=six (turn (ringBits D p)) := by
  rw [← twice_sum (disjoint_singleton_left.mpr n),sum_singleton]
theorem twice_one_right (A : Finset Pt) (p : Pt) : twice A {p}=0 := by
  rw [twice,card_eq_zero]
  ext v
  simp only [mem_filter,star_single,notMem_empty,iff_false]
  split <;> simp

structure RunsOn (A D : Finset Pt) (c : Bool) : Prop where
  apart : Disjoint A D
  pattern : ∀ p ∈ A, runs (ringBits D p) c
end Hex.Honey
