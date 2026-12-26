import RunCount
import Pieces
/-! A remaining region with all terminal patches, including the unrelated
ones. The four numbers used in the local inequality are defined by sets. -/
namespace Hex.Honey
open Finset

structure Sector (Y : Type) where
  A : Finset Pt
  T : Pieces Y
  flat : Flat A
  solid : ∀ i, Flat (T.set i)
  hue : Y → Bool
  regular : ∀ i, RunsOn A (T.set i) (hue i)
  one : ∀ i, 0 < segs A (T.set i) → joinN A (T.set i)=1

namespace Sector
variable {Y : Type} [Fintype Y] (Q : Sector Y) {p q : Pt} {i j : Y}

def near := univ.filter fun i => 0 < segs Q.A (Q.T.set i)
def tags (p : Pt) := univ.filter fun i => 0 < degreeA (Q.T.set i) p
def layer (n : ℕ) := Q.A.filter (fun p => (Q.tags p).card=n)
abbrev x := (Q.layer 1).card
abbrev y := (Q.layer 2).card
abbrev z := (Q.layer 0).card
abbrev qnum := Q.near.card
abbrev len (i : Y) := lengthT Q.A (Q.T.set i)
theorem tag : i ∈ Q.tags p ↔ 0 < degreeA (Q.T.set i) p := by simp [tags]
theorem near_iff : i ∈ Q.near ↔ 0 < segs Q.A (Q.T.set i) := by simp [near]
theorem at_layer {n} : p ∈ Q.layer n ↔ p ∈ Q.A ∧ (Q.tags p).card=n := mem_filter
omit [Fintype Y] in
theorem apart (i : Y) : Disjoint Q.A (Q.T.set i) := (Q.regular i).apart

theorem tag_eq :
    p ∈ contact Q.A (Q.T.set i) ↔ p ∈ Q.A ∧ i ∈ Q.tags p := by
  rw [contact,mem_filter,Q.tag]
theorem tagged : i ∈ Q.near ↔ 0 < Q.len i :=
  Q.near_iff.trans (contact_pos (Q.apart _)).symm
theorem chosen (m : i ∈ Q.near) : ∃ p ∈ Q.A, i ∈ Q.tags p := by
  obtain ⟨p,h⟩ := card_pos.mp (Q.tagged.mp m)
  exact ⟨p,Q.tag_eq.mp h⟩
theorem incident (m : p ∈ Q.A) (k : i ∈ Q.tags p) : i ∈ Q.near :=
  Q.tagged.mpr (card_pos.mpr ⟨p,Q.tag_eq.mpr ⟨m,k⟩⟩)

theorem corners_total (m : p ∈ Q.A) :
    3*(Q.tags p).card ≤ (corners p ∩ verts (Q.T.merge (Q.tags p))).card := by
  rw [Q.T.vertex_card]
  have b := sum_le_sum (s:=Q.tags p) (fun i u =>
    (Q.regular i).at_least_three m (Q.tag.mp u))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at b
  exact b

theorem max_two (m : p ∈ Q.A) : (Q.tags p).card ≤ 2 := by
  have h := (Q.corners_total m).trans (card_le_card inter_subset_left)
  rw [corners_card] at h
  omega

theorem layer_card (n) :
    (Q.layer n).card=∑ p ∈ Q.A, if (Q.tags p).card=n then 1 else 0 := count_sum ..

theorem counts :
    Q.A.card=Q.x+Q.y+Q.z ∧ (∑ i, Q.len i)=Q.x+2*Q.y := by
  have a (p) (m : p ∈ Q.A) :
      1=(if (Q.tags p).card=1 then 1 else 0)+(if (Q.tags p).card=2 then 1 else 0)+
        (if (Q.tags p).card=0 then 1 else 0) := by
    have := Q.max_two m
    split_ifs <;> omega
  have b (p) (m : p ∈ Q.A) :
      (Q.tags p).card=(if (Q.tags p).card=1 then 1 else 0)+
        2*(if (Q.tags p).card=2 then 1 else 0) := by
    have := Q.max_two m
    split_ifs <;> omega
  have c := sum_congr (s₁:=Q.A) rfl a
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at c
  have d := sum_congr (s₁:=Q.A) rfl b
  rw [sum_add_distrib,← mul_sum] at d
  have z : (∑ i, Q.len i)=∑ p ∈ Q.A, (Q.tags p).card :=
    double univ Q.A (fun i p => 0 < degreeA (Q.T.set i) p)
  unfold x y
  unfold Sector.z
  rw [Q.layer_card,Q.layer_card,Q.layer_card,z]
  exact ⟨c,d⟩

theorem area : Q.A.card=Q.x+Q.y+Q.z := Q.counts.1

theorem none_double (a : Q.y=0) (m : p ∈ Q.A) : (Q.tags p).card ≤ 1 := by
  by_contra! k
  have := Q.max_two m
  have bad : p ∈ Q.layer 2 := Q.at_layer.mpr ⟨m,by omega⟩
  rw [card_eq_zero.mp a] at bad
  exact notMem_empty _ bad

theorem free_of_tags (m : p ∈ Q.A) : p ∉ Q.T.all := by
  intro a
  obtain ⟨i,h⟩ := Q.T.at_all.mp a
  exact disjoint_left.mp (Q.apart i) m h
end Sector
end Hex.Honey
