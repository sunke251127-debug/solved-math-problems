import Partition
import RootTree
namespace Hex.Honey
open Finset

theorem exact_sums {I R : Type} [Fintype I] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {f g : I → R} (m : ∀ i, f i ≤ g i)
    (t : (∑ i, f i) = ∑ i, g i) (i : I) : f i=g i := by
  by_contra n
  exact (ne_of_lt (sum_lt_sum (fun j _ => m j)
    ⟨i,mem_univ _,lt_of_le_of_ne (m _) n⟩)) t

namespace Partition
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y] (P : Partition X Y)

theorem count_source (S : Finset Y) : chi (P.T.merge S)=S.card := by
  rw [P.T.euler,sum_congr rfl (fun j _ => (P.source j).chi_eq),sum_const,nsmul_eq_mul,mul_one]
theorem count_area :
    P.total.card=(∑ i, (P.C.set i).card)+(∑ j, (P.T.set j).card) := by
  rw [total,card_union_of_disjoint P.dis,P.C.card,P.T.card]

theorem major (i j) :
    (if 0 < segs (P.C.set i) (P.T.set j) then 1 else 0) ≤ joinN (P.C.set i) (P.T.set j) :=
  by split
     next h => exact P.positive i j h
     next => exact Nat.zero_le _

theorem neighbors_le (i : X) :
    (P.neighbors i).card ≤ joinN (P.C.set i) P.T.all := by
  rw [neighbors,count_sum,P.T.joined (P.dis.mono_left (P.C.suball i))]
  exact sum_le_sum (fun _ _ => P.major _ _)

theorem joined_total :
    joinN P.C.all P.T.all=∑ i, joinN (P.C.set i) P.T.all := by
  rw [join_symm,P.C.joined P.dis.symm]
  exact sum_congr rfl (fun _ _ => join_symm ..)

theorem fixed_values :
    P.incidences.card+1=Fintype.card X+Fintype.card Y ∧
    joinN P.C.all P.T.all=P.incidences.card ∧ chi P.C.all=Fintype.card X := by
  obtain ⟨x,m⟩ := P.has_point
  have a := P.connected.min_edges m
  rw [card_univ,Fintype.card_sum] at a
  have b : P.incidences.card ≤ joinN P.C.all P.T.all := by
    rw [P.incident_count,P.joined_total]
    exact sum_le_sum fun i _ => P.neighbors_le i
  have c : chi P.C.all ≤ Fintype.card X := by
    rw [P.C.euler]
    have z := sum_le_sum (s:=(univ : Finset X)) (fun i _ => (P.C.link i).upper)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at z
    exact z
  have e := join_chi P.dis
  rw [P.flat.chi_eq,P.count_source,card_univ] at e
  omega

theorem is_tree : (∑ i, (P.neighbors i).card)+1=Fintype.card X+Fintype.card Y :=
  by rw [← P.incident_count];exact P.fixed_values.1

theorem remaining_flat (i : X) : Flat (P.C.set i) := by
  apply (flat_iff (P.C.non i) (P.C.link i)).mpr
  have a := P.fixed_values.2.2
  rw [P.C.euler] at a
  apply exact_sums (g:=fun _ => (1:ℤ)) (fun i => (P.C.link i).upper) _ i
  rw [a,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem neighbor_eq (i : X) :
    (P.neighbors i).card=joinN (P.C.set i) P.T.all := by
  apply exact_sums P.neighbors_le _ i
  rw [← P.incident_count,← P.joined_total,P.fixed_values.2.1]

theorem exact_join (i : X) (j : Y) :
    joinN (P.C.set i) (P.T.set j)=if 0 < segs (P.C.set i) (P.T.set j) then 1 else 0 := by
  symm
  apply exact_sums (P.major i) _ j
  rw [← count_sum,← P.T.joined (P.dis.mono_left (P.C.suball i))]
  exact P.neighbor_eq _

theorem rooted : ∃ T : Rooted (X ⊕ Y), ∀ i j, P.adjacent i j →
    T.parent (.inl i) = .inr j ∨ T.parent (.inr j) = .inl i := by
  obtain ⟨x,m⟩ := P.has_point
  obtain ⟨T,h⟩ := Net.root_exists P.connected.conn m (by
    rw [card_univ,Fintype.card_sum,P.fixed_values.1])
  exact ⟨T,fun i j a => h (i,j) ((P.inc _).mpr a)⟩
end Partition
end Hex.Honey
