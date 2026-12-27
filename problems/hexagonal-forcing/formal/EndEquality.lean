import WorldGuard

/-! Equality in the terminal size bound is a pointwise condition.
Every unoccupied tip of the specified colour has four clear sides.
At most two resources remain: missing tips and internal corners. -/
namespace Hex.Honey
open Finset

structure EndEquality (T R : Finset Pt) (c : Bool) : Prop where
  disk : Flat T
  even : Balanced T
  mono : Guard T R c
  apart : Disjoint T R
  tight : along T R = T.card

namespace EndEquality
variable {T R : Finset Pt} {c : Bool} (E : EndEquality T R c)
include E

theorem credit : (missed T R c).card+deep T c=2 := by
  have := (E.even.counts E.disk c).2.2.2.2
  have := E.mono.split
  have := E.tight
  omega

theorem tight_cell {p : Pt} (m : p ∈ T) :
    2+six (fullAt (ringBits T p) (!c)) = six (ringBits T p)+six (spikeAt (ringBits T p) c) ∧
    six (spikeAt (ringBits T p) c) = (corners p ∩ missed T R c).card := by
  have eq : 2+(corners p ∩ colour (buried T) (!c)).card =
      degreeA T p + (corners p ∩ missed T R c).card := by
    by_contra h
    have a := sum_lt_sum (s:=T) (fun _ g => E.mono.each E.apart g)
      ⟨p,m,lt_of_le_of_ne (E.mono.each E.apart m) h⟩
    have l : (∑ v ∈ colour (buried T) (!c), starV T v)=3*deep T (!c) := by
      rw [sum_congr (s₁:=colour (buried T) (!c)) (g:=fun _ => 3) rfl
        (by intro v u;exact in_buried.mp (in_colour.mp u).1),sum_const,nsmul_eq_mul,Nat.cast_id,
        mul_comm]
      rfl
    have r : (∑ v ∈ missed T R c, starV T v)=(missed T R c).card := by
      rw [sum_congr (s₁:=missed T R c) (g:=fun _ => 1) rfl
        (by intro v u;exact in_apex.mp (in_colour.mp (mem_sdiff.mp u).1).1),
        sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,
      degree_internal,← star_sum,← star_sum,l,r,E.even.opposite E.disk] at a
    have := E.even.span E.disk c
    have := E.credit
    omega
  rw [degree_six,visits_six,crosses m] at eq
  have l := local_inequality (ringBits T p) c
  have r : six (spikeAt (ringBits T p) c) ≤ (corners p ∩ missed T R c).card := by
    rw [visits_six]
    exact six_le fun _ s => (true_visits ..).mpr (E.mono.block E.apart m s)
  omega

theorem spike {p : Pt} (m : p ∈ T) (i : I) :
    corner p i ∈ missed T R c ↔ spikeAt (ringBits T p) c i=true := by
  refine ⟨fun h => ?_,E.mono.block E.apart m⟩
  have s := (E.tight_cell m).2
  rw [visits_six,← sum_mask,← sum_mask] at s
  have v (j : I) (_ : j ∈ univ) :
      bit (spikeAt (ringBits T p) c j) ≤ bit (visits (missed T R c) p j) := by
    have t (a : spikeAt (ringBits T p) c j=true) :=
      (true_visits ..).mpr (E.mono.block E.apart m a)
    unfold bit
    split_ifs <;> first | decide | contradiction | grind
  by_contra n
  apply (ne_of_lt (sum_lt_sum v ⟨i,mem_univ i,?_⟩)) s
  simp [bit,n,h]

end EndEquality
end Hex.Honey
