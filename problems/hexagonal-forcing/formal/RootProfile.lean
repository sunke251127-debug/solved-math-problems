import OneRoot

/-! Counts of both ordinary types, on every optimal shape in this
residue class. The exceptional four-end case requires n at least two. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}

namespace Rooted
variable {D}

theorem hub (a : D.Rooted r) (b : i ≠ r) (g : i ∈ D.hubs) :
    D.StandardHub i :=
  (a.kind i b).resolve_right (fun h => by have := (D.atHub.mp g).1;have := h.1;omega)

theorem six (a : D.Rooted r) (b : i ≠ r) (g : i ∉ D.hubs) :
    D.StandardSix i :=
  (a.kind i b).resolve_left (fun h => g h.1)

end Rooted

theorem root_profile (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1) :
    2*(D.hubs.erase r).card+(D.zeroPorts r).card=2*n ∧
    2*((univ.erase r) \ D.hubs).card=2*n+(D.zeroPorts r).card ∧
    ((D.figures r).q=4 → 2 ≤ n) := by
  obtain ⟨s,m,_,w,_⟩ := D.one_root p a g
  have hk : 3 ≤ 4*n+4 := by omega
  have l : Lower (OrderStates D.le) (4*n+4) := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have v := (D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  let S := (univ : Finset D.Area).erase r
  have h (i) (b : i ∈ S) :
      (D.figures i).q+2*(if i ∈ D.hubs then 1 else 0)=6 := by
    split
    · rename_i z
      rw [(D.atHub.mp z).1]
    rename_i z
    rw [(s.six (mem_erase.mp b).1 z).1]
  have y : S.filter (· ∈ D.hubs)=D.hubs.erase r := by ext;simp [S,and_comm]
  have j := sum_congr rfl h
  rw [sum_add_distrib,← mul_sum,← sum_filter,y,sum_const,sum_const,nsmul_eq_mul,
      nsmul_eq_mul,Nat.cast_id,Nat.cast_id,mul_one] at j
  have e := D.total_ends
  rw [← add_sum_erase univ _ (mem_univ r)] at e
  have b := card_sdiff_add_card_inter S D.hubs
  rw [← filter_mem_eq_inter,y] at b
  have t : S.card=2*n := by rw [show S=univ.erase r from rfl,card_erase_of_mem (mem_univ _),card_univ,m];omega
  unfold S at *
  omega

end Hex.Honey.World
