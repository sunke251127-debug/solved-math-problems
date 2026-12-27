import RootCorner

/-! Two lower estimates using rows with zero or one active post. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {G U R I : Finset D.Gate} {c : ℕ}

theorem corner_cold (b : s ∈ D.cold i) (K) : D.corner i K s=D.baseline i K := by
  refine prod_congr rfl fun t m => ?_
  rw [receive,D.when_cold.mpr ((mem_filter.mp b).2 _ m)]
  rfl

theorem cold_bound (i : D.Area) (K) :
    (D.cold i).card*D.baseline i K ≤ D.cornerSum i K := by
  have h := sum_le_sum_of_subset (f:=D.corner i K)
    (show D.cold i ⊆ D.rows i from filter_subset ..)
  rw [sum_congr rfl (fun _ m => D.corner_cold m K),sum_const,nsmul_eq_mul,Nat.cast_id] at h
  exact h

theorem corner_light (b : s ∈ D.sparse i) (K) : D.baseline i K ≤ 7*D.corner i K s := by
  obtain ⟨m,d⟩ := mem_filter.mp b
  by_cases l : ∃ t ∈ D.joint i, D.lit t s
  · obtain ⟨t,h,n⟩ := l
    have g (u) (p : u ∈ (D.joint i).erase t) :
        D.receive u (D.factor i K u) s=(D.factor i K u).off := by
      have a : ¬D.lit u s := fun q => (mem_erase.mp p).1 (d _ (mem_erase.mp p).2 _ h q n)
      rw [receive,D.when_cold.mpr a]
      rfl
    rw [corner,baseline,← mul_prod_erase _ _ h,← mul_prod_erase _ (fun u =>
      D.receive u (D.factor i K u) s) h,prod_congr rfl g,← mul_assoc]
    exact Nat.mul_le_mul_right _ (ok_seventh _ _ _)
  push Not at l
  rw [D.corner_cold (mem_filter.mpr ⟨m,l⟩)]
  omega

theorem light_bound (a : D.MiddleRows i) (K) : 111*D.baseline i K ≤ 7*D.cornerSum i K := by
  let f (s : D.Block → Bool) := if s ∈ D.cold i then 6*D.baseline i K else 0
  let g (s : D.Block → Bool) := if s ∈ D.sparse i then D.baseline i K else 0
  have z (s) (_ : s ∈ D.rows i) : f s+g s ≤ 7*D.corner i K s := by
    unfold f g
    by_cases v : s ∈ D.cold i
    · rw [if_pos v,D.corner_cold v]
      split <;> omega
    rw [if_neg v,zero_add]
    split
    · exact D.corner_light (by assumption) K
    exact Nat.zero_le _
  have h := sum_le_sum z
  have b : (D.rows i).filter (· ∈ D.cold i)=D.cold i :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))
  have d : (D.rows i).filter (· ∈ D.sparse i)=D.sparse i :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))
  unfold f g at h
  rw [sum_add_distrib,← sum_filter,← sum_filter,b,d,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,Nat.cast_id,Nat.cast_id,← mul_sum] at h
  apply (Nat.mul_le_mul_right _ a.1).trans
  rw [add_mul,mul_comm 6,mul_assoc]
  exact h

end Hex.Honey.World
