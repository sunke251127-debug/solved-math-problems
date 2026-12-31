import SinkBound

/-! Every extra parent of an ordinary sink uses one of the available excess degrees. This tightens the sink bound when the exceptional area has many neighbours. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {n : ℕ}
theorem sink_reserve (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1)
    (u : i ∈ D.sinkSet r) :
    (D.joint i).card+(D.joint r).card+(D.hubSet r).card ≤ 2*n+1 := by
  obtain ⟨s,b,_⟩ := D.one_root p a g
  have w : 1<Fintype.card D.Area := by omega
  haveI : Nonempty D.Area := ⟨r⟩
  have x := D.excess_all
  have y := D.tie_degree univ
  simp only [D.ties_all] at y
  rw [← add_sum_erase _ _ (mem_univ r)] at y
  let S := univ.erase r
  have v : ∀ j ∈ S,
      1+(if j ∈ D.hubs then 1 else 0)+(if j=i then (D.joint i).card-1 else 0) ≤
        (D.joint j).card := by
    intro j m
    have := card_pos.mpr (D.joint_exists w j)
    by_cases d : j=i
    · subst j
      rw [if_pos rfl,if_neg (D.in_sinkSet.mp u).2]
      omega
    rw [if_neg d]
    split
    · rename_i q
      obtain ⟨l,z⟩ := s.hub_out w (D.in_hubSet.mpr ⟨(mem_erase.mp m).1,q⟩)
      have e := (D.joint_degree j).1
      rw [l,z,card_empty] at e
      omega
    omega
  have h : S.filter (· ∈ D.hubs)=D.hubSet r := by ext;simp [S,hubSet,and_comm]
  have t : i ∈ S := mem_erase.mpr ⟨(D.in_sinkSet.mp u).1,mem_univ _⟩
  have q := sum_le_sum v
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,h,sum_const,sum_const] at q
  simp only [sum_ite_eq',if_pos t,smul_eq_mul,mul_one] at q
  have e : S.card=2*n := by rw [show S=univ.erase r from rfl,card_erase_of_mem (mem_univ _),card_univ,b]; omega
  rw [e] at q
  unfold S at q
  omega

end Hex.Honey.World
