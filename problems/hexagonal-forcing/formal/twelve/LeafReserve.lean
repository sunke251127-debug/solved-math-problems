import FlowSum

/-! Ordinary leaves are counted by the root degree plus the branching surplus of the ordinary sinks. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {n : ℕ}
noncomputable def tipSet (r : D.Area) := (D.sinkSet r).filter fun i => (D.joint i).card=1

theorem leaf_identity (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1) :
    (D.tipSet r).card =
    (D.joint r).card + ∑ i ∈ D.sinkSet r, ((D.joint i).card-2) := by
  have b := (D.one_root p a g).2.1
  have t (i : D.Area) (_ : i ∈ D.sinkSet r) :
      ((D.joint i).card-1) + (if (D.joint i).card=1 then 1 else 0) =
      ((D.joint i).card-2) + 1 := by
    have := card_pos.mpr (D.joint_exists (by omega) i)
    split <;> omega
  have e := sum_congr rfl t
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← show D.tipSet r=(D.sinkSet r).filter fun i => (D.joint i).card=1 from rfl,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one] at e
  have x := D.sink_balance p a g
  have y : 2*(D.sinkSet r).card=2*n+(D.zeroPorts r).card := (D.root_profile p a g).2.1
  have z : 2*(D.hubSet r).card+(D.zeroPorts r).card=2*n := (D.root_profile p a g).1
  omega

theorem fewest_leaves (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1) :
    (D.joint r).card ≤ (D.tipSet r).card ∧
    ((D.tipSet r).card=(D.joint r).card ↔
      ∀ i, i≠r → (D.joint i).card≤2) := by
  rw [D.leaf_identity p a g]
  refine ⟨Nat.le_add_right _ _,?_⟩
  rw [Nat.add_eq_left, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h i e
    by_cases d : i ∈ D.hubs
    · obtain ⟨s,m,_⟩ := D.one_root p a g
      obtain ⟨u,v⟩ := s.hub_out (by omega) (D.in_hubSet.mpr ⟨e,d⟩)
      have w := (D.joint_degree i).1
      rw [v,u,card_empty] at w
      omega
    exact Nat.sub_eq_zero_iff_le.mp (h i (D.in_sinkSet.mpr ⟨e,d⟩))
  exact fun h i u => Nat.sub_eq_zero_of_le (h i (D.in_sinkSet.mp u).1)

theorem many_leaves (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1) :
    5*(D.tipSet r).card ≤ 4*(D.sinkSet r).card+(D.joint r).card := by
  obtain ⟨s,_,_⟩ := D.one_root p a g
  have t (i : D.Area) (m : i ∈ D.sinkSet r) :
      (D.joint i).card-1 + 5*(if (D.joint i).card=1 then 1 else 0) ≤ 5 := by
    have l := (D.joint_degree i).2
    obtain ⟨h,k⟩ := D.in_sinkSet.mp m
    rw [(s.six h k).1] at l
    split <;> omega
  have e := sum_le_sum t
  rw [sum_add_distrib,← mul_sum,← sum_filter,← show D.tipSet r=(D.sinkSet r).filter fun i => (D.joint i).card=1 from rfl,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,mul_one] at e
  have x := D.sink_balance p a g
  have y : 2*(D.sinkSet r).card=2*n+(D.zeroPorts r).card := (D.root_profile p a g).2.1
  have z : 2*(D.hubSet r).card+(D.zeroPorts r).card=2*n := (D.root_profile p a g).1
  omega

end Hex.Honey.World
