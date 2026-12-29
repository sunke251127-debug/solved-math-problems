import DegreeReserve

/-! Balance at the regular six-port sinks. The excess over their mandatory one parent is an exact budget. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {n : ℕ}
theorem Rooted.total_flow {D : World} {r : D.Area} (s : D.Rooted r) :
    (∑ i, (D.upstream i).card)=∑ i, (D.downstream i).card := by
  have w (i : D.Area) : (D.upstream i).card =
      ∑ j, if i ∈ D.downstream j then 1 else 0 := by
    have y : univ.filter (fun j => i ∈ D.downstream j)=D.upstream i := by
      ext
      simp only [mem_filter,mem_univ,true_and,s.reverse_flow]
    rw [← sum_filter,y,sum_const,smul_eq_mul,mul_one]
  simp_rw [w]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter,show univ.filter (· ∈ D.downstream j)=D.downstream j by ext;simp,
      sum_const,smul_eq_mul,mul_one]

theorem Rooted.sink_flow {D : World} {r : D.Area} (s : D.Rooted r) (b : 1<Fintype.card D.Area) :
    (D.upstream r).card + (∑ i ∈ D.sinkSet r, (D.joint i).card)=
    (D.downstream r).card + (D.hubSet r).card*2 := by
  have d : Disjoint (D.hubSet r) (D.sinkSet r) :=
    disjoint_left.mpr fun _ x y => (D.in_sinkSet.mp y).2 (D.in_hubSet.mp x).2
  have o : r ∉ D.hubSet r ∪ D.sinkSet r := by simp [D.in_hubSet,D.in_sinkSet]
  have h := s.total_flow
  rw [← D.union_areas r,sum_insert o,sum_insert o,sum_union d,sum_union d] at h
  have x : (∑ i ∈ D.hubSet r, (D.upstream i).card)=0 := sum_eq_zero fun i u => by
    rw [(s.hub_out b u).2,card_empty]
  have y : (∑ i ∈ D.sinkSet r, (D.downstream i).card)=0 := sum_eq_zero fun i u => by
    rw [s.sink_out u,card_empty]
  have t : (∑ i ∈ D.hubSet r, (D.downstream i).card)= (D.hubSet r).card*2 := by
    rw [sum_congr rfl (fun i u => (s.hub_out b (i:=i) u).1),sum_const,smul_eq_mul]
  have z : (∑ i ∈ D.sinkSet r, (D.upstream i).card)=(∑ i ∈ D.sinkSet r, (D.joint i).card) := by
    apply sum_congr rfl
    intro i u
    have w := (D.joint_degree i).1
    rwa [s.sink_out u,card_empty,add_zero] at w
  rwa [x,y,t,z,zero_add,add_zero] at h

theorem sink_balance (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1) :
    (∑ i ∈ D.sinkSet r, ((D.joint i).card-1)) +
      (D.joint r).card+(D.hubSet r).card = 2*n := by
  obtain ⟨s,b,_⟩ := D.one_root p a g
  have v : 1<Fintype.card D.Area := by omega
  have c := s.sink_flow v
  have h : (∑ i ∈ D.sinkSet r, ((D.joint i).card-1)) + (D.sinkSet r).card =
      ∑ i ∈ D.sinkSet r, (D.joint i).card := by
    have f : (D.sinkSet r).card=(∑ _i ∈ D.sinkSet r, 1) := by simp
    rw [f,← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (card_pos.mpr (D.joint_exists v i))
  have x := (D.joint_degree r).1
  have y := D.downstream_card r
  have z : 2*(D.sinkSet r).card=2*n+(D.zeroPorts r).card := (D.root_profile p a g).2.1
  have u : 2*(D.hubSet r).card+(D.zeroPorts r).card=2*n := (D.root_profile p a g).1
  omega

end Hex.Honey.World
