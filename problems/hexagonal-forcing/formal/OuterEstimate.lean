import OuterBranches

/-! Counting the terminals of degree three in an outer minimizer.
All estimates use the actual cell system. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ}

noncomputable def areaExtra (i : D.Area) :=
  (D.figures i).q+2*(D.figures i).D+(if i ∈ D.hubs then 2 else 0)-6

theorem extra_eq {i : D.Area} (m : (D.figures i).listed) :
    D.areaExtra i+6=(D.figures i).q+2*(D.figures i).D+(if i ∈ D.hubs then 2 else 0) ∧
    (D.areaExtra i=0 → (D.figures i).basic ∨ ((D.figures i).q=2 ∧ (D.figures i).D=2)) := by
  unfold areaExtra
  unfold Region.listed at m
  unfold Region.basic
  split
  next a => have := D.atHub.mp a;omega
  next a => rw [D.atHub] at a; omega

theorem outer_identity (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) :
    (∑ i, D.areaExtra i)+34*k+3*Fintype.card D.Area+4*(∑ t, D.capSum t) =
      4*D.A.card+17+2*D.hubs.card ∧ D.centres ≤ ∑ t, D.capSum t := by
  have a : 2 ≤ k := by omega
  letI := D.area_non a l
  have s := D.separated a l
  have m := (D.side_totals hk l z).1
  have h : 4 < Fintype.card D.Gate := by omega
  let P := D.certificate s h
  have f : 2*D.A.card+9+Fintype.card D.Area=9*Fintype.card D.Gate+
      (∑ i,(D.figures i).D)+2*(∑ t,D.capSum t) := by
    rw [← D.explicit_area s h]
    exact P.accounting
  have x := D.total_ends
  have g := sum_congr (s₁:=univ) rfl (fun i _ => (D.extra_eq (D.outer_region a l z i).2.1).1)
  have j : (∑ i, if i ∈ D.hubs then 2 else 0)=D.hubs.card*2 := by
    have w : (univ.filter (fun i => i ∈ D.hubs))=D.hubs := by ext i; simp
    rw [← sum_filter,w,sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Nat.cast_id,sum_add_distrib,
      sum_add_distrib,← mul_sum,j] at g
  exact ⟨by omega,(D.centre_charge a l z).1.trans
    (sum_le_sum fun t _ => D.inner_cap t)⟩

theorem outer_estimate (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (n : 0 < D.centres) :
    4*D.centres+34*k ≤ 4*H k+12 ∧
    (k < 4*D.centres+5 →
      (k=4*D.centres+2 ∨ k=4*D.centres+4) ∧
      Fintype.card D.Area=2*D.centres+1 ∧ D.hubs.card+1=D.centres ∧
      ∀ i, (D.figures i).basic ∨ ((D.figures i).q=2 ∧ (D.figures i).D=2)) := by
  obtain ⟨a,b⟩ := D.branch_bounds hk l z n
  obtain ⟨c,d⟩ := D.outer_identity hk l z
  have f := (main_result.2.2 k hk).2.2.1
  refine ⟨by omega,fun u => ?_⟩
  have p : k=4*D.centres+2 ∨ k=4*D.centres+4 := by omega
  have q : 4*D.centres+34*k=4*H k+12 := by
    rw [formula,(ceil_formula hk).1]
    rcases p with p|p <;> omega
  refine ⟨p,by omega,by omega,fun i => ?_⟩
  apply (D.extra_eq (D.outer_region (by omega : 2 ≤ k) l z i).2.1).2
  have e : D.areaExtra i ≤ ∑ j, D.areaExtra j :=
    single_le_sum (fun j _ => Nat.zero_le (D.areaExtra j)) (mem_univ i)
  omega

theorem outer_two_plain (l : Lower (OrderStates D.le) 2)
    (z : D.A.card=H 2+D.centres) : D.centres=0 := by
  have u := D.centre_charge (by decide) l z
  rw [main_result.2.1] at z
  have b := D.outer_small l z
  omega

end Hex.Honey.World
