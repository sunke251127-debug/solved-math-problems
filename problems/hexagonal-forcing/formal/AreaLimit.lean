import Direct

/-! A uniform bound on the size of each residual region in an optimum.
No enumeration is used. -/
namespace Hex
open Finset
open scoped Classical

theorem Region.contact_min (a : Region) : a.q ≤ a.x+2*a.y := by
  cases a.shape with
  | double h g t p => omega
  | clique h g t p => omega
  | expanded hy u =>
    have := u.length
    have := u.contacts
    omega

theorem Region.size_limit (a : Region) (h : a.q+4*a.D ≤ 12) :
    a.x+a.y+a.z ≤ 25 := by
  have := a.contact_min
  have := a.budget_eq
  omega

namespace Certificate
variable {C V T : Type} [DecidableEq C] [DecidableEq V] [Fintype C] [Fintype T]
    {r : V → V → Prop}
variable (P : Certificate C V T r)
def slack (i : C) :=
  (P.cells i).q + 4*(P.cells i).D + (if i ∈ P.W.A.hubs then 2 else 0) - 6

theorem slack_exact (i : C) :
    P.slack i+6=(P.cells i).q+4*(P.cells i).D+(if i ∈ P.W.A.hubs then 2 else 0) := by
  apply Nat.sub_add_cancel
  by_cases u : i ∈ P.W.A.hubs
  · rw [if_pos u]
    have := (P.four i).mp u
    omega
  · rw [if_neg u]
    exact (P.cells i).other (fun a => u ((P.four i).mpr a))

theorem slack_total :
    ∑ i, P.slack i + 6*Fintype.card C =
    (∑ i, (P.cells i).q) + 4*P.defect + P.W.A.hubs.card*2 := by
  have a := sum_congr (s₁:=(univ : Finset C)) rfl (fun i _ => P.slack_exact i)
  have b : (∑ i, if i ∈ P.W.A.hubs then 2 else 0)=P.W.A.hubs.card*2 := by
    rw [← sum_filter]
    simp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,b,sum_const,nsmul_eq_mul,card_univ,
    Nat.cast_id,← mul_sum,mul_comm (Fintype.card C)] at a
  exact a

variable [Nonempty C] {k : ℕ}
theorem optimum_slack (hk : 3 ≤ k) (lo : Lower (OrderStates r) k)
    (size : P.area=sizeFormula k) :
    (∑ i, P.slack i) + (Fintype.card C-(2*P.W.A.hubs.card+1)) = 2*((k-3)%4) ∧
    2*P.W.A.hubs.card+1 ≤ Fintype.card C := by
  have inc := P.interfaces
  have j := inc
  simp_rw [P.ports] at j
  rw [sum_add_distrib,P.ends] at j
  obtain ⟨w,_⟩ := P.W.switch_bound k lo j
  obtain ⟨s,t,z⟩ := P.optimal hk lo size
  have := P.slack_total
  have := P.accounting
  have := P.ends
  have := ceil_formula hk
  omega

theorem regional_limit (hk : 3 ≤ k) (lo : Lower (OrderStates r) k)
    (size : P.area=sizeFormula k) (i : C) :
    (P.cells i).q + 4*(P.cells i).D ≤ 6 + 2*((k-3)%4) := by
  have u : P.slack i ≤ ∑ j, P.slack j :=
    single_le_sum (fun j _ => Nat.zero_le (P.slack j)) (mem_univ i)
  have := P.slack_exact i
  have := (P.optimum_slack hk lo size).1
  omega
end Certificate

namespace Honey.World
variable (D : World) {k : ℕ}
theorem area_limit (hk : 3 ≤ k) (eq : forcing D.A=k) (z : D.A.card=H k) (i : D.Area) :
    (D.figures i).q + 4*(D.figures i).D ≤ 6 + 2*((k-3)%4) ∧
    i.val.card ≤ 25 ∧ (D.sites i).card ≤ 102 := by
  subst k
  letI : Nonempty D.Area := ⟨i⟩
  have a := D.firm (witness_iff D.A)
  have q : 2 ≤ forcing D.A := by omega
  have s := D.separated q a
  have h : 4 < Fintype.card D.Gate := by have := D.gates_lower q a; omega
  have l : (D.figures i).q+4*(D.figures i).D ≤ 6+2*((forcing D.A-3)%4) :=
    (D.certificate s h).regional_limit hk a ((D.explicit_area s h).trans (z.trans (formula _))) i
  have u := (D.figures i).size_limit (by omega)
  have v : i.val.card ≤ 25 := (D.sector i).area.le.trans u
  have m : (D.sites i).card ≤ (verts i.val).card := card_image_le
  have := trios i.val
  have := (D.area_flat i).euler
  exact ⟨l,v,by omega⟩
end Honey.World
end Hex
