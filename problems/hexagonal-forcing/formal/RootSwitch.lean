import RankMarks
/-! Sharper simultaneous-switch bound. Every hub away from the root
needs one mark even if it is available for a switch. -/
namespace Hex.Boards
open Finset
open scoped Classical
variable {C V : Type} [DecidableEq C] [DecidableEq V]
variable {r : V → V → Prop} (W : Boards C V r)

theorem less_charge (L : Allocation W.A.src W.A.S W.A.hubs)
    (R : Allocation W.B.src W.B.S W.B.hubs) (i o : C)
    (e : i ∈ W.A.hubs → i ≠ o → 0 < L.marks i+R.marks i) :
    (if i ∈ W.A.hubs then 2 else 0) ≤ L.marks i+R.marks i+
      (if i ∈ W.A.targets L then 1 else 0)+(if i ∈ W.B.targets R then 1 else 0)+
      (if i=o ∧ o ∈ W.A.hubs then 1 else 0) := by
  have b := W.local_budget L R i
  by_cases m : i ∈ W.A.hubs
  · by_cases d : i=o
    · subst i
      simp only [m,if_true, and_self] at b ⊢
      split_ifs at * <;> omega
    have := e m d
    split_ifs at * <;> omega
  · simp [m]

variable [Fintype C] [Nonempty C]
theorem ranked (k : ℕ) (h : Lower (OrderStates r) k)
    (incidence : (∑ i, (W.A.src i).card) + (∑ i, (W.B.src i).card) + 1 =
       W.A.S.card + W.B.S.card + Fintype.card C)
    (o : C) (d : C → ℕ) (pref : Favours W.A.hubs d)
    (parent : ∀ i ∈ W.A.hubs, i ≠ o → ∃ j, d j < d i ∧
      ((∃ v ∈ W.A.src i, v ∈ W.A.src j) ∨ (∃ v ∈ W.B.src i, v ∈ W.B.src j))) :
    2*W.A.hubs.card+1+4*k ≤ Fintype.card C+2*(W.A.S.card+W.B.S.card)+
      (if o ∈ W.A.hubs then 1 else 0) := by
  obtain ⟨L,p⟩ := lowest W.A.src _ _ W.allS pref
  have pref' : Favours W.B.hubs d := W.eqF ▸ pref
  obtain ⟨R,q⟩ := lowest W.B.src _ _ W.allT pref'
  have e (i) (m : i ∈ W.A.hubs) (n : i ≠ o) : 0 < L.marks i+R.marks i := by
    obtain ⟨j,b,⟨v,u,t⟩|⟨v,u,t⟩⟩ := parent i m n
    · have z := p j v t (W.A.ssub _ u)
      have a : ¬ L.unmarked i := fun w => not_lt.mpr z (by rwa [w v u])
      have := (L.pos W.A.ssub a).1
      omega
    · have z := q j v t (W.B.ssub _ u)
      have a : ¬ R.unmarked i := fun w => not_lt.mpr z (by rwa [w v u])
      have := (R.pos W.B.ssub a).1
      omega
  have v := sum_le_sum (s:=univ) fun i _ => W.less_charge L R i o (e i)
  have h1 := Panel.apply_switch (W.A.valid_targets L) h
  have h2 := Panel.apply_switch (W.B.valid_targets R) (lower_dual h)
  have h3 := L.total W.A.ssub
  have h4 := R.total W.B.ssub
  have z (X : Finset C) (t : ℕ) : (∑ i, if i ∈ X then t else 0)=X.card*t := by
    rw [← sum_filter]
    simp
  have u : (∑ i : C, if i=o ∧ o ∈ W.A.hubs then 1 else 0) =
      if o ∈ W.A.hubs then 1 else 0 := by
    by_cases g : o ∈ W.A.hubs <;> simp [g]
  rw [z,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,z,z,u] at v
  omega
end Hex.Boards
