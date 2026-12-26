import Marking

namespace Hex
open Finset
variable {C V : Type} [DecidableEq C] [DecidableEq V]
variable {r : V → V → Prop}

structure Boards (C V : Type) [DecidableEq V] (r : V → V → Prop) where
  A : Panel C V r
  B : Panel C V (fun x y => r y x)
  dualS : A.src=B.snk
  dualT : A.snk=B.src
  eqF : A.hubs=B.hubs
  allS : ∀ v ∈ A.S, ∃ i, v ∈ A.src i
  allT : ∀ v ∈ B.S, ∃ i, v ∈ B.src i
  active : ∀ i ∈ A.hubs, (∃ v ∈ A.src i, Shares A.src v) ∨
    (∃ v ∈ B.src i, Shares B.src v)
namespace Boards
variable (W : Boards C V r)

theorem local_budget (L : Allocation W.A.src W.A.S W.A.hubs)
    (R : Allocation W.B.src W.B.S W.B.hubs) (i : C) :
    (if i ∈ W.A.hubs then 2 else 0) ≤ L.marks i + R.marks i +
      (if i ∈ W.A.targets L then 2 else 0) + (if i ∈ W.B.targets R then 2 else 0) := by
  by_cases a : i ∈ W.A.hubs
  · have b : i ∈ W.B.hubs := W.eqF ▸ a
    rw [if_pos a]
    by_cases t : i ∈ W.A.targets L
    · simp only [if_pos t];omega
    by_cases u : i ∈ W.B.targets R
    · simp only [if_pos u];omega
    have nn (hl : L.unmarked i) (sh : ∃ v ∈ W.B.src i, Shares W.B.src v) : False :=
      t ((W.A.mem_targets L i).mpr ⟨a,hl,by rw [W.dualT];exact sh⟩)
    have mm (hr : R.unmarked i) (sh : ∃ v ∈ W.A.src i, Shares W.A.src v) : False :=
      u ((W.B.mem_targets R i).mpr ⟨b,hr,by rw [← W.dualS];exact sh⟩)
    by_cases l : L.unmarked i
    · by_cases e : R.unmarked i
      · exact ((W.active i a).elim (mm e) (nn l)).elim
      · exact (nn l (R.pos W.B.ssub e).2).elim
    · by_cases e : R.unmarked i
      · exact (mm e (L.pos W.A.ssub l).2).elim
      have := (L.pos W.A.ssub l).1
      have := (R.pos W.B.ssub e).1
      omega
  · simp [a]

variable [Fintype C] [Nonempty C]
theorem switch_bound (k : ℕ) (h : Lower (OrderStates r) k)
    (incidence : (∑ i, (W.A.src i).card) + (∑ i, (W.B.src i).card) + 1 =
       W.A.S.card + W.B.S.card + Fintype.card C) :
    2*W.A.hubs.card+1+8*k ≤ Fintype.card C+4*(W.A.S.card+W.B.S.card) ∧
    2*k ≤ W.A.S.card+W.B.S.card := by
  obtain ⟨L⟩ := allocate W.A.src W.A.S W.A.hubs W.allS
  obtain ⟨R⟩ := allocate W.B.src W.B.S W.B.hubs W.allT
  have h1 := Panel.apply_switch (W.A.valid_targets L) h
  have h2 := Panel.apply_switch (W.B.valid_targets R) (lower_dual h)
  have h3 := L.total W.A.ssub
  have h4 := R.total W.B.ssub
  have h5 := sum_le_sum (s:=(univ : Finset C)) fun i _ => W.local_budget L R i
  have sum2 (X : Finset C) : (∑ i, if i ∈ X then 2 else 0) = X.card * 2 := by
    rw [← sum_filter]
    simp
  rw [sum2,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum2,sum2] at h5
  omega
end Boards
end Hex
