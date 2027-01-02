import Mathlib.Data.Nat.Lattice
import SplitHighLift
import SplitHighPendant

/-! The exact fixed-transversal theorem at rank at most three. Both the
upper bound and attainment concern the original hypergraph. There are
no numerical, graph-theoretic or asymptotic hypotheses beyond t and s. -/
namespace Screening.Split
open Finset Screening.Hits Screening.Pairs Screening.Split.Recovery
variable {s t b : ℕ}


/-- The high side also gives a separate statement for graphs with
an upper bound on the weights and a cover of size at most t. -/
theorem capped {α : Type} [Fintype α] [LinearOrder α] {c : ℕ}
    (ht : 3 ≤ t) (hc : 2 ≤ c) (side : 2*c ≤ t+2) : High.Bound α t c := by
  exact High.by_induction High.dual High.leaf ht hc side

/-- The whole range including t=3 and the transition t=2s. -/
theorem full (ht : 3 ≤ t) (hs : 1 ≤ s) :
    (∀ {β : Type} [Fintype β] [LinearOrder β] {F : Fam β} {Q : Finset β},
      Ranked F 3 → Minimum F Q → Q.card=t →
      (unionMin F (t+s)).card ≤ target t s ∧
      ((unionMin F (t+s)).card=target t s ↔ Form F Q s)) ∧
    (∃ (F : Fam (Fin (target t s))) (Q : Finset (Fin (target t s))),
      Ranked F 3 ∧ Minimum F Q ∧ Q.card=t ∧
      (unionMin F (t+s)).card=target t s) :=
  High.all_cases High.leaf High.dual ht hs

/-- Attainable union sizes, over arbitrary finite labelled universes. -/
def sizes (t s : ℕ) : Set ℕ :=
  {n | ∃ (β : Type) (_ : Fintype β) (_ : LinearOrder β) (F : Fam β) (Q : Finset β),
    Ranked F 3 ∧ Minimum F Q ∧ Q.card=t ∧ (unionMin F (t+s)).card=n}

theorem greatest (ht : 3 ≤ t) (hs : 1 ≤ s) :
    IsGreatest (sizes t s) (target t s) := by
  obtain ⟨u,F,Q,r,q,z,y⟩ := full ht hs
  refine ⟨⟨_,inferInstance,inferInstance,F,Q,r,q,z,y⟩,?_⟩
  rintro n ⟨β,fin,ord,G,T,g,a,b,rfl⟩
  exact (u g a b).1

noncomputable def M₃ (K t : ℕ) : ℕ := sSup (sizes t (K-t))

/-- The extremal number equals the maximum of the candidate values.
The maximizing integer in [1,s+1] is unique. -/
theorem formula (ht : 3 ≤ t) (hs : 1 ≤ s) :
    M₃ (t+s) t = target t s ∧
    IsGreatest {n | ∃ b, 1 ≤ b ∧ b ≤ s+1 ∧ n=value t s b} (M₃ (t+s) t) ∧
    (∀ b, 1 ≤ b → b ≤ s+1 →
      (value t s b=M₃ (t+s) t ↔ b=max 1 ((2*s+7-t)/4))) := by
  have eq : M₃ (t+s) t = target t s := by
    rw [M₃,Nat.add_sub_cancel_left]
    exact (greatest ht hs).csSup_eq
  rw [eq]
  obtain ⟨l,u⟩ := best_range ht hs
  refine ⟨rfl,⟨⟨best t s,l,by omega,rfl⟩,?_⟩,?_⟩
  · rintro n ⟨b,p,a,rfl⟩
    exact value_le ht hs p a
  · intro b p a
    change value t s b=target t s ↔ b=best t s
    exact ⟨fun h => of_not_not (fun n => (unique_best ht hs p a n).ne h),
      fun e => by rw [e];rfl⟩

theorem triples_at_three (hs : 1 ≤ s) :
    M₃ (3+s) 3=5*s+10+(3*s*s+3)/4 ∧ best 3 s=s/2+1 :=
  ⟨(formula (by decide : 3 ≤ 3) hs).1.trans (three s),by unfold best;omega⟩

end Screening.Split
