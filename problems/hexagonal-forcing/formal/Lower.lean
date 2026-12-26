import Mathlib.Algebra.BigOperators.Ring.Finset
import Geometry
import BothSides
import Matching
import Collapse
/-!
The lower bound given a geometric decomposition. The certificate has a
local shape at each region and boundary counts at each terminal, a rooted
incidence tree, and local order constraints. There is no field for a global
estimate on the forcing number or for a formula for the minimum.
-/
namespace Hex
open Finset

def sizeFormula (k : ℕ) : ℕ :=
  if k=0 then 0 else if k=1 then 1 else if k=2 then 13 else (35*k-14)/4

theorem ceil_formula {k : ℕ} (hk : 3 ≤ k) :
    sizeFormula k = (35*k-14)/4 ∧
    35*k ≤ 4*sizeFormula k+17 ∧ 4*sizeFormula k+17 < 35*k+4 := by
  unfold sizeFormula
  split_ifs <;> omega

theorem period {k : ℕ} (hk : 3 ≤ k) : sizeFormula (k+4) = sizeFormula k + 35 := by
  have a := ceil_formula hk
  have b := ceil_formula (show 3 ≤ k+4 by omega)
  omega

variable {C V T : Type} [DecidableEq C] [DecidableEq V] [Fintype C] [Fintype T]
variable {r : V → V → Prop}

structure Certificate (C V T : Type) [DecidableEq V] [Fintype C] [Fintype T]
    (r : V → V → Prop) where
  W : Boards C V r
  cells : C → Region
  caps : T → Terminal
  ends : Fintype.card T = W.A.S.card+W.B.S.card
  ports : ∀ i, (cells i).q = (W.A.src i).card + (W.B.src i).card
  four : ∀ i, i ∈ W.A.hubs ↔ (cells i).q=4 ∧ (cells i).D=0
  interfaces : (∑ i, (cells i).q)+1 = Fintype.card T+Fintype.card C
  endCount : (∑ j, (caps j).r) = ∑ i, (cells i).q
  contacts : (∑ j, (caps j).d) = ∑ i, ((cells i).x + 2*(cells i).y)

namespace Certificate
variable (P : Certificate C V T r)
def area := (∑ j, (P.caps j).b) + ∑ i, ((P.cells i).x+(P.cells i).y+(P.cells i).z)
def surplus := ∑ j, ((P.caps j).b - ((P.caps j).d+(P.caps j).r))
def defect := ∑ i, (P.cells i).D

omit [DecidableEq C] in
theorem accounting :
    2*P.area + 9 + Fintype.card C =
    9*Fintype.card T + P.defect + 2*P.surplus := by
  have terminals (t : T) :
      (P.caps t).b = ((P.caps t).b - ((P.caps t).d+(P.caps t).r)) +
      (P.caps t).d + (P.caps t).r := by
    have := terminal_bound (P.caps t)
    omega
  have ht := sum_congr (s₁:=(univ : Finset T)) rfl (fun i _ => terminals i)
  rw [sum_add_distrib,sum_add_distrib,P.contacts,P.endCount] at ht
  have he := sum_congr (s₁:=(univ : Finset C)) rfl (fun i _ => (P.cells i).budget_eq)
  simp only [sum_add_distrib, ← mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at he
  have hi := P.interfaces
  unfold area surplus defect
  simp only [sum_add_distrib,← mul_sum] at ht ⊢
  omega

theorem sum_cost :
    6*Fintype.card C ≤ (∑ i, (P.cells i).q) + 4*P.defect + P.W.A.hubs.card*2 := by
  have point (i : C) :
      6 ≤ (P.cells i).q+4*(P.cells i).D+(if i ∈ P.W.A.hubs then 2 else 0) := by
    by_cases h : i ∈ P.W.A.hubs
    · rw [if_pos h]
      have := (P.four i).mp h
      omega
    · rw [if_neg h,add_zero]
      exact (P.cells i).other (fun g => h ((P.four i).mpr g))
  have h := sum_le_sum (s:=(univ : Finset C)) (fun i _ => point i)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter] at h
  have h2 : univ.filter (fun i : C => i ∈ P.W.A.hubs) = P.W.A.hubs := by ext;simp
  rw [h2,sum_const,nsmul_eq_mul] at h
  simp only [Nat.cast_id] at h
  unfold defect
  omega

variable [Nonempty C]
theorem strong {k : ℕ} (hk : Lower (OrderStates r) k) :
    2*k ≤ Fintype.card T ∧
    70*k + 31*(Fintype.card T-2*k) + 8*P.surplus ≤ 8*P.area+34 := by
  have hi := P.interfaces
  have inc := P.interfaces
  simp_rw [P.ports] at inc
  rw [sum_add_distrib,P.ends] at inc
  obtain ⟨a,b⟩ := P.W.switch_bound k hk inc
  rw [← P.ends] at a b
  have := P.accounting
  have := P.sum_cost
  omega

theorem lower {k : ℕ} (hk : 3 ≤ k) (lo : Lower (OrderStates r) k) :
    sizeFormula k ≤ P.area := by
  have := P.strong lo
  have := ceil_formula hk
  omega

theorem optimal {k : ℕ} (hk : 3 ≤ k) (lo : Lower (OrderStates r) k)
    (h : P.area = sizeFormula k) :
    P.W.A.S.card = k ∧ P.W.B.S.card = k ∧ P.surplus = 0 := by
  have a := @Panel.apply_switch V C _ r P.W.A ∅
    ⟨empty_subset _,by simp,by simp⟩ k lo
  have b := @Panel.apply_switch V C _ (fun x y => r y x) P.W.B ∅
    ⟨empty_subset _,by simp,by simp⟩ k (lower_dual lo)
  have := P.strong lo
  have := P.ends
  have := ceil_formula hk
  omega
end Certificate
end Hex
