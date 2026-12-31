import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extremal calculation for the one-round certificate. A relation B, supported on
strictly increasing pairs, represents bridges without a tail certificate. -/
namespace Screening.Order
open Finset
open scoped BigOperators
abbrev Rel := ℕ → ℕ → Prop
noncomputable section
open Classical

def val (B : Rel) (i j : ℕ) : ℕ := if B i j then 1 else 0
def out (B : Rel) (S : Finset ℕ) (i : ℕ) := ∑ j ∈ S, val B i j
def edges (B : Rel) (S : Finset ℕ) := ∑ i ∈ S, out B S i
def adj (B : Rel) (i j : ℕ) := B i j ∨ B j i
def nbr (B : Rel) (S : Finset ℕ) (i : ℕ) := S.filter (adj B i)
def asc (B : Rel) := ∀ i j, B i j → i<j
def tri (B : Rel) := ∀ x i j, B x i → B x j → ¬ B i j
variable {B : Rel} {S : Finset ℕ}

theorem co (B : Rel) (S : Finset ℕ) (i : ℕ) :
    out B S i = (S.filter (B i)).card := by
  simp [out,val]

theorem ni (up : asc B) (tf : tri B) {v i j}
    (hi : adj B v i) (hj : adj B v j) : ¬ B i j := by
  intro h
  rcases hi with a|a <;> rcases hj with b|b
  · exact tf _ _ _ a b h
  · have := up _ _ a
    have := up _ _ b
    have := up _ _ h
    omega
  · exact tf _ _ _ a h b
  · exact tf _ _ _ h a b

theorem degree (up : asc B) (S : Finset ℕ) (i : ℕ) :
    (nbr B S i).card = ∑ j ∈ S, (val B i j + val B j i) := by
  unfold nbr
  rw [←co (adj B) S i]
  apply sum_congr rfl
  intro j _
  by_cases h : B i j
  · have ne : ¬ B j i := by
      intro g
      exact (up i j h).asymm (up j i g)
    simp [val,adj,h,ne]
  · simp [val,adj,h]

theorem cut (up : asc B) (tf : tri B) (S : Finset ℕ) (v : ℕ) :
    edges B S ≤ ∑ i ∈ S \ nbr B S v, (nbr B S i).card := by
  let N := nbr B S v
  let w : ℕ → ℕ → ℕ := fun i j => if i ∈ N then 0 else val B i j
  have bound : edges B S ≤ ∑ i ∈ S, ∑ j ∈ S, (w i j + (if j ∈ N then 0 else val B i j)) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    by_cases ai : i ∈ N
    · by_cases aj : j ∈ N
      · have h := ni up tf (mem_filter.mp ai).2 (mem_filter.mp aj).2
        simp [val,h]
      · simp [w,ai,aj]
    · simp [w,ai]
  have hsum : (∑ i ∈ S, ∑ j ∈ S, (w i j + (if j ∈ N then 0 else val B i j))) =
      ∑ i ∈ S, ∑ j ∈ S, (w i j + (if i ∈ N then 0 else val B j i)) := by
    simp only [sum_add_distrib]
    congr 1
    rw [sum_comm]
  rw [hsum] at bound
  have sd : S \ nbr B S v = S.filter (fun i => i ∉ N) := by ext; simp [N]
  rw [sd, sum_filter]
  convert bound using 1
  apply sum_congr rfl
  intro i hi
  by_cases h : i ∈ N
  · simp [h,w]
  · simp [h,w,degree up]

theorem extremal (up : asc B) (tf : tri B) (S : Finset ℕ) (q : ℕ)
    (mx : ∀ i ∈ S, out B S i ≤ q) :
    ∃ a b : ℕ, a+b=S.card ∧ b≤q ∧ edges B S ≤ a*b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨0,0,by simp,by simp,by simp [edges]⟩
    obtain ⟨v,_,mv⟩ := S.exists_max_image (fun i => (nbr B S i).card) ne
    let A := S \ nbr B S v
    let D := (nbr B S v).card
    have card : A.card + D = S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have hb : edges B S ≤ A.card * D := by
      apply (cut up tf S v).trans
      calc
        _ ≤ ∑ _i ∈ A, D := sum_le_sum (fun i hi => mv i (mem_sdiff.mp hi).1)
        _ = A.card * D := by simp
    by_cases sm : D ≤ q
    · exact ⟨A.card,D,card,sm,hb⟩
    by_cases sl : A.card ≤ q
    · exact ⟨D,A.card,by omega,sl,by rw [mul_comm]; exact hb⟩
    let c := S.min' ne
    have cm : c ∈ S := S.min'_mem ne
    have first : ∀ i ∈ S, val B i c = 0 := by
      intro i hi
      have neg : ¬ B i c := fun h => (not_lt_of_ge (S.min'_le i hi)) (up _ _ h)
      simp [val,neg]
    have same : ∀ i ∈ S, out B (S.erase c) i = out B S i := by
      intro i hi
      unfold out
      rw [← add_zero (∑ j ∈ S.erase c, val B i j), ← first i hi, sum_erase_add _ _ cm]
    obtain ⟨a,b,sz,bq,he⟩ := ih (S.erase c) (erase_ssubset cm) (by
      intro i hi
      have h := (mem_erase.mp hi).2
      rw [same i h]
      exact mx i h)
    have bigger : q ≤ a := by rw [card_erase_of_mem cm] at sz; omega
    have decomp : edges B S = edges B (S.erase c) + out B S c := by
      unfold edges
      rw [← sum_erase_add _ _ cm]
      congr 1
      exact sum_congr rfl fun i hi => (same i (mem_erase.mp hi).2).symm
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le bigger
    have cs : a+b+1=S.card := by
      rw [card_erase_of_mem cm] at sz
      omega
    refine ⟨u+b+1,q,by omega,le_rfl,?_⟩
    have hc := mx c cm
    rw [decomp]
    nlinarith [Nat.mul_le_mul_left u bq,congrArg (fun z => z*b) hu]

end
end Screening.Order
