import Order
/-! Numeric lower bound on all one-list labelings passing every ordered triple.
B = not certified through the tail, H = fully certified. The r mandatory core
probes are additive and are treated separately by the paper. -/
namespace Screening.Order
open Finset
noncomputable section
open Classical

def FullRule (B H : Rel) : Prop :=
  (∀ i j, H i j → ¬ B i j) ∧
  (∀ i j k, B i j → B i k → j<k → H j k)

variable {B H : Rel}
theorem twice_choose (n : ℕ) : 2 * n.choose 2 + n = n*n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith

theorem cliquePairs (S : Finset ℕ) :
    edges (· < ·) S = S.card.choose 2 := by
  let u := val (· < ·)
  have e : ∀ i j, u i j + u j i + (if i=j then 1 else 0) = 1 := by
    intro i j
    rcases lt_trichotomy i j with l|eq|l
    · simp [u,val,l,l.ne,not_lt.mpr l.le]
    · simp [u,val,eq]
    · simp [u,val,l,Ne.symm l.ne,not_lt.mpr l.le]
  have h : (∑ i ∈ S, ∑ j ∈ S, (u i j + u j i + (if i=j then 1 else 0))) = S.card * S.card := by
    simp [e]
  have one : (∑ i ∈ S, ∑ j ∈ S, if i=j then (1:ℕ) else 0) = S.card := by
    simp
  simp only [sum_add_distrib] at h
  rw [one,show (∑ i ∈ S, ∑ j ∈ S, u j i) = ∑ i ∈ S, ∑ j ∈ S, u i j by rw [sum_comm]] at h
  change (∑ i ∈ S, ∑ j ∈ S, u i j) = S.card.choose 2
  have := twice_choose S.card
  omega

theorem full_count (S : Finset ℕ) (rule : FullRule B H) (i : ℕ) :
    (out B S i).choose 2 ≤ edges H S := by
  let Q := S.filter (B i)
  have sub : Q ⊆ S := filter_subset _ _
  rw [co,←cliquePairs]
  calc
    _ ≤ ∑ j ∈ Q, ∑ k ∈ Q, val H j k := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro k hk
      by_cases h : j<k
      · have hh := rule.2 i j k (mem_filter.mp hj).2 (mem_filter.mp hk).2 h
        simp [val,hh,h]
      · simp [val,h]
    _ ≤ ∑ j ∈ Q, out H S j := by
      apply sum_le_sum
      intro j _
      exact sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ ≤ edges H S := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)

theorem bound (S : Finset ℕ) (ne : S.Nonempty) (up : asc B)
    (rule : FullRule B H) (t : ℕ) :
    ∃ a b : ℕ, a+b=S.card ∧
      t * a.choose 2 + (t+1) * b.choose 2 ≤
      t * (S.card.choose 2 - edges B S) + edges H S := by
  obtain ⟨v,_,mx⟩ := S.exists_max_image (out B S) ne
  have tf : tri B := by
    intro x i j hx hy h
    exact rule.1 i j (rule.2 x i j hx hy (up i j h)) h
  obtain ⟨a,b,ha,hb,he⟩ := extremal up tf S (out B S v) mx
  have full := (Nat.choose_le_choose 2 hb).trans (full_count S rule v)
  have split : S.card.choose 2 = a.choose 2 + b.choose 2 + a*b := by
    rw [←ha]
    nlinarith [twice_choose a,twice_choose b,twice_choose (a+b)]
  have small : a.choose 2 + b.choose 2 ≤ S.card.choose 2 - edges B S := by omega
  refine ⟨a,b,ha,?_⟩
  have c := Nat.add_le_add (Nat.mul_le_mul_left t small) full
  rw [Nat.mul_add] at c
  rw [Nat.add_mul,one_mul]
  omega
end
end Screening.Order
