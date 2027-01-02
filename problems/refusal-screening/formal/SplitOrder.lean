import SplitEvents

/-! A finite rational averaging operator for the order after the first
cover point. The set R contains the remaining half-rate points until the
first of them arrives. It is empty after the switch to uniform sampling. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}

abbrev Reading (α : Type) := (α → ℕ) → ℚ

def front (x : α) (o : α → ℕ) (y : α) := if y=x then 0 else o y+1

def rate (R : Finset α) (x : α) : ℚ := if x ∈ R then 1/2 else 1
def step (R : Finset α) (x : α) := if x ∈ R then ∅ else R
def size (R S : Finset α) : ℚ := ∑ x ∈ S, rate R x

def avg (R S : Finset α) (f : Reading α) : ℚ :=
  if S.Nonempty then
    (∑ x ∈ S, if x ∈ S then rate R x * avg (step R x) (S.erase x)
      (fun o => f (front x o)) else 0) / size R S
  else f (fun _ => 0)
termination_by S.card
decreasing_by
  exact card_erase_lt_of_mem (by assumption)

theorem rate_pos (R : Finset α) (x : α) : 0 < rate R x := by
  unfold rate
  split <;> norm_num

theorem size_pos (R : Finset α) (h : S.Nonempty) : 0 < size R S :=
  sum_pos (fun x _ => rate_pos R x) h

theorem size_formula (h : R ⊆ S) : size R S = (S.card:ℚ)-R.card/2 := by
  unfold size
  rw [← sum_sdiff h]
  have a : ∑ x ∈ R, rate R x = ∑ _x ∈ R, (1:ℚ)/2 :=
    sum_congr rfl fun x m => by simp [rate,m]
  have b : ∑ x ∈ S \ R, rate R x = ∑ _x ∈ S \ R, (1:ℚ) :=
    sum_congr rfl fun x m => by simp [rate,(mem_sdiff.mp m).2]
  have c : ((S \ R).card:ℚ) + R.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card h
  rw [a,b,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith

theorem average (R : Finset α) (f : Reading α) (h : S.Nonempty) :
    size R S * avg R S f =
      ∑ x ∈ S, rate R x * avg (step R x) (S.erase x) (fun o => f (front x o)) := by
  rw [avg,if_pos h,mul_div_cancel₀ _ (size_pos R h).ne']
  exact sum_congr rfl fun x m => if_pos m

theorem constant (R S : Finset α) (q : ℚ) : avg R S (fun _ => q) = q := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    by_cases n : S.Nonempty
    · apply mul_left_cancel₀ (size_pos R n).ne'
      rw [average _ _ n,show size R S = ∑ x ∈ S, rate R x from rfl,sum_mul]
      apply sum_congr rfl
      intro x m
      rw [ih (S.erase x) (erase_ssubset m)]
    · rw [avg,if_neg n]

theorem mono (R S : Finset α) {f g : Reading α} (h : ∀ o, f o ≤ g o) :
    avg R S f ≤ avg R S g := by
  induction S using Finset.strongInductionOn generalizing R f g with
  | _ S ih =>
    by_cases n : S.Nonempty
    · apply le_of_mul_le_mul_left _ (size_pos R n)
      rw [average _ _ n,average _ _ n]
      apply sum_le_sum
      intro x m
      apply mul_le_mul_of_nonneg_left _ (rate_pos R x).le
      exact ih _ (erase_ssubset m) _ (fun o => h (front x o))
    · rw [avg,if_neg n,avg,if_neg n]
      exact h _

theorem integrate {ι : Type} (R S : Finset α) (I : Finset ι) (f : ι → Reading α) :
    avg R S (fun o => ∑ i ∈ I, f i o) = ∑ i ∈ I, avg R S (f i) := by
  induction S using Finset.strongInductionOn generalizing R f with
  | _ S ih =>
    by_cases n : S.Nonempty
    · apply mul_left_cancel₀ (size_pos R n).ne'
      rw [average _ _ n,mul_sum]
      simp_rw [average R _ n]
      rw [sum_comm (s:=I)]
      refine sum_congr rfl fun x m => ?_
      rw [← mul_sum]
      exact congrArg (fun z => rate R x * z)
        (ih _ (erase_ssubset m) _ (fun i o => f i (front x o)))
    · rw [avg,if_neg n]
      exact sum_congr rfl fun _ _ => by rw [avg,if_neg n]

end Screening.Split.Ordering
