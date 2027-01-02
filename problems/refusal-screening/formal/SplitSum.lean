import SplitReduce
import SplitOpt

/-! Exact incidence accounting. With no isolated vertices in the specified
cover, half of each internal deficit and all exterior deficits are paid
once. The final bound below is conditional on the probability-mass and
summed local inequalities, with no assumption of a per-edge inequality. -/
namespace Screening.Split
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {E : Fam α} {T : Finset α}

def incident (E : Fam α) (x : α) := E.filter (fun e => x ∈ e)

def charge (T e : Finset α) (x : α) : ℚ :=
  if x ∈ T then if e ⊆ T then 1 else 0 else 2

def allot (T : Finset α) (x : α) : ℚ :=
  if x ∈ T then (T.card:ℚ)-1 else 2*T.card

def need (E : Fam α) (T : Finset α) (x : α) : ℚ :=
  (allot T x - ∑ e ∈ incident E x, charge T e x) / (incident E x).card

theorem incidence_swap (E : Fam α) (f : Finset α → α → ℚ) :
    (∑ x ∈ supp E, ∑ e ∈ incident E x, f e x) = ∑ e ∈ E, ∑ x ∈ e, f e x := by
  simp_rw [incident, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e m => ?_
  have eq : (supp E).filter (fun x => x ∈ e) = e := by
    ext x
    rw [mem_filter]
    exact ⟨fun q => q.2,fun q => ⟨mem_biUnion.mpr ⟨e,m,q⟩,q⟩⟩
  rw [← sum_filter,eq]

theorem charge_two (c : PairCover E T) {e : Finset α} (p : e ∈ E) :
    (∑ x ∈ e, charge T e x) = 2 := by
  obtain ⟨sz,y,ym,ye⟩ := c _ p
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp sz
  have sub : ({u,v} : Finset α) ⊆ T ↔ u ∈ T ∧ v ∈ T := by
    constructor
    · intro h
      exact ⟨h (by simp),h (by simp)⟩
    · rintro ⟨a,b⟩ x m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl | rfl <;> assumption
  rw [sum_insert (by simpa using ne), sum_singleton]
  have inside : u ∈ T ∨ v ∈ T := by
    simp only [mem_insert,mem_singleton] at ye
    rcases ye with rfl | rfl
    · exact .inl ym
    · exact .inr ym
  by_cases a : u ∈ T <;> by_cases b : v ∈ T <;>
    norm_num [charge,sub,a,b] at *

theorem sum_allot (sub : T ⊆ supp E) :
    (∑ x ∈ supp E, allot T x) =
    (T.card:ℚ)*(T.card-1) + 2*T.card*(supp E \ T).card := by
  rw [← sum_sdiff sub]
  have i : (∑ x ∈ T, allot T x) = ∑ _x ∈ T, ((T.card:ℚ)-1) :=
    sum_congr rfl fun x m => by simp [allot,m]
  have o : (∑ x ∈ supp E \ T, allot T x) = ∑ _x ∈ supp E \ T, 2*(T.card:ℚ) :=
    sum_congr rfl fun x m => by simp [allot,(mem_sdiff.mp m).2]
  rw [i,o,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring

theorem accounting (c : PairCover E T) (sub : T ⊆ supp E) :
    (∑ e ∈ E, ∑ x ∈ e, need E T x) =
      (T.card:ℚ)*(T.card-1)+2*T.card*(supp E \ T).card - 2*E.card := by
  have charge_sum : (∑ x ∈ supp E, ∑ e ∈ incident E x, charge T e x) = 2*E.card := by
    rw [incidence_swap]
    calc
      _ = ∑ _e ∈ E, (2:ℚ) := sum_congr rfl fun _ m => charge_two c m
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [← incidence_swap E (fun _ x => need E T x), ← sum_allot sub, ← charge_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun x m => ?_
  obtain ⟨e,p,u⟩ := mem_biUnion.mp m
  have pos : 0 < (incident E x).card := card_pos.mpr ⟨e,mem_filter.mpr ⟨p,u⟩⟩
  have nz : ((incident E x).card:ℚ) ≠ 0 := by positivity
  rw [sum_const,nsmul_eq_mul]
  unfold need
  field_simp

def margin (E : Fam α) (T : Finset α) (m : Finset α → ℕ)
    (R : ℕ) (p : Finset α → ℚ) (e : Finset α) : ℚ :=
  T.card*((2*(R:ℚ)-T.card-1)*p e-2*m e)-2-∑ x ∈ e, need E T x

theorem balance (c : PairCover E T) (sub : T ⊆ supp E)
    (m : Finset α → ℕ) (R : ℕ) (p : Finset α → ℚ) :
    (∑ e ∈ E, margin E T m R p e) =
      (T.card:ℚ)*(2*(R:ℚ)-T.card-1)*((∑ e ∈ E, p e)-1)
       +2*T.card*((R:ℚ)-Score E T m) := by
  unfold margin Score
  rw [sum_sub_distrib,accounting c sub,sum_sub_distrib,← mul_sum,
    sum_sub_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul]
  push_cast
  ring

theorem finish (c : PairCover E T) (sub : T ⊆ supp E) (ht : 0 < T.card)
    (m : Finset α → ℕ) (R : ℕ) (top : T.card+1 ≤ 2*R)
    (p : Finset α → ℚ) (prob : (∑ e ∈ E, p e) ≤ 1)
    (local_sum : 0 ≤ ∑ e ∈ E, margin E T m R p e) :
    Score E T m ≤ R ∧ (R = Score E T m → (∑ e ∈ E, margin E T m R p e) = 0) := by
  have a : (T.card:ℚ)+1 ≤ 2*R := by exact_mod_cast top
  have b : (T.card:ℚ)*(2*(R:ℚ)-T.card-1)*((∑ e ∈ E, p e)-1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (by linarith))
      (sub_nonpos.mpr prob)
  have bound : (∑ e ∈ E, margin E T m R p e) ≤ 2*T.card*((R:ℚ)-Score E T m) := by
    rw [balance c sub]
    exact add_le_of_nonpos_left b
  constructor
  · have h := nonneg_of_mul_nonneg_right (local_sum.trans bound)
      (show (0:ℚ) < 2*T.card by positivity)
    exact_mod_cast sub_nonneg.mp h
  · intro eq
    rw [eq,sub_self,mul_zero] at bound
    exact le_antisymm (by simpa only [eq] using bound) local_sum

end Screening.Split
