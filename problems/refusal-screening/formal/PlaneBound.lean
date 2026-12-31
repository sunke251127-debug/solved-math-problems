import PlaneLevels

/-! A weighted inequality by removal of a point with the smallest
separator degree. The integral envelope version needs no divisions. -/
namespace Screening.Plane
open Finset
variable {α : Type} {X Y : α → ℚ} {E : Finset α} {t b m M : ℕ}

def Sep (X Y : α → ℚ) (E : Finset α) (b : α → ℕ) :=
  ∀ x ∈ E, ∃ f : α → ℚ, Low X Y (b x) (b x+1) f ∧
    (∀ u ∈ E, u ≠ x → f u = 0) ∧ f x ≠ 0

theorem Sep.down {F : Finset α} {b : α → ℕ} (h : Sep X Y F b) (s : E ⊆ F) :
    Sep X Y E b := by
  intro x m
  obtain ⟨f,l,z,n⟩ := h x (s m)
  exact ⟨f,l,fun u p => z u (s p),n⟩

theorem density (ht : 0<t) (b w : α → ℕ) (c : Clipped X Y E t)
    (sep : Sep X Y E b) (cost : ∀ x ∈ E, w x * capacity t (b x) ≤ M) :
    ∀ m : ℕ, (∀ x ∈ E, m ≤ b x) →
       (∑ x ∈ E, w x) * capacity t m ≤ M * count X Y E t m := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    intro m low
    rcases E.eq_empty_or_nonempty with rfl | ne
    · simp
    obtain ⟨x,xm,mn⟩ := E.exists_min_image b ne
    have s := erase_subset x E
    have ind := ih (E.erase x) (erase_ssubset xm) (c.down s) (sep.down s)
      (fun u h => cost u (s h)) (b x) (fun u h => mn u (s h))
    obtain ⟨f,l,z,n⟩ := sep x xm
    have inc := jumps c s xm l
      (fun u h => z u (mem_erase.mp h).2 (mem_erase.mp h).1) n
    apply descend ht (low x xm)
    calc
      _ = ((∑ u ∈ E.erase x, w u) + w x) * capacity t (b x) := by
          rw [sum_erase_add _ w xm]
      _ ≤ M * count X Y (E.erase x) t (b x) + M := by
          rw [add_mul]
          exact Nat.add_le_add ind (cost x xm)
      _ = M * (count X Y (E.erase x) t (b x)+1) := by rw [mul_add,mul_one]
      _ ≤ _ := Nat.mul_le_mul_left M inc

theorem integral (ht : 0<t) (b w : α → ℕ) (c : Clipped X Y E t)
    (sep : Sep X Y E b) (cost : ∀ x ∈ E, w x * capacity t (b x) ≤ M) :
    (∑ x ∈ E, w x) ≤ M := by
  apply Nat.le_of_mul_le_mul_right _ (capacity_pos ht 0)
  exact (density ht b w c sep cost 0 (fun _ _ => Nat.zero_le _)).trans
    (Nat.mul_le_mul_left M count_bound)

/-- Plane interpolation with nonuniform separator degrees. -/
theorem inverse_sum (ht : 0<t) (b : α → ℕ) (c : Clipped X Y E t)
    (sep : Sep X Y E b) :
    (∑ x ∈ E, (1 : ℚ) / (capacity t (b x) : ℚ)) ≤ 1 := by
  classical
  let d := fun x => capacity t (b x)
  let K := ∏ x ∈ E, d x
  let w := fun x => ∏ u ∈ E.erase x, d u
  have pos (x : α) : 0 < d x := capacity_pos ht _
  have pk : 0 < K := by
    have aux (S : Finset α) : 0 < ∏ x ∈ S, d x := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S h ih =>
        rw [prod_insert h]
        exact Nat.mul_pos (pos x) ih
    exact aux E
  have cost (x : α) (xm : x ∈ E) : w x * d x = K := prod_erase_mul _ d xm
  have ineq := integral ht b w c sep (M:=K) (fun x xm => (cost x xm).le)
  have kp : (0 : ℚ) < K := by exact_mod_cast pk
  apply (mul_le_mul_iff_left₀ kp).mp
  rw [one_mul, sum_mul]
  calc
    _ = ∑ x ∈ E, (w x : ℚ) := by
        apply sum_congr rfl
        intro x xm
        have dx : (0 : ℚ) < (d x : ℚ) := by exact_mod_cast pos x
        change 1 / (d x : ℚ) * (K : ℚ) = (w x : ℚ)
        rw [← cost x xm,Nat.cast_mul]
        field_simp
    _ ≤ _ := by exact_mod_cast ineq

theorem capacity_step (t b : ℕ) :
    capacity t (b+1) = capacity t b + width t (b+1) := sum_range_succ _ _

theorem capacity_mono (t : ℕ) (i : m ≤ b) : capacity t m ≤ capacity t b := by
  induction b, i using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [capacity_step];omega

theorem triangle (ht : b+1≤t) :
    2 * capacity t b = (b+1)*(b+2) := by
  induction b with
  | zero => simp [capacity,width,min_eq_left ht]
  | succ b ih =>
    rw [capacity_step]
    have w : width t (b+1) = b+2 := min_eq_left ht
    rw [w]
    nlinarith [ih (by omega)]

theorem capacity_formula (ht : 0<t) (lim : t≤b+1) :
    2*capacity t b + t*t = t*(2*b+3) := by
  induction b with
  | zero =>
    have et : t=1 := by omega
    subst t
    decide
  | succ b ih =>
    by_cases l : t≤b+1
    · rw [capacity_step,show width t (b+1)=t from min_eq_right (by omega)]
      nlinarith [ih l]
    · have eq : t=b+1+1 := by omega
      subst t
      nlinarith [triangle (b:=b+1) (t:=b+1+1) le_rfl]

end Screening.Plane
