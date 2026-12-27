import Patterns.AxisPressureSolution

/-!
# Order propagation for the two tilted rows

All terms are nonnegative. Starting after length zero
ensures that both initial rows are strictly positive.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density Finset

variable {p : ℕ} {t x z : ℝ}

theorem solution_step (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) (c : ℝ) :
    Evolves p z (price p z x) (solution c x) (fun n => geom x * solution c x n) := by
  intro n hn
  dsimp only
  have ht : solution c x (n+1) = solution c x n * (1/x) := by
    rw [solution,solution,pow_succ,div_mul_div_comm,mul_one]
  constructor
  · rw [ht,balance hp hx h hz,sum_solution hn hx h,shift_solution hn hx]
    ring
  rw [ht,← mul_assoc,show geom x * (solution c x n) * (1/x) =
    (geom x * (1/x))*solution c x n by ring]
  have he : geom x * (1/x) = geom x + 1 := by
    have := sub_pos.mpr h
    unfold geom
    field_simp
    <;> ring
  rw [he,add_mul,one_mul]

theorem Evolves.compare {F H G I : ℕ → ℝ} (hf : Evolves p z t F H)
    (hg : Evolves p z t G I) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (ha : ∀ i, 1 ≤ i → i ≤ p+1 → F i ≤ G i ∧ H i ≤ I i) :
    ∀ n, 1 ≤ n → F n ≤ G n ∧ H n ≤ I n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases le_or_gt n (p+1) with h|h
    · exact ha n hn h
    obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
    obtain ⟨hu,hv⟩ := ih j (by omega) (by omega)
    obtain ⟨ha,hb⟩ := hf j (by omega)
    obtain ⟨hc,hd⟩ := hg j (by omega)
    rw [ha,hb,hc,hd]
    refine ⟨add_le_add hu (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) ht),add_le_add hv hu⟩
    · apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact (ih (j-(i+1)) (by omega) (by omega)).1
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ih (j-p) (by omega) (by omega)).2 ht) hz

end Patterns.Weighted.AxisPressure
