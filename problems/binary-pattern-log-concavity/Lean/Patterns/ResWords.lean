import Patterns.ResNewton
import Patterns.ResAlternation

/-! Return to the two directions with distinct starting bits. The weight is two
and the extra pattern length is three. The zero column keeps its length guard. -/

noncomputable section
namespace Patterns.Weighted.Family
open EdgePath.Law

variable {Z : ℝ} (w : Family Z)

private theorem balanced_shape (hb : w.balanced) (hp : w.a+w.b=1) :
    w.z=2 ∧ w.offset=1 ∧ w.model.boundary=1 ∧ w.model.degreeShift=0 ∧
      w.model.rowShift ≤ 1 := by
  have h : (w.a:ℝ)+w.b=1 := by exact_mod_cast hp
  have hz : w.z=2 := by rw [hb.2, h]; norm_num
  refine ⟨hz, by simp [offset,hb.1], by simp [model,hb.1], ?_, ?_⟩
  · have hu := hb.1
    cases hx : w.base <;> cases hy : w.start <;> simp [hx, hy, model] at hu ⊢
  · simp only [model]; split <;> decide

private theorem balanced_row (hb : w.balanced) (hp : w.a+w.b=1) (n s r a : ℕ) :
    row w.model 1 s n r (a+1) =
      EdgePath.balanced.value (r+1) (fun i => shifted n s (a+i)) := by
  obtain ⟨hz,_,hd,_,_⟩ := w.balanced_shape hb hp
  have he : w.model.z = EdgePath.balanced.z := hz
  have hc : EdgePath.balanced.c = 1 := rfl
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => simp [row,value_one]
    | 1 => simp [row,value_two,hd,hc]
    | j+2 =>
      rw [row, EdgePath.balanced.value_step j]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero,
        ih (j+1) (by omega), ih j (by omega), he]
      simp only [Nat.add_assoc, Nat.add_comm 1]

theorem balanced_words (hb : w.balanced) (hp : w.a+w.b=1) (n k : ℕ) (hn : 1 ≤ n)
    (hs : 1 ≤ k ∨ k+w.model.rowShift+1 ≤ n) :
    w.words n k = EdgePath.balanced.entry n (k+w.model.rowShift+1) k := by
  obtain ⟨_,ho,_,hd,_⟩ := w.balanced_shape hb hp
  rw [w.words_eq_entry n k hn, entry, hp, ho, hd, Nat.add_zero]
  have he := w.balanced_row hb hp n k (k+w.model.rowShift) 0
  simp only [zero_add] at he
  rw [he]
  unfold EdgePath.Law.entry value
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases h : i ≤ n
  · simp [shifted, test, h]
  · simp [shifted, test, h, Nat.choose_eq_zero_of_lt (show n-i < k by omega)]

/-- Unnormalized determinant, including centers with zero right neighbor. -/
theorem balanced_strict (hb : w.balanced) (hp : w.a+w.b=1) (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 0 < w.words n k) :
    ((k:ℝ)+1)*(w.words n (k-1)*w.words n (k+1)) < k*w.words n k^2 := by
  obtain ⟨_,_,_,_,hr⟩ := w.balanced_shape hb hp
  rw [w.balanced_words hb hp n k hn (.inl hk)] at hu
  have ht := EdgePath.balanced.entry_range _ _ _ hk hu
  rw [w.balanced_words hb hp n k hn (.inl hk),
    w.balanced_words hb hp n (k-1) hn (.inr (by omega)),
    w.balanced_words hb hp n (k+1) hn (.inl (by omega)),
    show k-1+w.model.rowShift+1=k+w.model.rowShift+1-1 by omega,
    show k+1+w.model.rowShift+1=k+w.model.rowShift+1+1 by omega]
  exact EdgePath.Balanced.strict n _ _ hk (by omega) (by omega) hu

theorem balanced_gap (hb : w.balanced) (hp : w.a+w.b=1) (useDegree : Bool) (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 0 < w.words n k) :
    1 < w.gap useDegree n k := by
  have hv := w.balanced_strict hb hp n k hn hk hu
  obtain ⟨_,_,_,hd,_⟩ := w.balanced_shape hb hp
  simp only [gap, hd, Nat.cast_zero, add_zero, ite_self]
  field_simp
  nlinarith only [hv]

end Patterns.Weighted.Family
