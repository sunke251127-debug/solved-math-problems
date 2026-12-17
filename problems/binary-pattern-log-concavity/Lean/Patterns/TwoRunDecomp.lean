import Patterns.TwoRunKernel

namespace Patterns.TwoRun

private theorem monomers_sum_split (p : ℕ) {u v w : List ℕ}
    (h : ∀ f : ℕ → ℕ, (u.map f).sum = (v.map f).sum + (w.map f).sum)
    (f : ℕ → ℕ) :
    ((monomers p u).map f).sum =
      ((monomers p v).map f).sum + ((monomers p w).map f).sum := by
  unfold monomers
  generalize List.range p = s
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map]
    rw [h, ih]
    omega

private theorem weights_zero_split (p : ℕ) (f : ℕ → ℕ) :
    ((weights p 0).map f).sum =
      ((tiled p 0).map f).sum + ((tiled p 1).map f).sum := by
  have he : weights p 0 = tiled p 0 ++ tiled p 1 := by
    rw [weights, List.range_succ_eq_map, tiled, tiled, List.map_eq_flatMap]
    rfl
  rw [he, List.map_append, List.sum_append]

/-- The boundary polynomial Q_k is the sum of the two consecutive pure
tiling polynomials, tested against arbitrary weights on the exponents. -/
theorem weights_sum_tiled (p k : ℕ) (f : ℕ → ℕ) :
    ((weights p k).map f).sum =
      ((tiled p k).map f).sum + ((tiled p (k + 1)).map f).sum := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    match k with
    | 0 => exact weights_zero_split p f
    | 1 =>
      have hm := monomers_sum_split p (weights_zero_split p) f
      rw [weights] at hm
      rw [weights, List.map_append, List.sum_append, hm]
      simp [tiled, Nat.add_assoc]
    | j + 2 =>
      have hm := monomers_sum_split p (ih (j + 1) (by omega)) f
      have hd := ih j (by omega) (f ∘ (p + ·))
      rw [tiled.eq_3 p j, tiled.eq_3 p (j + 1)]
      rw [weights, List.map_append, List.sum_append, hm, List.map_map, hd]
      simp only [List.map_append, List.sum_append, List.map_map]
      omega

/-- The two adjacent tiling rows recover the full column coefficient. -/
theorem coeff_eq_rows (p n k : ℕ) :
    coeff p (n + 1) k = row p k n k + row p (k + 1) n k := by
  simpa only [coeff, row, evalRow, Nat.lt_succ_iff, Nat.add_sub_cancel] using
    weights_sum_tiled p k (fun i => if i ≤ n then (n-i).choose k else 0)

end Patterns.TwoRun
