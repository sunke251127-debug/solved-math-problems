import Patterns.TwoRun

/-! Coefficient model for the two-run family. An exponent appears in the list
once per contribution to its coefficient. Thus concatenation represents
addition, and shifting by every integer from 1 to p represents multiplication
by x + ... + x^p. -/

namespace Patterns.TwoRun

/-- Multiply a list of weighted exponents by the monomer polynomial. -/
def monomers (p : ℕ) (w : List ℕ) : List ℕ :=
  (List.range p).flatMap fun i => w.map fun j => i + 1 + j

/-- The nonnegative coefficients of Q_k, encoded with multiplicities. -/
def weights (p : ℕ) : ℕ → List ℕ
  | 0 => List.range (p + 1)
  | 1 => monomers p (List.range (p + 1)) ++ [p]
  | k + 2 => monomers p (weights p (k + 1)) ++ (weights p k).map (p + ·)

private theorem monomers_length (p : ℕ) (w : List ℕ) :
    (monomers p w).length = p * w.length := by
  simp [monomers]

/-- Evaluation of the column polynomial at one. -/
theorem weights_length (p k : ℕ) : (weights p k).length = C p k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [weights, C]
    | 1 => simp [weights, C, monomers_length]
    | j + 2 =>
      rw [weights, C, List.length_append, monomers_length, List.length_map,
        ih (j + 1) (by omega), ih j (by omega)]

private theorem monomers_min {p k : ℕ} {w : List ℕ} (hp : 2 ≤ p)
    (hw : k ∈ w ∧ ∀ i ∈ w, k ≤ i) :
    k + 1 ∈ monomers p w ∧ ∀ i ∈ monomers p w, k + 1 ≤ i := by
  constructor
  · exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨k, hw.1, by omega⟩⟩
  · intro i hi
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    have := hw.2 a ha
    omega

/-- For p ≥ 2, the lowest exponent in Q_k is exactly k. -/
theorem weights_min (p k : ℕ) (hp : 2 ≤ p) :
    k ∈ weights p k ∧ ∀ i ∈ weights p k, k ≤ i := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [weights]
    | 1 =>
      have hm := monomers_min hp (ih 0 (by omega))
      rw [weights] at hm
      rw [weights]
      refine ⟨List.mem_append_left _ hm.1, ?_⟩
      intro i hi
      rcases List.mem_append.mp hi with hl | hr
      · exact hm.2 i hl
      · have := List.mem_singleton.mp hr
        omega
    | j + 2 =>
      have hm := monomers_min hp (ih (j + 1) (by omega))
      rw [weights]
      refine ⟨List.mem_append_left _ hm.1, ?_⟩
      intro i hi
      rcases List.mem_append.mp hi with hl | hr
      · exact hm.2 i hl
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        have := (ih j (by omega)).2 a ha
        omega

/-- The guard also handles k = 0, where truncated subtraction alone would
count inadmissible exponents. -/
def coeff (p n k : ℕ) : ℕ :=
  ((weights p k).map (fun i => if i < n then (n - 1 - i).choose k else 0)).sum

private theorem map_sum_pos (w : List ℕ) (f : ℕ → ℕ) :
    0 < (w.map f).sum ↔ ∃ i ∈ w, 0 < f i := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_pos_iff_pos_or_pos, ih, List.mem_cons]
    constructor
    · rintro (hi | ⟨j, hj, hpos⟩)
      · exact ⟨i, Or.inl rfl, hi⟩
      · exact ⟨j, Or.inr hj, hpos⟩
    · rintro ⟨j, rfl | hj, hpos⟩
      · exact Or.inl hpos
      · exact Or.inr ⟨j, hj, hpos⟩

/-- The support is exactly 0 ≤ k ≤ floor((n − 1)/2) when n ≥ 1. -/
theorem coeff_pos_iff (p n k : ℕ) (hp : 2 ≤ p) :
    0 < coeff p n k ↔ 2 * k + 1 ≤ n := by
  obtain ⟨hk, hmin⟩ := weights_min p k hp
  rw [coeff, map_sum_pos]
  constructor
  · rintro ⟨i, hi, hpos⟩
    have hki := hmin i hi
    by_cases hin : i < n
    · rw [if_pos hin] at hpos
      by_contra! h
      rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 - i < k)] at hpos
      omega
    · simp [hin] at hpos
  · intro hn
    refine ⟨k, hk, ?_⟩
    rw [if_pos (by omega : k < n)]
    exact Nat.choose_pos (by omega)

end Patterns.TwoRun
