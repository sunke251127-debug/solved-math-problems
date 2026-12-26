import Patterns.FiniteAxisSupport

/-!
# Exclude a triangle of pattern and score pairs at each length

For p ≥ 2 an extra occurrence consumes p units of displacement
in place of two ordinary steps. If even one such replacement
does not fit, the whole row agrees with the zero-weight row.
The lowest of the three scores gives 2k + p ≤ n + 4.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint Set

variable {Z Z' : ℝ} (m : Model Z) (v : Model Z') {p e : ℕ}

theorem below (hp : 2 ≤ p) (hm : m.boundary = e) (s n r a : ℕ)
    (h : n+e < a+s+r) : row m p s n r a = 0 := by
  have he (i : ℕ) (hi : n < i+s) : shifted n s i = 0 := by
    unfold shifted
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    rfl
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => rw [row,he _ (by omega)]
    | 1 =>
      rw [row,Finset.sum_eq_zero (fun i _ => he (a+i+1) (by omega)),zero_add,hm]
      by_cases h₀ : e = 0
      · rw [h₀,Nat.cast_zero,zero_mul]
      rw [he _ (by omega),mul_zero]
    | j+2 =>
      rw [row,ih j (by omega) (a+p) (by omega),mul_zero,add_zero]
      exact Finset.sum_eq_zero fun i _ => ih (j+1) (by omega) _ (by omega)

theorem unchanged (hp : 2 ≤ p) (hm : m.boundary = e) (hv : v.boundary = e)
    (s n r a : ℕ) (h : n+e+2 < a+s+r+p) : row m p s n r a = row v p s n r a := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => rw [row,row]
    | 1 => rw [row,row,hm,hv]
    | j+2 =>
      rw [row,row,below m hp hm s n j (a+p) (by omega),
        below v hp hv s n j (a+p) (by omega),mul_zero,mul_zero,add_zero,add_zero]
      exact Finset.sum_congr rfl fun i _ => ih (j+1) (by omega) _ (by omega)

variable {P K : ℕ} {c : Center} {z : ℝ}

theorem row_const (hp : 2 ≤ c.p) (hz : 0 ≤ z) (i : ℕ) (h : c.n+2 < 2*i+c.p) :
    c.row z i = c.row 0 i := by
  let w := c.atWeight z hz
  let w₀ := c.atWeight 0 le_rfl
  have hb : w.model.boundary = (↑w.offset : ℝ) := by
    simp only [Family.model,Family.offset]
    split <;> simp
  change w.words c.n i = w₀.words c.n i
  rw [Family.words_eq_entry _ _ _ c.hn,Family.words_eq_entry _ _ _ c.hn,entry,entry]
  exact unchanged w.model w₀.model hp hb hb (i+w.model.degreeShift) c.n
    (i+w.model.rowShift) w.offset (by omega)

theorem triangle (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (h : c.gap z ≤ reference P K z) (hl : 2 ≤ c.p) :
    2*c.k+c.p ≤ c.n+4 := by
  by_contra! ht
  have he := row_const hl hz c.k (by omega)
  have hg : c.gap z = c.gap 0 := by
    simp only [Center.gap,he,row_const hl hz (c.k-1) (by omega),
      row_const hl hz (c.k+1) (by omega)]
  have hs := unit_strict hp hk (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    c hc (by rwa [← he])
  rw [reference_zero P hk,← hg] at hs
  exact hs.not_ge (h.trans (min_le_left _ _))

end Patterns.Weighted.FiniteAxis
